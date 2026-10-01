-module(esaty).

%% SaTy, SA(T)isfiability of TYpe constraints: deciding the satisfiability
%% of a tallying problem by a single-path search *inside* normalization.
%%
%% Tallying (etally, v1..v6) decides "is there a solution?" in two phases
%% that both materialize every solution. Phase 1 normalizes each constraint
%% S <= T into the complete set of constraint sets that make S \ T empty --
%% bdd.hrl meets the per-line results, dnf_ty_tuple and dnf_ty_function meet
%% and join their decompositions -- and phase 2 merges those sets with meet
%% (a cartesian product pruned by subsumption), join and saturation. The
%% answer is whether the final set is non-empty; the cost is the width of
%% every intermediate set. That is how a model counter works.
%%
%% SaTy never builds a set of constraint sets. "Make T empty under the
%% current bounds C" is a *goal* that is searched, one choice at a time, by
%% an iterative engine over two stacks: an AND (every DNF line, every tuple
%% component) pushes the rest of the conjunction onto the pending
%% stack, an OR (some component empty, some negative arrow refuting the
%% line) is a decision that pushes its remaining alternatives onto the
%% choice stack and backtracks, and a line emits ONE one-sided bound -- alpha <=
%% single(...) or single(...) <= alpha, the NTLV rule -- which is merged
%% into C on the spot. A variable's bounds are kept as the pieces that were
%% merged into them; a new piece is checked against every piece on the
%% other side, since
%% (L1 | L2) \ (U1 & U2) = L1 \ U1 | L1 \ U2 | L2 \ U1 | L2 \ U2, and each
%% pair is an empty goal run right away: the consequence that saturation
%% would add later, one piece pair at a time. The search succeeds when
%% Pending is exhausted: every line consumed, every consequence established,
%% C saturated by construction. It fails when the choice stack is: every
%% alternative refuted. The correspondence with a SAT solver:
%%
%%   partial assignment      the bound map C : variable -> {Lower, Upper}
%%   literal                 one one-sided bound from the NTLV rule
%%   decision                an OR of the tuple or function decomposition
%%   theory propagation      the consequence goal of a new piece pair
%%   conflict                a line that cannot be made empty under C
%%   conflict analysis       the reason set of a failure: the decisions the
%%                           pieces it read depend on
%%   backjumping             a decision that a failure does not depend on
%%                           does not try its other alternatives
%%   learning                a goal that failed on its own, under the pieces
%%                           it read, fails at once wherever those pieces
%%                           are present
%%   unit propagation        an OR whose alternatives are refuted but one
%%                           runs that one without a decision (unit/3)
%%   forward checking        a pending input constraint refuted under C
%%                           fails the path before the next decision
%%   model                   Pending exhausted
%%
%% The engine. Goals are data, and the search is three mutually
%% tail-recursive functions, so it runs in constant Erlang stack however
%% deep the path:
%%
%%   goal/3      runs a goal under the current state and path
%%   continue/1  the goal succeeded: the next goal on Pending runs -- the
%%               remaining conjuncts of an enclosing conjunction, the exit of
%%               an enclosing activation, the key of an enclosing phi_tuple
%%               or fun_explore goal to add to X
%%   backtrack/2 the goal failed: the choice stack is unwound, every handler
%%               seeing the failure in turn -- the continuation nogood of
%%               every conjunct on the path, the tag of every activation
%%               whose continuation ran, the nogood of every activation that
%%               failed on its own -- until a decision the failure depends on
%%               has an alternative left
%%
%% Pending is what is left to do when a goal succeeds, and the choice stack
%% is what a failure returns through: it grows with every conjunct run and
%% shrinks only when a failure unwinds it. A decision keeps the state and
%% Pending it was made under, so its next alternative starts from them.
%% Pending has to be kept and cannot be read off a single stack shared with
%% the decisions: for A = A1 | A2 followed by B, the decision for A2 is
%% pushed above B, A1 succeeds and B is popped, B fails, and the alternative
%% A2 has to run B again, which is gone from Pending. Pending is a list
%% shared by every alternative, so keeping it costs one word.
%%
%% Reasons. Every piece carries the decisions it depends on (the decisions
%% above the line that emitted it), a consequence goal inherits the reasons
%% of the two pieces it relates, a ground line that cannot be made empty
%% fails with the reasons of its goal, and a decision whose alternative
%% fails for a reason it is not part of fails with that reason at once: no
%% piece the decision produced was read by the failure, so the same failure
%% exists under every alternative.
%%
%% Learning. Every activation of empty(T) records the pieces it reads, a
%% failure carries the reads that led to it, and a tag on the choice stack,
%% pushed when the activation exits, tells a local failure from one of the
%% rest of the search. When an activation fails without ever having exited, T
%% could not be made empty by itself given the pieces it read that existed
%% before it started (its own pieces it would make again): {T, those pieces}
%% is a nogood. Everything a search does depends on C only through the
%% pieces its consequences pair up, so the nogood holds wherever those
%% pieces are present, and a hit fails with exactly their current reasons
%% plus the path of the goal. Pieces are numbered by an epoch on the path to
%% tell an activation's own pieces from the ones it found. The store travels
%% in the search state and comes back in failures, so what a failed branch
%% learned is known to every later one.
%%
%% Ground goals -- types whose variables are all monomorphic -- are decided
%% by the subtyping engine (ty_node:is_empty, cached in ETS), never walked.
%% The coinductive hypotheses of the emptiness algorithm and the goals
%% already achieved on the current path live in X, threaded in the search
%% state along Pending: a recursive type met again is assumed empty, and a
%% sub-goal met again on the same path is skipped since its bounds are
%% already in C. Backtracking discards X, the epoch and the reads with the
%% path.
%%
%% SaTy searches exactly the tree normalize + saturate materialize:
%% the same minimized lines, the same singled bounds, the same
%% decompositions, with prunings that lose no answer. A goal achieved on the
%% path is not redone (C already lies inside it, the other alternatives only
%% tighten C, and any path below a tighter set has a solution that also
%% satisfies C and the pending goals). Skipping an achieved or in-progress
%% goal, or a consequence already implied, only weakens a search, so a
%% failure found with skips holds without them, and a failure under fewer
%% pieces holds under more.

-export([is_satisfiable/2, is_satisfiable_elim/2]).

-include("constraints.hrl").
-include("metrics.hrl").
-include("etylizer.hrl").

% data structure used for caching
-type memo_set(A) :: #{A => []}.

% problem input shape
-type input_constraints() :: [{ty:type(), ty:type()}].

% the decisions a piece, a goal or a failure depends on: a decision or an
% activation token (an integer), or the input constraint the goal came from
-type reason() :: #{integer() | {input, pos_integer()} => []}.

% pieces are numbered in the order they are made on the path
-type epoch() :: non_neg_integer().

% one bound emitted for a variable: the node, the decisions it depends on,
% and its epoch
-type piece() :: {ty:type(), reason(), epoch()}.

% the current bounds of every variable constrained so far,
% merged and as pieces: the lower bound is the union of the lower pieces,
% the upper bound the intersection of the upper pieces
% if the inputs constraints are satisfiable,
% these bounds denote one valid substitution (pre-solved) substitution
-type bounds() :: #{variable() => bound()}.
-type bound() :: {ty:type(), ty:type(), [piece()], [piece()]}.

% the cache for the coinductive hypothesis,
% is modified when empty(T) starts
% and when a phi_tuple or fun_explore goal completes
-type cache() :: memo_set({node, ty:type()} | cached_goal()).
-type cached_goal() :: {phi_tuple, [ty:type()], [ty_tuple:type()]}
                     | {fun_explore, ty:type(), ty:type(), [ty_function:type()]}.

% the pieces an activation has read, with their epochs
-type read() :: {variable(), lower | upper, ty:type()}.
-type reads() :: #{read() => epoch()}.

% what the search has learned:
% nogoods, the read sets under which empty(T) failed on its own, are
% statements about types, valid in every problem with the same monomorphic
% variables, and live in the engine's caches (ty_node:nogoods/2,
% learn_nogood/3); continuation nogoods, per activation, are the read sets
% under which the rest of a conjunction from a given position failed
-type conts() :: #{integer() => #{position() => [{epoch(), reads()}]}}.
-record(learned, {conts :: conts()}).
-type learned() :: #learned{}.

% conjunction of goals
-type conjuncts() :: [goal()].

% a position in a conjunction: its structural id and the index of the conjunct
-type position() :: {term(), non_neg_integer()}.

% an input constraint A <= B still to run
-type input() :: {pos_integer(), ty:type(), ty:type()}.

% A search goal
% the lines of a node and their constructor components are goals as they are prepared
-type goal() :: 
    {input, pos_integer(), ty:type(), ty:type()} % the input constraint A <= B
  | {inputs, [input()]} % the inputs left, with an elimination before each (is_satisfiable_elim/2)
  | {empty, ty:type()} % make the node empty
  | {consequence, ty:type(), reason(), read(), epoch()} % a piece pair, reading one of them
  | prepared() % a prepared line of a node
  | {all, term(), conjuncts()} % a conjunction of goals; disjunctions are not part of goals
  | {all_from, position(), conjuncts()} % the rest of a conjunction from a position on
  % decomposition of tuples
  | {tuple_line, tuple_dnf_line()}
  | {phi_tuple, [ty:type()], [ty_tuple:type()]}
  % decomposition of functions
  | {fun_line, function_dnf_line()}
  | {fun_explore, ty:type(), ty:type(), [ty_function:type()]}
  % decomposition of maps
  | {map_line, map_dnf_line()}
  % bookkeeping
  | {exit, reads(), integer(), integer()} % leave an activation: its reads, the enclosing token, its own
  | {achieve, cached_goal()}. % a phi_tuple or fun_explore goal completed

% pending is the rest of the search after a goal succeeds,
% each goal with the decisions it depends on
-type pending() :: [{goal(), reason()}].

% what a failure meets on its way back, innermost first:
% disjunctions are the decisions to backtrack to
-type choice() :: {cont, integer(), position(), epoch()} % a conjunct ran: learn a continuation nogood
                 | {decide, untried_alternatives(), state(), reason(), integer(), reason(), reads()} % a decision: its untried alternatives and state
                 | {tag, integer()}                                   % an activation exited: its continuation failed
                 | {activation, ty:type(), integer(), epoch(), reads()}. % an activation started: learn its nogood
-type untried_alternatives() :: [goal()]. % can be empty
-type choices() :: [choice()].

-define(NOGOODS_PER_NODE, 32). % continuation nogoods per position

-record(state, {
  % immutable, set once at the beginning, not used for bounds()
  fixed :: monomorphic_variables(),
  % bounds of all poly variables which get refined 
  % until either a conflict occurs and the search backtracks to the latest decision it depends on (restoring bounds),
  % or all goals succeed and the refined bounds can be used to compute a valid (i.e. saturated) substitution
  bounds :: bounds(),
  % cache used for coinductive hypothesis and completed goals
  cache :: cache(),
  % the epoch of the next piece made on the path
  epoch :: epoch(),
  % the pieces the current activation has read
  reads :: reads(),
  % the activation the search is in
  tok :: integer(),
  % the node A \ B of every input constraint A <= B, by index, for forward
  % checking on Pending (empty for is_satisfiable_elim/2, whose inputs are
  % rewritten as the search goes)
  inputs :: #{pos_integer() => ty:type()},
  % what the search has learned, kept when backtracking
  learned :: learned(),
  % worklist for goals to be done
  pending :: pending(),
  % choices for backtracking
  choices :: choices()
}).
-type state() :: #state{}.

% all input constraints empty -> satisfiable
-spec is_satisfiable(input_constraints(), monomorphic_variables()) -> boolean().
is_satisfiable(Constraints, Fixed) ->
  %% each input constraint runs under its own tag, so a refutation's reason
  %% names the constraints it used: an unsatisfiable core
  Goals = [{input, I, A, B} || {I, {A, B}} <- lists:enumerate(Constraints)],
  Nodes = maps:from_list([{I, ty_node:difference(A, B)} || {input, I, A, B} <- Goals]),
  St = #state{fixed = Fixed, bounds = #{}, cache = #{}, epoch = 0, reads = #{}, tok = 0, inputs = Nodes,
              learned = #learned{conts = #{}}, pending = [{{all, inputs, Goals}, #{}}], choices = []},
  continue(St).

% The same search with variable elimination: before every input constraint,
% the variables that the bounds and the inputs left hold at one polarity only
% take their bound and disappear, see esaty_elim.
-spec is_satisfiable_elim(input_constraints(), monomorphic_variables()) -> boolean().
is_satisfiable_elim(Constraints, Fixed) ->
  Inputs = [{I, A, B} || {I, {A, B}} <- lists:enumerate(Constraints)],
  St = #state{fixed = Fixed, bounds = #{}, cache = #{}, epoch = 0, reads = #{}, tok = 0, inputs = #{},
              learned = #learned{conts = #{}}, pending = [{{inputs, Inputs}, #{}}], choices = []},
  continue(St).

% run one goal under the decisions its existence depends on
-spec goal(goal(), reason(), state()) -> boolean().
goal(Goal, Path, St) ->
  case Goal of
    {input, I, A, B} -> empty(ty_node:difference(A, B), Path#{{input, I} => []}, St);
    {inputs, Inputs} -> inputs(Inputs, St);
    {empty, T} -> empty(T, Path, St);
    {consequence, T, PairPath, Read, Epoch} ->
      #state{reads = Reads} = St,
      empty(T, PairPath, St#state{reads = Reads#{Read => Epoch}});
    dead -> backtrack(Path, St);
    {constructors, Id, Components} -> all_of({constructors, Id}, Components, Path, St);
    {upper, V, U} -> bound(upper, V, U, Path, St);
    {lower, V, L} -> bound(lower, V, L, Path, St);
    {all, Id, Goals} -> all_of(Id, Goals, Path, St);
    {all_from, Pos, Goals} -> all_from(Pos, Goals, Path, St);
    {tuple_line, L} -> tuple_line(L, Path, St);
    {phi_tuple, BigS, Neg} -> phi(BigS, Neg, Path, St);
    {fun_line, L} -> function_line(L, Path, St);
    {fun_explore, T1, T2, P} -> explore(T1, T2, P, Path, St);
    {map_line, L} -> map_line(L, Path, St);
    {exit, Reads0, Tok0, Tok} ->
      % the activation hands its reads on; from here on a failure is one of
      % the rest of the search, which the tag tells its activation
      #state{reads = ReadsIn, choices = Ch} = St,
      Reads1 = case map_size(ReadsIn) of 0 -> Reads0; _ -> maps:merge(Reads0, ReadsIn) end,
      continue(St#state{reads = Reads1, tok = Tok0, choices = [{tag, Tok} | Ch]});
    {achieve, Key} ->
      #state{cache = Cache} = St,
      continue(St#state{cache = Cache#{Key => []}})
  end.

% The inputs left, one at a time. No goal is pending below them, so the bounds
% and these inputs are everything a variable can still occur in.
-spec inputs([input()], state()) -> boolean().
inputs([], St) -> continue(St);
inputs(Inputs, St) ->
  {[{I, A, B} | Rest], Goals, St1 = #state{pending = Pending}} = ?assert_pattern({[_ | _], _, _}, eliminate(Inputs, St)),
  continue(St1#state{pending = [{G, #{}} || G <- Goals ++ [{input, I, A, B}, {inputs, Rest}]] ++ Pending}).

%% Elimination, until no variable is left to eliminate, and only while no
%% decision on the choice stack has an alternative left: then the bounds do
%% not depend on a choice, they hold on every path, and the rewritten problem
%% is satisfiable exactly if the original is. With an open decision the
%% rewrite would depend on it (which variables can go is read off all the
%% bounds), and so would every failure after it. A rewritten piece is a new
%% piece, so its pairs are posed again as consequences.
-spec eliminate([input()], state()) -> {[input()], [goal()], state()}.
eliminate(Inputs, St = #state{epoch = E0, choices = Choices}) ->
  case lists:any(fun({decide, [_ | _], _, _, _, _, _}) -> true; (_) -> false end, Choices) of
    true ->
      ?METRIC_COUNT(eliminate, blocked),
      {Inputs, [], St};
    false ->
      ?METRIC_COUNT(eliminate, attempt),
      {Inputs1, St1 = #state{bounds = C}} = eliminate_rounds(Inputs, St),
      Empty = ty_node:empty(),
      Goals = [{consequence, T, maps:merge(RL, RU), {V, lower, L}, EL}
               || {V, {_, _, Ls, Us}} <- maps:to_list(C), {L, RL, EL} <- Ls, {U, RU, EU} <- Us,
                  EL >= E0 orelse EU >= E0,
                  T <- [ty_node:difference(L, U)], T =/= Empty],
      {Inputs1, Goals, St1}
  end.

-spec eliminate_rounds([input()], state()) -> {[input()], state()}.
eliminate_rounds(Inputs, St = #state{fixed = Fixed, bounds = C, epoch = E}) ->
  Sigma = esaty_elim:sigma(roots(Inputs, C), maps:map(fun(_, {L, U, _, _}) -> {L, U} end, C), Fixed),
  case map_size(Sigma) of
    0 -> {Inputs, St};
    _ ->
      Inputs1 = [{I, ty_node:substitute(A, Sigma), ty_node:substitute(B, Sigma)} || {I, A, B} <- Inputs],
      C1 = maps:map(fun(_, Entry) -> substitute_bound(Entry, Sigma, E) end, maps:without(maps:keys(Sigma), C)),
      % a variable that the substitution left somewhere is not gone: its
      % bounds must stay, so the round is dropped
      case lists:any(fun(T) -> mentions(T, Sigma) end, root_types(Inputs1, C1)) of
        true -> {Inputs, St};
        false -> eliminate_rounds(Inputs1, St#state{bounds = C1, epoch = E + 1})
      end
  end.

%% The types a variable can still occur in, each with the polarity it is
%% taken at: a lower piece and the left side of an input have to shrink,
%% an upper piece and the right side of an input have to grow.
-spec roots([input()], bounds()) -> [{ty:type(), pos | neg}].
roots(Inputs, C) ->
  lists:append([[{N, pos} || {N, _, _} <- Ls] ++ [{N, neg} || {N, _, _} <- Us] || {_, _, Ls, Us} <- maps:values(C)])
    ++ lists:append([[{A, pos}, {B, neg}] || {_, A, B} <- Inputs]).

%% The same types without their polarities.
-spec root_types([input()], bounds()) -> [ty:type()].
root_types(Inputs, C) ->
  lists:append([[N || {N, _, _} <- Ls ++ Us] || {_, _, Ls, Us} <- maps:values(C)])
    ++ lists:append([[A, B] || {_, A, B} <- Inputs]).

-spec mentions(ty:type(), #{variable() => ty:type()}) -> boolean().
mentions(T, Sigma) ->
  lists:any(fun(V) -> is_map_key(V, Sigma) end, sets:to_list(ty_node:all_variables(T))).

%% The bounds of a variable under the substitution: a piece that changes is
%% a new piece of the round's epoch, and the merged bounds are made again.
-spec substitute_bound(bound(), #{variable() => ty:type()}, epoch()) -> bound().
substitute_bound(Entry = {_, _, Ls, Us}, Sigma, E) ->
  case {[substitute_piece(P, Sigma, E) || P <- Ls], [substitute_piece(P, Sigma, E) || P <- Us]} of
    {Ls, Us} -> Entry;
    {Ls1, Us1} ->
      {lists:foldl(fun({N, _, _}, Acc) -> union_bound(N, Acc) end, ty_node:empty(), Ls1),
       lists:foldl(fun({N, _, _}, Acc) -> intersect_bound(N, Acc) end, ty_node:any(), Us1),
       Ls1, Us1}
  end.

-spec substitute_piece(piece(), #{variable() => ty:type()}, epoch()) -> piece().
substitute_piece(P = {N, R, _}, Sigma, E) ->
  case ty_node:substitute(N, Sigma) of
    N -> P;
    N1 -> {N1, R, E}
  end.

% run the next pending goal under the decisions it depends on
% if there are no pending goals, the search has succeeded
-spec continue(state()) -> boolean().
continue(#state{pending = []}) -> true;
continue(St = #state{pending = [{G, Path} | Pending]}) ->
  goal(G, Path, St#state{pending = Pending}).

% when there is a conflict for reason R, having read the reads of the state,
% with what was learned in it:
% every handler on the choice stack sees the conflict in turn,
% until a decision R depends on has an alternative left.
% if there is none, the constraints are unsatisfiable.
-spec backtrack(reason(), state()) -> boolean().
backtrack(_R, #state{choices = []}) -> false;
backtrack(R, St = #state{reads = Reads, learned = Learned, choices = [{cont, Tok, Pos, E} | Ch]}) ->
  % the reads are stored as they are with the epoch of the position;
  % the pieces made after it are skipped when the nogood is matched
  backtrack(R, St#state{learned = learn_cont(Tok, Pos, {E, Reads}, Learned), choices = Ch});
backtrack(R, St = #state{reads = Reads, learned = Learned, choices = [{decide, UntriedAlternatives, Saved, Path, D, Acc, ReadsAcc} | Ch]}) ->
  case R of
    #{D := _} ->
      decide(UntriedAlternatives, Path, D, maps:merge(Acc, R), maps:merge(ReadsAcc, Reads), Saved#state{learned = Learned});
    _ ->
      backtrack(R, St#state{choices = Ch})
  end;
backtrack(R, St = #state{choices = [{tag, Tok} | Ch]}) ->
  backtrack(R#{Tok => []}, St#state{choices = Ch});
backtrack(R, St = #state{fixed = Fixed, reads = ReadsIn, learned = Learned, choices = [{activation, T, Tok, E0, Reads0} | Ch]}) ->
  Learned1 = forget_conts(Tok, Learned),
  case R of
    #{Tok := _} ->
      backtrack(maps:remove(Tok, R), St#state{learned = Learned1, choices = Ch});
    _ ->
      Found = maps:filter(fun(_, E) -> E < E0 end, ReadsIn),
      ty_node:learn_nogood(T, Fixed, Found),
      backtrack(R, St#state{reads = maps:merge(Reads0, ReadsIn), learned = Learned1, choices = Ch})
  end.

% a conjunction: 
% runs the first goal now, and remembers the rest in pending (for success)
% under the decisions the conjunction depends on
% an empty conjunction holds
% every conjunction has a structural id; the rest of the conjunction from
% position I, with what follows it, is the same search whenever it is reached
% again within the same activation; when it fails, the pieces it read that
% existed at that point are a continuation nogood, and a later arrival at
% that position under those pieces fails at once
-spec all_of(term(), conjuncts(), reason(), state()) -> boolean().
all_of(Id, Goals, Path, St) -> all_from({Id, 1}, Goals, Path, St).

-spec all_from(position(), conjuncts(), reason(), state()) -> boolean().
all_from(_Pos, [], _Path, St) -> continue(St);
all_from(Pos = {Id, I}, [G | Gs], Path, St = #state{bounds = C, epoch = E, reads = Reads0, tok = Tok, learned = Learned, pending = Pending, choices = Ch}) ->
  case known_cont(Tok, Pos, C, Learned) of
    {true, Reads, Reason} ->
      backtrack(maps:merge(Path, Reason), St#state{reads = maps:merge(Reads0, Reads)});
    false ->
      Pending1 = case Gs of [] -> Pending; _ -> [{{all_from, {Id, I + 1}, Gs}, Path} | Pending] end,
      goal(G, Path, St#state{pending = Pending1, choices = [{cont, Tok, Pos, E} | Ch]})
  end.

% a disjunction: a decision
% runs the first goal now, and remembers the rest 
% with the current state in the decision (for failure)
% an empty disjunction is a conflict
% an alternative that fails for a reason this decision is not part of fails
% the decision at once, since the same failure exists under every other
% alternative; otherwise the next alternative is tried with what the failed
% one learned, and the reasons and reads of all of them are the reason the
% decision fails
-spec any_of(untried_alternatives(), reason(), state()) -> boolean().
any_of([], Path, St) -> backtrack(Path, St);
any_of(Goals, Path, St) -> unit(Goals, Path, St).

%% The unit rule at decision time. A SAT solver never decides a clause whose
%% literals are all false but one: the last literal is implied, with the
%% clause as its reason. Every alternative is looked at under the current
%% state before any is tried (look/2):
%%   dominant  it holds without touching C (the empty node, a node achieved or
%%             assumed on the path, a ground empty node, a conjunction of
%%             such): the disjunction holds as it is, nothing is decided
%%   refuted   it fails under C by a test that does not search (the any
%%             node, a ground non-empty node, a nogood whose pieces are all
%%             present, a conjunction with such a conjunct, a continuation
%%             nogood of the alternative's first position), with the reason
%%             and the reads trying it would have failed with, minus the
%%             decision
%%   unknown   otherwise
%% No alternative left: the disjunction fails with the refutations' reasons.
%% One left: it is implied, and runs without a decision under the path plus
%% the refutations' reasons, having read what the refutations read. Several
%% left: a decision over them whose accumulators start with the refutations.
%% The engine did this lazily before: a refuted alternative fails at the
%% first step of trying it, and an exhausted decision fails with the others'
%% failures as its reason. So the search tree is the same up to the refuted
%% alternatives' own steps and the dominant alternatives.
-spec unit(untried_alternatives(), reason(), state()) -> boolean().
unit(Goals, Path, St = #state{reads = Reads}) ->
  Looks = [{G, look_alternative(G, St)} || G <- Goals],
  case lists:any(fun({_, L}) -> L =:= dominant end, Looks) of
    true ->
      continue(St);
    false ->
      Refuted = [{R, Rd} || {_, {refuted, R, Rd}} <- Looks],
      Rest = [G || {G, unknown} <- Looks],
      {Acc, ReadsAcc} =
        case Refuted of
          [] -> {#{}, Reads};
          _ -> lists:foldl(fun({R, Rd}, {A, RA}) -> {maps:merge(A, R), maps:merge(RA, Rd)} end, {Path, Reads}, Refuted)
        end,
      case Rest of
        [] -> backtrack(Acc, St#state{reads = ReadsAcc});
        [G] -> goal(G, maps:merge(Path, Acc), St#state{reads = ReadsAcc});
        _ -> decide_real(Rest, Path, Acc, ReadsAcc, St)
      end
  end.

%% A decision over at least two alternatives. Before it is made, Pending is
%% scanned for an input constraint that is refuted under the current state:
%% such a constraint dooms the path, and deciding under it only makes work
%% the failure will backjump over.
-spec decide_real(untried_alternatives(), reason(), reason(), reads(), state()) -> boolean().
decide_real(Goals, Path, Acc, ReadsAcc, St = #state{reads = Reads}) ->
  case scan_pending(St#state.pending, #{}, #{}, St) of
    {R, Rd} ->
      backtrack(R, St#state{reads = maps:merge(Reads, Rd)});
    false ->
      D = erlang:unique_integer([positive]),
      decide(Goals, Path, D, Acc, ReadsAcc, St)
  end.

%% Forward checking: the first pending input constraint refuted under the
%% current state (a cheap test, no search). It fails with its path, its
%% refutation, and the tokens of the activations whose exit comes before it
%% on Pending: those activations did not fail, their continuation did. The
%% failure has to look as if it had happened where the goal would have run:
%% every exit passed hands its enclosing activation's reads on, as
%% {exit, ...} does, and puts its token in the reason, as the {tag, ...} it
%% would have pushed does. (Without the reads an enclosing activation's
%% handler, which does not merge its saved reads for a failure of its
%% continuation, loses them, and the enclosing nogoods are learned too
%% general: a first version refuted two satisfiable problems.)
-spec scan_pending(pending(), reason(), reads(), state()) -> false | {reason(), reads()}.
scan_pending([], _Toks, _ExitReads, _St) -> false;
scan_pending([{{exit, Reads0, _, Tok}, _} | Rest], Toks, ExitReads, St) ->
  scan_pending(Rest, Toks#{Tok => []}, maps:merge(Reads0, ExitReads), St);
scan_pending([{{all_from, _, Gs}, P} | Rest], Toks, ExitReads, St) ->
  case scan_inputs(Gs, St) of
    {refuted, R, Rd} -> {maps:merge(maps:merge(Toks, P), R), maps:merge(ExitReads, Rd)};
    false -> scan_pending(Rest, Toks, ExitReads, St)
  end;
scan_pending([_ | Rest], Toks, ExitReads, St) -> scan_pending(Rest, Toks, ExitReads, St).

-spec scan_inputs([goal()], state()) -> {refuted, reason(), reads()} | false.
scan_inputs([], _St) -> false;
scan_inputs([{input, I, _, _} | Gs], St = #state{inputs = Nodes}) ->
  case Nodes of
    #{I := T} ->
      case look_empty(T, St) of
        {refuted, R, Rd} -> {refuted, R#{{input, I} => []}, Rd};
        _ -> scan_inputs(Gs, St)
      end;
    _ -> scan_inputs(Gs, St)
  end;
scan_inputs([_ | Gs], St) -> scan_inputs(Gs, St).

-type look() :: dominant | {refuted, reason(), reads()} | unknown.

%% An alternative of the decision at hand: its continuation is the current
%% Pending, so the continuation nogood all_from/4 would check when the
%% conjunction starts applies too (only here: a conjunction met deeper, or
%% on Pending, continues differently or in another activation).
-spec look_alternative(goal(), state()) -> look().
look_alternative(G = {all, Id, _}, St = #state{bounds = C, tok = Tok, learned = Learned}) ->
  case known_cont(Tok, {Id, 1}, C, Learned) of
    {true, Reads, Reason} -> {refuted, Reason, Reads};
    false -> look(G, St)
  end;
look_alternative(G, St) -> look(G, St).

%% What an alternative does under the current state, without searching it.
%% A nested disjunction is not looked into.
-spec look(goal(), state()) -> look().
look({empty, S}, St) -> look_empty(S, St);
look({consequence, T, PairPath, Read, Epoch}, St) ->
  case look_empty(T, St) of
    {refuted, R, Rd} -> {refuted, maps:merge(PairPath, R), Rd#{Read => Epoch}};
    Other -> Other
  end;
look({all, _Id, Gs}, St) -> look_all(Gs, St, true);
look({phi_tuple, BigS, Neg}, #state{cache = Cache}) ->
  case maps:is_key({phi_tuple, BigS, Neg}, Cache) orelse lists:any(fun(Si) -> achieved(Si, Cache) end, BigS) of
    true -> dominant;
    false -> unknown
  end;
look({fun_explore, T1, T2, P}, #state{cache = Cache}) ->
  case maps:is_key({fun_explore, T1, T2, P}, Cache) orelse achieved(T1, Cache) orelse achieved(T2, Cache) of
    true -> dominant;
    false -> unknown
  end;
look(_, _St) -> unknown.

%% The checks empty/3 and empty_node/3 make before they search.
-spec look_empty(ty:type(), state()) -> look().
look_empty(S, #state{fixed = Fixed, bounds = C, cache = Cache}) ->
  case {ty_node:empty(), ty_node:any()} of
    {S, _} -> dominant;
    {_, S} -> {refuted, #{}, #{}};
    _ ->
      case is_map_key({node, S}, Cache) of
        true -> dominant;
        false ->
          case is_ground(S, Fixed) of
            true ->
              case ty_node:is_empty(S) of
                true -> dominant;
                false -> {refuted, #{}, #{}}
              end;
            false ->
              case known_failure(S, Fixed, C) of
                {true, Reads, Reason} -> {refuted, Reason, Reads};
                false -> unknown
              end
          end
      end
  end.

%% A conjunction is refuted by any refuted conjunct: the conjuncts before it
%% only add pieces and achieved goals, under which the refutation still holds.
-spec look_all([goal()], state(), boolean()) -> look().
look_all([], _St, true) -> dominant;
look_all([], _St, false) -> unknown;
look_all([G | Gs], St, AllDom) ->
  case look(G, St) of
    {refuted, R, Rd} -> {refuted, R, Rd};
    dominant -> look_all(Gs, St, AllDom);
    unknown -> look_all(Gs, St, false)
  end.

% a decision keeps the state it was made under, whose choices are the ones
% below it
-spec decide(untried_alternatives(), reason(), integer(), reason(), reads(), state()) -> boolean().
decide([], _Path, D, Acc, Reads, St) ->
  backtrack(maps:remove(D, Acc), St#state{reads = Reads});
decide([G | Gs], Path, D, Acc, Reads, St = #state{choices = Ch}) ->
  goal(G, Path#{D => []}, St#state{choices = [{decide, Gs, St, Path, D, Acc, Reads} | Ch]}).

% make type T empty
% one activation: it reads into a fresh read set, hands its reads on when it
% exits, and if it fails before it ever exited, {T, the pieces it read that
% predate it} is learned
-spec empty(ty:type(), reason(), state()) -> boolean().
empty(T, Path, St) ->
  case {ty_node:empty(), ty_node:any()} of
    {T, _} -> continue(St);
    {_, T} -> backtrack(Path, St);
    _ -> empty_node(T, Path, St)
  end.

-spec empty_node(ty:type(), reason(), state()) -> boolean().
empty_node(T, Path, St = #state{fixed = Fixed, bounds = C, cache = Cache, epoch = E0, reads = Reads0, tok = Tok0, pending = Pending, choices = Ch}) ->
  case is_map_key({node, T}, Cache) of
    true -> continue(St);
    false ->
      case is_ground(T, Fixed) of
        true ->
          case ty_node:is_empty(T) of
            true -> continue(St);
            false -> backtrack(Path, St)
          end;
        false ->
          case known_failure(T, Fixed, C) of
            {true, Reads, Reason} ->
              backtrack(maps:merge(Path, Reason), St#state{reads = maps:merge(Reads0, Reads)});
            false ->
              Tok = erlang:unique_integer([positive]),
              % a cast from term(): the memo is an ETS table, and this key holds prepared lines
              Prepared = ?assert_type(ty_node:cached({saty_lines, T, Fixed}, fun() -> prepare(ty_node:lines(T), Fixed) end),
                                      [prepared()]),
              all_of({lines, T}, Prepared, Path,
                     St#state{cache = Cache#{{node, T} => []}, reads = #{}, tok = Tok,
                              pending = [{{exit, Reads0, Tok0, Tok}, Path} | Pending], choices = [{activation, T, Tok, E0, Reads0} | Ch]})
          end
      end
  end.

%% The lines of a node, prepared once per node and set of monomorphic
%% variables: a line with a polymorphic variable is its one-sided bound by
%% the NTLV rule -- the smallest such variable singled out against the rest
%% of the line -- and a line without one goes to the constructor level, its
%% monomorphic variables eliminated (Part 1, Lemma C.3/C.11). Constructor
%% lines go first: they are the only lines that can fail on their own.
%% A constructor line is prepared too: if one of its basic kinds is not empty
%% it is a dead line, which goes first since it fails on its own; otherwise
%% it is the lines of its structured components, each a tuple, function or
%% map line.
%% The leaf of a variable line is not a type record but a BDD over nominal
%% tags with type records as leaves (dnf_ty_nominal), so a constructor line
%% is the conjunction of the records of that BDD's lines.
-type variable_dnf_line() :: {[variable()], [variable()], dnf_ty_nominal:type()}.
-type component() :: {tuple_line, tuple_dnf_line()} | {fun_line, function_dnf_line()} | {map_line, map_dnf_line()}.
-type tuple_dnf_line() :: {[ty_tuple:type()], [ty_tuple:type()], ty_bool:type()}.
-type function_dnf_line() :: {[ty_function:type()], [ty_function:type()], ty_bool:type()}.
-type map_dnf_line() :: {[ty_map:type()], [ty_map:type()], ty_bool:type()}.
-type prepared() :: dead | {constructors, integer(), [component()]}
                  | {upper, variable(), ty:type()} | {lower, variable(), ty:type()}.
-spec prepare([variable_dnf_line()], monomorphic_variables()) -> [prepared()].
prepare(Lines, Fixed) ->
  Prepared = [prepare_line(L, Fixed) || L <- Lines],
  {Dead, Rest} = lists:partition(fun(dead) -> true; (_) -> false end, Prepared),
  {Constructors, Bounds} = lists:partition(fun({constructors, _, _}) -> true; (_) -> false end, Rest),
  Dead ++ Constructors ++ Bounds.

-spec prepare_line(variable_dnf_line(), monomorphic_variables()) -> prepared().
prepare_line({[], [], Leaf}, _Fixed) -> prepare_nominal(Leaf);
prepare_line({P, N, Leaf}, Fixed) ->
  case dnf_ty_variable:smallest(P, N, Fixed) of
    {{pos, V}, _} -> {upper, V, ty_node:make(dnf_ty_variable:single(true, P -- [V], N, Leaf))};
    {{neg, V}, _} -> {lower, V, ty_node:make(dnf_ty_variable:single(false, P, N -- [V], Leaf))};
    {{{delta, _}, _}, _} -> prepare_nominal(Leaf)
  end.

%% The nominal leaf of a variable line is empty when each of its lines is: a
%% line whose tags make it empty asks for nothing, any other line asks for
%% its record to be empty (dnf_ty_nominal:normalize_line). The lines are a
%% conjunction, so their components are one constructor goal, and one dead
%% record makes all of it dead.
-spec prepare_nominal(dnf_ty_nominal:type()) -> prepared().
prepare_nominal(Leaf) ->
  Records = [Rec || {Pos, Neg, Rec} <- dnf_ty_nominal:minimize_dnf(Leaf), not nominal_tags_empty(Pos, Neg)],
  case prepare_records(Records, []) of
    dead -> dead;
    {ok, Components} -> {constructors, erlang:unique_integer([positive]), Components}
  end.

%% Whether the tags of a nominal line make it empty whatever its record is:
%% the line with the record of all values is empty. This is the test of
%% dnf_ty_nominal:nominal_line_is_compatible/2, which is not exported.
-spec nominal_tags_empty([ty_nominal:type()], [ty_nominal:type()]) -> boolean().
nominal_tags_empty([], []) -> false;
nominal_tags_empty(Pos, Neg) ->
  Tags = [dnf_ty_nominal:singleton(A) || A <- Pos] ++ [dnf_ty_nominal:negated_singleton(A) || A <- Neg],
  {Empty, _} = dnf_ty_nominal:is_empty(lists:foldl(fun dnf_ty_nominal:intersect/2, dnf_ty_nominal:any(), Tags), #{}),
  Empty.

-spec prepare_records([ty_rec:type()], [component()]) -> dead | {ok, [component()]}.
prepare_records([], Acc) -> {ok, Acc};
prepare_records([Rec | Records], Acc) ->
  case prepare_constructors(Rec) of
    dead -> dead;
    {ok, Components} -> prepare_records(Records, Acc ++ Components)
  end.

-spec prepare_constructors(ty_rec:type()) -> dead | {ok, [component()]}.
prepare_constructors(any) -> dead;
prepare_constructors(empty) -> {ok, []};
prepare_constructors(TyRec) ->
  case basic_empty(TyRec) of
    false -> dead;
    true ->
      {TupDefault, TupArities} = ty_rec:pi(TyRec, ty_tuples),
      {FunDefault, FunArities} = ty_rec:pi(TyRec, ty_functions),
      Components =
        [{tuple_line, L} || L <- dnf_ty_list:minimize_dnf(ty_rec:pi(TyRec, dnf_ty_list))] ++
        [{tuple_line, L} || L <- dnf_ty_bitstring:minimize_dnf(ty_rec:pi(TyRec, dnf_ty_bitstring))] ++
        [{tuple_line, L} || {_Arity, D} <- lists:sort(maps:to_list(TupArities)), L <- dnf_ty_tuple:minimize_dnf(D)] ++
        [{tuple_line, L} || L <- dnf_ty_tuple:minimize_dnf(TupDefault)] ++
        [{fun_line, L} || {_Arity, D} <- lists:sort(maps:to_list(FunArities)), L <- dnf_ty_function:minimize_dnf(D)] ++
        [{fun_line, L} || L <- dnf_ty_function:minimize_dnf(FunDefault)] ++
        [{map_line, L} || L <- dnf_ty_map:minimize_dnf(ty_rec:pi(TyRec, dnf_ty_map))],
      {ok, Components}
  end.

%% A type all of whose variables are monomorphic is a constant for tallying:
%% the subtyping engine decides it, treating those variables as atoms exactly
%% as the delta rule of normalize_line does.
-spec is_ground(ty:type(), monomorphic_variables()) -> boolean().
is_ground(T, Fixed) when map_size(Fixed) =:= 0 ->
  sets:is_empty(ty_node:all_variables(T));
is_ground(T, Fixed) ->
  lists:all(fun(V) -> maps:is_key(V, Fixed) end, sets:to_list(ty_node:all_variables(T))).

% alpha <= B (upper) or B <= alpha (lower), a piece depending on Path
% a piece the current bound already implies changes nothing;
% otherwise the new piece must fit every piece on the other side:
% one consequence per pair, each reading the other piece
-spec bound(upper | lower, variable(), ty:type(), reason(), state()) -> boolean().
bound(Mode, V, B, Path, St = #state{bounds = C, epoch = E}) ->
  Empty = ty_node:empty(),
  Any = ty_node:any(),
  {CL, CU, Ls, Us} = maps:get(V, C, {Empty, Any, [], []}),
  Piece = {B, Path, E},
  {L, U, Ls1, Us1, Others} =
    case Mode of
      upper -> {CL, intersect_bound(B, CU), Ls, [Piece | Us], Ls};
      lower -> {union_bound(B, CL), CU, [Piece | Ls], Us, Us}
    end,
  St1 = St#state{bounds = C#{V => {L, U, Ls1, Us1}}, epoch = E + 1},
  case {L, U} of
    {CL, CU} when is_map_key(V, C) -> continue(St); % implied; a fresh variable still records its piece
    _ -> consequences({Mode, V, B}, [pair(Mode, V, Piece, Other) || Other <- Others], St1)
  end.

% a new piece against a piece on the other side: lower <= upper,
% under both pieces' reasons, reading the other piece
-spec pair(upper | lower, variable(), piece(), piece()) -> {ty:type(), reason(), read(), epoch()}.
pair(upper, V, {U, Path, _}, {L, RL, EL}) -> {ty_node:difference(L, U), maps:merge(RL, Path), {V, lower, L}, EL};
pair(lower, V, {L, Path, _}, {U, RU, EU}) -> {ty_node:difference(L, U), maps:merge(RU, Path), {V, upper, U}, EU}.

%% The consequences of a new piece: for every piece on the other side, the
%% pair must satisfy lower <= upper. Each is an empty goal under the two
%% pieces' reasons, and reads the piece it was paired with.
-spec consequences(term(), [{ty:type(), reason(), read(), epoch()}], state()) -> boolean().
consequences(Id, Pairs, St) ->
  Empty = ty_node:empty(),
  % a pair whose difference is the empty node holds by itself: no goal, no read
  case [{consequence, T, Path, Read, Epoch} || {T, Path, Read, Epoch} <- Pairs, T =/= Empty] of
    [] -> continue(St);
    Goals -> all_of(Id, Goals, #{}, St)
  end.

-spec learn_cont(integer(), position(), {epoch(), reads()}, learned()) -> learned().
learn_cont(Tok, Pos, Entry, Learned = #learned{conts = Conts}) ->
  Mine = maps:get(Tok, Conts, #{}),
  Known = maps:get(Pos, Mine, []),
  case lists:member(Entry, Known) of
    true -> Learned;
    false -> Learned#learned{conts = Conts#{Tok => Mine#{Pos => lists:sublist([Entry | Known], ?NOGOODS_PER_NODE)}}}
  end.

%% An activation's continuation nogoods die with it.
-spec forget_conts(integer(), learned()) -> learned().
forget_conts(Tok, Learned = #learned{conts = Conts}) ->
  Learned#learned{conts = maps:remove(Tok, Conts)}.

-spec known_cont(integer(), position(), bounds(), learned()) -> false | {true, reads(), reason()}.
known_cont(Tok, Pos, C, #learned{conts = Conts}) ->
  case Conts of
    #{Tok := #{Pos := Known}} -> match_conts(Known, C);
    _ -> false
  end.

-spec match_conts([{epoch(), reads()}], bounds()) -> false | {true, reads(), reason()}.
match_conts([], _C) -> false;
match_conts([{E, Reads} | Rest], C) ->
  case present_before(maps:next(maps:iterator(Reads)), E, C, []) of
    {true, Current, Reason} -> {true, Current, Reason};
    false -> match_conts(Rest, C)
  end.

%% present/4 over the reads of pieces older than E, the rest skipped.
-spec present_before(none | {read(), epoch(), maps:iterator(read(), epoch())}, epoch(), bounds(), [{read(), piece()}]) -> false | {true, reads(), reason()}.
present_before(none, _E, C, Found) -> present([], C, Found);
present_before({_Read, Ep, Next}, E, C, Found) when Ep >= E ->
  present_before(maps:next(Next), E, C, Found);
present_before({Read = {V, Side, Node}, _Ep, Next}, E, C, Found) ->
  case C of
    #{V := {_, _, Ls, Us}} ->
      case find_piece(Node, case Side of lower -> Ls; upper -> Us end) of
        false -> false;
        Piece -> present_before(maps:next(Next), E, C, [{Read, Piece} | Found])
      end;
    _ -> false
  end.

%% A nogood applies when every piece it read is present. Its reads come back
%% with the pieces' current epochs, and its reason is the pieces' current
%% reasons.
-spec known_failure(ty:type(), monomorphic_variables(), bounds()) -> false | {true, reads(), reason()}.
known_failure(T, Fixed, C) ->
  % a cast from term(): the nogoods are kept in an ETS table, and only
  % backtrack/2 stores them, as read sets
  case ?assert_type(ty_node:nogoods(T, Fixed), [reads()]) of
    [] -> false;
    Known -> match_nogoods(Known, C)
  end.

-spec match_nogoods([reads()], bounds()) -> false | {true, reads(), reason()}.
match_nogoods([], _C) -> false;
match_nogoods([Reads | Rest], C) ->
  case present(maps:keys(Reads), C, []) of
    {true, Current, Reason} -> {true, Current, Reason};
    false -> match_nogoods(Rest, C)
  end.

%% The reads and reasons of a match are built only once every piece is found.
-spec present([read()], bounds(), [{read(), piece()}]) -> false | {true, reads(), reason()}.
present([], _C, Found) ->
  {true,
   maps:from_list([{Read, E} || {Read, {_, _, E}} <- Found]),
   lists:foldl(fun({_, {_, R, _}}, Acc) -> maps:merge(Acc, R) end, #{}, Found)};
present([Read = {V, Side, Node} | Rest], C, Found) ->
  case C of
    #{V := {_, _, Ls, Us}} ->
      Pieces = case Side of lower -> Ls; upper -> Us end,
      case find_piece(Node, Pieces) of
        false -> false;
        Piece -> present(Rest, C, [{Read, Piece} | Found])
      end;
    _ -> false
  end.

%% The piece of a node among the pieces of one side of a bound.
-spec find_piece(ty:type(), [piece()]) -> piece() | false.
find_piece(_Node, []) -> false;
find_piece(Node, [Piece = {Node, _, _} | _]) -> Piece;
find_piece(Node, [_ | Pieces]) -> find_piece(Node, Pieces).


-spec basic_empty(ty_rec:type_record()) -> boolean().
basic_empty(TyRec) ->
  predefined_empty(TyRec) andalso atom_empty(TyRec) andalso interval_empty(TyRec).

-spec predefined_empty(ty_rec:type_record()) -> boolean().
predefined_empty(TyRec) ->
  {Empty, _} = dnf_ty_predefined:is_empty(ty_rec:pi(TyRec, dnf_ty_predefined), #{}),
  Empty.

-spec atom_empty(ty_rec:type_record()) -> boolean().
atom_empty(TyRec) ->
  {Empty, _} = dnf_ty_atom:is_empty(ty_rec:pi(TyRec, dnf_ty_atom), #{}),
  Empty.

-spec interval_empty(ty_rec:type_record()) -> boolean().
interval_empty(TyRec) ->
  {Empty, _} = dnf_ty_interval:is_empty(ty_rec:pi(TyRec, dnf_ty_interval), #{}),
  Empty.

-spec tuple_line(tuple_dnf_line(), reason(), state()) -> boolean().
tuple_line({[], [], _}, Path, St) -> backtrack(Path, St); % the whole product: never empty
tuple_line({[], Neg = [TNeg | _], Leaf}, Path, St) ->
  Dim = length(ty_tuple:components(TNeg)),
  tuple_line({[ty_tuple:any(Dim)], Neg, Leaf}, Path, St);
tuple_line({Pos, Neg, _}, Path, St) ->
  phi(ty_tuple:components(ty_tuple:big_intersect(Pos)), Neg, Path, St).

-spec map_line(map_dnf_line(), reason(), state()) -> boolean().
map_line({[], [], _}, Path, St) -> backtrack(Path, St);
map_line({[], Neg = [_ | _], Leaf}, Path, St) ->
  P1 = ty:tuples(ty_tuples:singleton(2, dnf_ty_tuple:any())),
  P2 = ty:functions(ty_functions:singleton(2, dnf_ty_function:any())),
  map_line({[ty_map:map(P1, P2)], Neg, Leaf}, Path, St);
map_line({Pos, Neg, _}, Path, St) ->
  phi(ty_tuple:components(ty_tuple:big_intersect(Pos)), Neg, Path, St).

-spec phi([ty:type()], [ty_tuple:type()], reason(), state()) -> boolean().
phi(BigS, Neg0, Path, St = #state{cache = Cache, pending = Pending}) ->
  Neg = relevant_tuples(BigS, Neg0),
  Key = {phi_tuple, BigS, Neg},
  case Cache of
    #{Key := _} -> continue(St);
    _ ->
      case lists:any(fun(Si) -> achieved(Si, Cache) end, BigS) of
        true -> continue(St#state{cache = Cache#{Key => []}});
        false -> any_of(phi_alternatives(BigS, Neg), Path, St#state{pending = [{{achieve, Key}, Path} | Pending]})
      end
  end.

%% A component goal that holds without touching C: a node achieved or
%% assumed on the path, or the empty node itself.
-spec achieved(ty:type(), cache()) -> boolean().
achieved(T, Cache) ->
  is_map_key({node, T}, Cache) orelse T =:= ty_node:empty().

-spec phi_alternatives([ty:type()], [ty_tuple:type()]) -> [goal()].
phi_alternatives(BigS, Neg) ->
  Components = [{empty, Si} || Si <- BigS],
  case Neg of
    [] -> Components;
    [Ty | N] -> Components ++ [{all, {{phi_tuple, BigS, Neg}, phi_tuple_without}, without([], BigS, ty_tuple:components(Ty), N)}]
  end.

%% A negated tuple with a component disjoint from the one of BigS takes
%% nothing away (BigS \ Ty = BigS), so the search goes on with the next: the
%% disjoint tuple test of dnf_ty_tuple:phi_norm. Only the head is tested, the
%% tail when its turn comes, with the BigS it then has.
-spec relevant_tuples([ty:type()], [ty_tuple:type()]) -> [ty_tuple:type()].
relevant_tuples(_BigS, []) -> [];
relevant_tuples(BigS, Neg = [Ty | N]) ->
  case lists:any(fun({S, T}) -> ty_node:difference(S, T) =:= S end, lists:zip(BigS, ty_tuple:components(Ty))) of
    true -> relevant_tuples(BigS, N);
    false -> Neg
  end.

%% One goal per component of the negated tuple: BigS with that component
%% taken away from its own. Before holds the components of BigS already
%% passed, last first; BigS has a component for each one of the tuple.
-spec without([ty:type()], [ty:type()], [ty:type()], [ty_tuple:type()]) -> [goal()].
without(_Before, _BigS, [], _N) -> [];
without(Before, BigS, [NComp | Rest], N) ->
  [S | After] = ?assert_pattern([_ | _], BigS),
  [{phi_tuple, lists:reverse(Before, [ty_node:difference(S, NComp) | After]), N} | without([S | Before], After, Rest, N)].

-spec function_line(function_dnf_line(), reason(), state()) -> boolean().
function_line({Pos, Neg, _}, Path, St) ->
  Dom = ty_node:disjunction([ty_function:domain(F) || F <- Pos]),
  NotDom = ty_node:negate(Dom),
  Alternatives =
    [{all, {fun_phi_refute, Pos, F},
      [{empty, ty_node:intersect(ty_function:domain(F), NotDom)},
       {fun_explore, ty_function:domain(F), ty_node:negate(ty_function:codomain(F)), Pos}]}
     || F <- Neg],
  any_of(Alternatives, Path, St).

-spec explore(ty:type(), ty:type(), [ty_function:type()], reason(), state()) -> boolean().
explore(T1, T2, P0, Path, St = #state{cache = Cache, pending = Pending}) ->
  P = relevant_arrows(T1, T2, P0),
  Key = {fun_explore, T1, T2, P},
  case Cache of
    #{Key := _} -> continue(St);
    _ ->
      case achieved(T1, Cache) orelse achieved(T2, Cache) of
        true -> continue(St#state{cache = Cache#{Key => []}});
        false -> any_of(explore_alternatives(T1, T2, P), Path, St#state{pending = [{{achieve, Key}, Path} | Pending]})
      end
  end.

-spec explore_alternatives(ty:type(), ty:type(), [ty_function:type()]) -> [goal()].
explore_alternatives(T1, T2, P) ->
  Split = case P of
    [] -> [];
    [F | Ps] ->
      S1 = ty_function:domain(F),
      S2 = ty_function:codomain(F),
      [{all, {{fun_explore, T1, T2, P}, fun_phi},
        [{fun_explore, T1, ty_node:intersect(T2, S2), Ps},
         {fun_explore, ty_node:difference(T1, S1), T2, Ps}]}]
  end,
  [{empty, T1}, {empty, T2} | Split].

%% An arrow whose domain is disjoint from T1, or whose codomain contains T2,
%% changes neither side of the split, so the search goes on with the next:
%% dnf_ty_function:irrelevant_arrow_norm.
-spec relevant_arrows(ty:type(), ty:type(), [ty_function:type()]) -> [ty_function:type()].
relevant_arrows(_T1, _T2, []) -> [];
relevant_arrows(T1, T2, P = [F | Ps]) ->
  case ty_node:difference(T1, ty_function:domain(F)) =:= T1
       orelse ty_node:intersect(T2, ty_function:codomain(F)) =:= T2 of
    true -> relevant_arrows(T1, T2, Ps);
    false -> P
  end.

% identical nodes need no engine call; the empty and any nodes are units
-spec union_bound(T, T) -> T when T :: ty:type().
union_bound(A, A) -> A;
union_bound(A, B) ->
  case ty_node:empty() of
    A -> B;
    B -> A;
    _ -> ty_node:union(A, B)
  end.

-spec intersect_bound(T, T) -> T when T :: ty:type().
intersect_bound(A, A) -> A;
intersect_bound(A, B) ->
  case ty_node:any() of
    A -> B;
    B -> A;
    _ -> ty_node:intersect(A, B)
  end.
