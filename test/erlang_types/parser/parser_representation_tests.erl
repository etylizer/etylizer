-module(parser_representation_tests).

-include_lib("eunit/include/eunit.hrl").
-include_lib("test/erlang_types/erlang_types_test_utils.hrl").

variable_test() ->
  global_state:with_new_state(fun() ->
    Ty = ty_parser:parse({var, alpha}),
    Tyy = ty_node:dump(Ty),
    #{{node, 1} := {node, _, {leaf, Any}, {leaf, Empty}}} = Tyy,
    gt = dnf_ty_nominal:compare(Any, Empty),
    ok
  end).

% {leaf,0},#{1 => {leaf,0}} should simplify to {{leaf,0},#{}}
redundant_default_test() ->
  global_state:with_new_state(fun() ->
    Ty = ty_parser:parse(f([tany()], tany())),
    Ty2 = ty_node:negate(Ty),
    Ty3 = ty_node:intersect(Ty, Ty2),
    true = dnf_ty_variable:empty() =:= ty_node:load(Ty3)
  end).

% parser should map sub-structures of a recursive type to the same ID
% across parse passes
share_sub_recursive_types_test() ->
  {ok, [System]} = file:consult("test_files/erlang_types/parser/system_rec"),
  with_symtab(fun() -> 
    Ty = ty_parser:parse(tnamed(ty)),
    Ty2 = ty_parser:parse(tnamed(ty_tuple)),
    true = Ty =:= ty_node:union(Ty, Ty2),
    ok
  end, System).

share_same_recursive_types_test() ->
  {ok, [System]} = file:consult("test_files/erlang_types/parser/system_rec"),
  with_symtab(fun() -> 
    Ty = ty_parser:parse(tnamed(ty)),
    Ty2 = ty_parser:parse(u([tnamed(ty)])),
    true = Ty =:= Ty2,
    ok
  end, System).

% types parsed to the same structure should be shared
% across parse passes
share_simple_types_test() ->
  global_state:with_new_state(fun() ->
    Ty2 = ty_parser:parse(ttuple1(i([b(foo)]))),
    Ty2 = ty_parser:parse(ttuple1(b(foo))),
    ok
  end).

share_simple_types_2_test() ->
  global_state:with_new_state(fun() ->
    Ty = ttuple1(b(foo)),
    TyParsed = ty_parser:parse(Ty),

    Ty2 = ttuple1(u([b(foo)])),
    TyParsed = ty_parser:parse(Ty2),
    TyParsed = ty_parser:parse(Ty2),
    ok
  end).

share_topological_recursive_types_test() ->
  {ok, [System]} = file:consult("test_files/erlang_types/parser/system_topological"),
  with_symtab(fun() ->
    Ty = {tuple, [
      {tuple, [{tuple, [{tuple, [{singleton, bar}, {singleton ,foo}]}]}]},
      {tuple, [{tuple, [{named, noloc, {ty_ref, '.', c, 0}, []}]}]},
      {named, noloc, {ty_ref, '.', e, 0}, []}
    ]},
    TyP = ty_parser:parse(Ty),

    Ty2 = {tuple, [ % root
      {intersection, [{tuple, [{tuple, [{tuple, [{singleton, bar}, {singleton ,foo}]}]}]}]}, %a %b % d, k
      {intersection, [{tuple, [{tuple, [{named, noloc, {ty_ref, '.', c, 0}, []}]}]}]}, % f, c
      {intersection, [{named, noloc, {ty_ref, '.', e, 0}, []}]} % e
    ]},
    TyP = ty_parser:parse(Ty2),
    ok
  end, System).

share_local_isomorphic_recursion_test() ->
  with_symtab(
    fun() -> 
        A = ty_parser:parse(tnamed(a)),
        Eval = ty_parser:unparse(A),
        AA = ty_parser:parse(Eval),

        B = ty_parser:parse(tnamed(b)),
        Eval2 = ty_parser:unparse(B),
        AA = ty_parser:parse(Eval2),
        ok
    end,
    #{ 
      {ty_key,'.','a',0} => {ty_scheme,[], {mu, {mu_var,'aasd'}, {tuple,[{mu_var,'aasd'}]}} },
      {ty_key,'.','b',0} => {ty_scheme,[], {mu, {mu_var,'bd'}, {tuple,[{mu_var,'bd'}]}} }
     }).

share_same_name_after_unparse_test() ->
  with_symtab(
    fun() -> 
        Named = tnamed(a),
        A = ty_parser:parse(Named),
        Named = ty_parser:unparse(A),
        ok
    end,
    #{ 
      {ty_key,'.','a',0} => 
      {ty_scheme,[], {tuple,[ {named,{internal, ty_parser},{ty_ref,'.','a',0},[]} ]}}
     }).

% TODO
% we have support for detecting isomorphic locally anonymous recursive type via DeBrujin indices
% but no support for detecting isomorphic named types
share_isomorphic_recursive_types_test() ->
  with_symtab(
  fun() -> 
    _Node = 
      {mu, {mu_var,'$node_1'},
        {mu, {mu_var,'$node_2'},
             {tuple, [{singleton, b}, {mu_var,'$node_2'}]}
            }},
    % Parsed = ty_parser:parse(Node),
    % io:format(user,"~n=============~nFin~n~p~n~p~n", [Parsed, ty_node:dump(Parsed)]),
    %
    % Eval = ty_parser:unparse(Parsed),
    % io:format(user,"~p~n", [Eval]),
    %
    %
    % Parsed2 = ty_parser:parse(Eval),
    % io:format(user,"~n=============~nFin~n~p~n~p~n", [Parsed2, ty_node:dump(Parsed2)]),
    % Eval2 = ty_parser:unparse(Parsed2),
    % io:format(user,"~p~n", [Eval2]),

    ok
  end,
  #{}).

% just for debugging
% debug_parser_test() ->
%   with_symtab(
%     fun() -> 
%         % check if b can be reverse mapped even though its contained only as a sub-term in a
%         ty_parser:parse(tnamed(a)),
%         % TODO unstable test, how to get the node for {named, 'b'} without parsing it?
%         Named = tnamed(b),
%         Named = ty_parser:unparse({node, 4}),
%         ok
%     end,
%   #{
%     {ty_key,'.','b',0} => {ty_scheme, [], {var, alpha}},
%     {ty_key,'.','a',0} => {ty_scheme,[],
%       {union,[{tuple,[{union,[
%         {named,{internal, ty_parser},{ty_ref,'.','a',0},[]},
%         {named,{internal, ty_parser},{ty_ref,'.','b',0},[]}
%       ]}, 
%       {intersection,[
%         {named,{internal, ty_parser},{ty_ref,'.','a',0},[]},
%         {named,{internal, ty_parser},{ty_ref,'.','b',0},[]}
%       ]}]},
%       {tuple,[{named,{internal, ty_parser},{ty_ref,'.','a',0},[]}]} ]}} 
%    }).

mu_overlap_test() ->
  with_symtab(
    fun() -> 
      Node = 
        {mu, {mu_var,'$node_1'},
          {tuple, [
            {mu, {mu_var,'$node_2'}, {tuple, [{mu_var,'$node_2'}]} }, 
            {mu, {mu_var,'$node_3'}, {union, [
              {tuple, [{mu_var,'$node_3'}]}, 
              {tuple, [
                {mu, {mu_var,'$node_2'}, {union, [
                    {tuple,[{mu_var,'$node_3'}]}, {tuple,[{mu_var,'$node_2'}]}
                ]}}, 
                {mu_var,'$node_3'}
              ]}]}
            }]
          }
        },
      Parsed = ty_parser:parse(Node),
      4 = length(maps:keys(ty_node:dump(Parsed))),
      ok
    end,
  #{}).

parse_bug_test() ->
  {ok, [ListToParse]} = file:consult("test_files/erlang_types/parser/ast_bug"),
  {ok, [Tab]} = file:consult("test_files/erlang_types/parser/ast_bug.tab"),
  % io:format(user, "~p~n", [Tab]),
  
  with_symtab(fun() -> 
    [ty_parser:parse(RawTy) || RawTy <- ListToParse],
    ok
  end, Tab).

parse_bug2_test() ->
  {ok, [ListToParse]} = file:consult("test_files/erlang_types/parser/ast_bug2"),
  global_state:with_new_state(fun() ->
    [ty_parser:parse(RawTy) || RawTy <- ListToParse],
    ok
                 end).


% Minimal reproduction of the consed self-ref.
% A recursive named type whose tuple has two fields that both reference itself
% via different list types (list vs nonempty_list | []) triggers the same crash:
% after consing, the two list-of-self fields produce identical descriptors in the
% same SCC, and the self-referencing node is looked up after being removed from
% ResultMapping.
parse_consed_self_ref_nosymtab_test() ->
  with_symtab(
    fun() ->
      ty_parser:parse(tnamed(expr)),
      ok
    end,
    #{
      {ty_key, '.', expr, 0} => {ty_scheme, [],
        {tuple, [{list, tnamed(expr)},
                 {union, [{nonempty_list, tnamed(expr)}, {empty_list}]}]}}
    }).

% a mu parsed again outside the queue reuses its node; the list in its body
% expands to a mu with a fresh name, converting the body again gave another record
reparse_mu_test() ->
  global_state:with_new_state(fun() ->
    X = {mu_var, 'X'},
    L = {mu, X, u([{list, tint()}, {cons, tatom(), X}])},
    Ty = ty_parser:parse(L),
    Ty2 = ty_parser:parse(u([L, tatom()])),
    true = Ty2 =:= ty_node:union(Ty, ty_parser:parse(tatom())),
    ok
  end).

% X is the same nameless mu in t(a) and t(b), below a different Z. The terms
% that mention X must not share a node across the two parses.
% Z = [] | {Tag, X},  X = {Z, Y},  Y = [] | {X, Y}
nested_mu_other_outer_binder_test() ->
  Z = {mu_var, 'Z'}, X = {mu_var, 'X'}, Y = {mu_var, 'Y'},
  T = fun(Tag) ->
    {mu, Z, u({empty_list}, {tuple, [b(Tag),
      {mu, X, {tuple, [Z, {mu, Y, u({empty_list}, {tuple, [X, Y]})}]}}]})}
  end,
  % the Z reached through Y and X has the tag
  ZTag = fun(Tag) -> u({empty_list}, {tuple, [b(Tag), tany()]}) end,
  Bound = fun(Tag) ->
    u({empty_list}, {tuple, [tany(), {tuple, [tany(),
      u({empty_list}, {tuple, [{tuple, [ZTag(Tag), tany()]}, tany()]})]}]})
  end,
  global_state:with_new_state(fun() ->
    _ = ty_parser:parse(T(a)),
    Tb = ty_parser:parse(T(b)),
    true = ty_node:leq(Tb, ty_parser:parse(Bound(b))),
    false = ty_node:leq(Tb, ty_parser:parse(Bound(a))),
    ok
  end).
