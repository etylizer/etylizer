# One engine, four modes: subtyping, normalize, SaTy, tally

Subtyping (`ty_node:is_empty`), tally's normalization (`ty_node:normalize`), SaTy
(`esaty:is_satisfiable`) and full tallying (`etally:tally`) walk the same
decomposition of a type. They differ in which variables are fixed, what AND and
OR mean, and what they return. This note records the correspondence, the
evidence for it, and what it means for caching.

## The decomposition they share

For a tuple line with positive intersection `S = (S1..Sn)` and negatives `N`,
all of them implement

```
phi(S, [])      = OR_i  empty(S_i)
phi(S, [T | N]) = OR_i  empty(S_i)  OR  AND_i phi(S[i := S_i \ T_i], N)
```

The minimized DNF lines, the function-line `explore` and the tuple encoding of
maps line up the same way, down to `replace_at` building
`ty_node:difference(H, NComp)` in each copy.

| | OR | AND | leaf | "yes" / "no" | revisiting a node |
|---|---|---|---|---|---|
| `dnf_ty_tuple:phi/3` (subtyping) | `orelse` | `andalso` | `ty_node:is_empty/2` | `true` / `false` | assume `true` |
| `dnf_ty_tuple:phi_norm/4` (normalize) | `constraint_set:join` | `constraint_set:meet` | `ty_node:normalize/3` | `[[]]` / `[]` | assume `[[]]` |
| `esaty:phi/4` (SaTy) | choice point (`any_of`) | pending conjunction (`all_of`) | `{empty, Si}` goal | `continue` / `backtrack` | skip via path cache X |

## The modes

| mode | question | fixed variables | output |
|---|---|---|---|
| subtyping | `∀σ. σ(S) ≤ σ(T)` | all | boolean |
| SaTy | `∃σ. σ(S) ≤ σ(T)` | the problem's | boolean, plus one bound map as witness |
| normalize | every way to make `S \ T` empty | the problem's | set of (unsaturated) constraint sets |
| tally | every `σ` | the problem's | every substitution |

The equations:

- `subty(S, T) = is_empty(S \ T) = normalize(S \ T, all variables) == [[]] = saty([{S, T}], all variables)`
- `esaty = normalize + saturate`, fused, one path at a time
- `normalize = esaty + enumeration − saturation`
- `tally = normalize + saturate + solve = esaty + enumeration + solve`

### Subtyping is normalization with every variable fixed

With every variable fixed the two follow the same rules:

- **Variable lines.** `dnf_ty_variable:is_empty_line` ignores variables.
  `smallest/3` sorts fixed variables last, so with all fixed it returns
  `{delta, _}` and `normalize_line` goes straight to `ty_rec:normalize` on the leaf.
- **No bound is ever emitted**, so every result is `[]` or `[[]]`, and `meet` /
  `join` on those values hit their first clauses: `andalso` / `orelse`.
- **Same coinduction.** The assumption on a revisit is the "yes" value, and both
  restore the cache they were called with on a "no".
- **Same leaves.** The atom, interval and predefined modules decide with their own
  local `is_empty` (`dnf_ty_atom:normalize/3`, "Fig. 3 Line 3").

### Subtyping is SaTy with every variable fixed

Subtyping asks `∀σ`, SaTy asks `∃σ`. With no polymorphic variable left to bind,
the only σ is the identity on the fixed variables, and the `∃σ` machinery
degenerates:

- No NTLV leaf fires, so the bound map `C` stays empty.
- With no bounds nothing is read, so reasons stay empty, and everything built on
  them is inert: backjumping (`zqmrkstt`), activation nogoods (`kowkwups`),
  continuation nogoods (`xsuymoll`), bound pieces and epochs (`lrmpoxzq`),
  consequence goals of a tightened pair (`ktkzpmzu`).
- A choice point has no state to restore, so `any_of` is a plain OR and
  `backtrack` means "try the next disjunct".
- What is left is the AND/OR evaluation of the same decomposition, with the
  achieved-goal cache X in the role of `is_empty`'s assumption map.

### normalize versus SaTy

| | SaTy | normalize |
|---|---|---|
| OR | commit to one alternative, backtrack | `join`, keep every branch |
| AND | push onto pending | `meet`, merging bounds per variable (`join_var_eq`: union of lowers, intersection of uppers) |
| leaf (NTLV) | merge one bound into `C` | one singleton constraint set |
| saturation | posed eagerly as goals, so a successful path is saturated by construction | separate phase: `etally` runs `tally_normalize`, then `tally_saturate` |
| reuse | path cache X, nogoods, backjumping | memo per `{node, Fixed}`, `phi_norm` memo |

The last row is why they prune differently. `normalize`'s result is a function
of the node and the fixed variables, so it can be memoized and kept in ETS.
SaTy's intermediate results depend on the bounds on the current path, so it
learns nogoods conditioned on the bounds an activation read instead.

So SaTy is not lazy tallying: there is no normalization result it computes on
demand. `esaty` never calls `ty_node:normalize` and does not use
`constraint_set`. It keeps the rule set (minimized lines, decompositions, NTLV
via `dnf_ty_variable:single` / `smallest`, saturation's consequence) but
produces a single witness instead of the solution space.

## Evidence

Both correspondences were checked by instrumenting `ty_node:is_empty/1`: every
verdict that was not already cached was recomputed in the other mode, and the
two were compared.

| comparison | suite | checks | with type variables | mismatches |
|---|---|---|---|---|
| `is_empty(T)` vs `normalize(T, all_variables(T)) == [[]]` (on `dev`) | tally + `tycheck_simple` (1289 tests pass) | 7,250 | 3,050 (76 of them empty) | 0 |
| `is_empty(T)` vs `esaty:is_satisfiable([{T, empty}], all_variables(T))` | tally (72 tests pass) | 250+ | 95 | 0 |
| same | `tycheck_simple` (785 tests before the run was interrupted by a suspend) | 1,750 | 946 | 0 |

For the SaTy comparison the build disabled `mnzstvky`'s ground-goal delegation,
so the search really walked the goals instead of calling `is_empty` back, which
would have made the comparison circular.

## Why normalize and SaTy call subtyping

The traversals themselves never do; `phi_norm`, `bdd.hrl`'s `normalize/3` and
the `esaty` goals recurse into their own copy.

- **tally**, in the constraint-set algebra (`constraint_set.erl`):
  - `is_smaller/2`: `ty_node:leq(T1, S1) andalso ty_node:leq(S2, T2)`, for
    subsumption pruning in `join` / `may_add` and `minimize`;
  - `pick_bounds_in_c/2`: `ty_node:is_empty(S) orelse ty_node:leq(any, T)`, so
    that `saturate` skips bounds that hold under every substitution.

  Both are `∀σ` shortcuts: `∀σ` implies `∃σ`, so a "yes" lets the work be
  skipped and a "no" only costs a missed pruning. Where the converse would be
  needed the code uses normalize (`is_unsatisfiable/2`; see the comment in
  `join_var_eq`: "we can't use a subtype check here, as we need to consider
  polymorphic variables properly").
- **SaTy**, for ground goals only (`mnzstvky`, `esaty:empty_node/3`): when all of
  a goal's variables are fixed, the all-fixed answer is exact both ways.

What subtyping has that the others do not is a consequence of having no free
variables: its answer depends on the node alone, so its ETS cache (`?CACHE`) is
valid for the whole run. `normalize`'s ETS cache is keyed by
`{TyNode, FixedVariables}`, which changes between tally problems, and SaTy's
cache belongs to the current path. Calling subtyping is how both reuse a
verdict across problems.

## Consequences for caching: the `qx` story

- `ty_node:normalize/3` has keyed its coinductive cache by the node since
  `qyopulll` (git `41574278`, 2026-05-31, "[Optimization] subst:clean_cons —
  top-level peeling …"). That commit is on `dev` only: `main`'s tip
  `ef8fc735` is its parent, and PR #3 (`dev` → `main`) is still open.
- `qx` (`qxpszzwk`, branch `hashing-1`, PR #14) applies the same key to
  `is_empty/2`. On `dev` it changes nothing: CI 1m 38s vs 1m 37.7s, locally
  365.3/363.6 s vs 365.5/364.9 s. v6's hot coinductive loop is `normalize/3`,
  which already had the cheap key.
- Under SaTy the same change is decisive, because SaTy moved that work into
  `is_empty`:

  | engine | `is_empty/2` calls in the run | largest single check | checks above 20k calls |
  |---|---|---|---|
  | `dev` (v6) | ~13M | 88,622 calls, 210 ms | 3 |
  | SaTy (on `pwtt`, with `vwsv` + `utwq`) | ~30M | 22,619,513 calls | 8 |

  The `dev` total is a lower bound: 8 functions hit the 20 s limit in that
  run. The totals are closer than the peaks, so SaTy does not ask many more
  emptiness questions; it asks a few enormous ones.

  In that largest check (inside `ast_transform:trans_guards/3`) 22,619,071 of
  the calls are cache hits. Before node keys every hit hashed a deep BDD
  descriptor: `trans_guards/3` goes from over 60 s to about 9 s locally.

### Node keys rely on consing

A recursive type closes its cycle through the node itself
(`define(E, tuple1(E))`), so plain cycles terminate with any key. Nodes the
check builds on the way (`phi`'s `ty_node:difference(H, NComp)`) only hit a
node-keyed cache because `opcache` / `make` return the existing node for an
equal descriptor. With `difference/2` patched to define a fresh node each time,
`is_empty(L \ M)` for `L = {L} ∪ {}`, `M = {M} ∪ {}` does not terminate under
node keys (10,422 calls, 5,212 distinct nodes in 5 s) and terminates in 3 calls
under descriptor keys. Before `qx`, consing was an optimization for emptiness;
after it, consing is required for termination.

### Descriptor semantics at node-key speed

A canonical node per descriptor, recorded in `define/2` (where `UNIQUETABLE`
already hashes the descriptor), gives the descriptor key's semantics with a
small key. Local measurements, 60 s limit, on top of `pwtt`:

| variant | cache key | total per run (s) | `trans_guards/3` (s) |
|---|---|---|---|
| B+F | descriptor (before `qx`) | 194.2, 191.4 | >60 (timeout) |
| B+C+F | node (`qx`) | 136.5, 131.6, 133.7 | 9.06, 8.50, 8.42 |
| B+C+F | canonical, looked up on every call | 138.6, 139.9 | 17.98, 17.99 |
| B+C+F | canonical, looked up only on a miss | 129.4, 128.9 | 8.26, 8.34 |

The canonical key on every call costs an `ets:lookup_element` (about 430 ns),
and in the hot check that doubles the time while producing zero hits on a
duplicate node. Looking it up only on a miss keeps the hit path of the node key
and restores descriptor semantics. Both canonical variants also brought
`ast_check:check_ty/5` from 4.35 s to 2.47 s and `ast_transform:trans_ty/3`
from 4.20 s to 1.59 s (both otherwise run into error localization's 4 s
cutoff); the cause was not pinned down.

## Proposals

### An `allvars` mode and a projected cache key

- Pass `all` instead of a map of fixed variables: every variable is delta,
  results are Boolean by construction, and `is_empty(T)` becomes
  `normalize(T, all) =:= [[]]`. The key `{Node, all}` is effectively the node,
  i.e. the run-wide cache subtyping has today, and every intermediate verdict
  can go to ETS as `is_empty/1` already does.
- More generally, a result can only depend on the fixed variables that occur in
  the node, so normalization can key by `{Node, Fixed ∩ vars(Node)}`. When
  `vars(Node) ⊆ Fixed` that is `{Node, all}`: tally's variable-free
  sub-problems hit the subtyping verdicts and vice versa, and results are
  shared across tally problems whose monomorphic variables differ outside the
  node. `pwtt` makes `vars(Node)` cheap (per-node `all_variables` cache).
- To watch: the hit path must cost what `is_empty/2`'s costs today;
  shortcuts valid only for `∀σ` (the phi′ pruning via `leq` in
  `dnf_ty_function:phi/4`) must be gated to `all`; memo entries (`phi_norm`)
  must be filtered before verdicts go to ETS.

### One decomposition, several drivers

Write the decomposition once, as data, and put the meaning of AND / OR / leaf
into drivers:

```erlang
-spec expand(goal(), monomorphic_variables() | all) -> formula().
-type formula() :: true | false
                 | {'or', [goal()]} | {'and', [goal()]}   % sub-goals, expanded only when reached
                 | {bound, variable(), lower | upper, ty_node:type()}.

%% drivers over the same expand/2
is_empty(Node)              %% Boolean, short-circuit, coinductive cache keyed by node
normalize(Node, Fixed)      %% join / meet, cache keyed by {node, Fixed}
esaty:is_satisfiable(Cs, F) %% stacks, choice points, nogoods
```

The duplication has a cost that is visible in the history: three of the five
engine commits split out of `xpwx` port an optimization from one copy to
another — `vwsv` (`is_empty` walks the minimized lines "as `normalize/3`
walks"), `utwq` / `qx` (node keys, which `normalize/3` had), `qstv` (memoize
`phi` "as `phi_norm` already does"). SaTy's `goal/2` case expression is already
`expand` and the search driver interleaved.

## Open questions

- **All solutions from SaTy.** One successful path is one saturated constraint
  set, so one substitution looks reachable without building constraint sets.
  All solutions means every successful path, and several SaTy prunings are
  sound for the yes/no question but skip other solutions (skipping goals
  already achieved on the path, `oozqttkl`; skipping decisions already
  achieved, `ryqvkkkk`); they would have to be disabled or made
  solution-preserving in an enumeration mode.
- **Canonical-on-miss with the record cache** (`xrpr` / `qstv`): the miss logic
  would have to go into `memo_lookup` / `memo_false`; not measured.
- **`allvars` and the projected key**: not implemented or measured.
- **Complexity.** Subtyping is the special case of tallying, so tallying is at
  least as hard; no separation beyond that is claimed here.

Measurements are local unless marked CI: one corpus (etylizer's own `src`
through the metrics cell), 2–3 repetitions, several runs in parallel, OTP 28
locally versus OTP 29 on CI.
