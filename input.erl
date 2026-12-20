-module(input).
-compile(export_all).

-type r(A) :: string() | {r(A)}.

-spec id(r(A)) -> r(A).
id(A) -> A.

-spec id_int(r(integer())) -> r(integer()).
id_int(A) -> id(A).
