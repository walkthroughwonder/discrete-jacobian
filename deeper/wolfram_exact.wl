(* wolfram_exact.wl

   The random-order chain solved exactly in Wolfram Language, from the rule text
   alone. Nothing is read from the Python or C++ side. The rule is applied by the
   pattern matcher (ReplaceList), states are identified with CanonicalGraph, the
   states that cannot reach a frozen one are found with VertexInComponent, and
   the probabilities of freezing are the exact solution of the averaging
   equations (LinearSolve over the rationals).

   The output is compared with ccc_exact.py through two things that do not depend
   on any canonical form: the mean probability, and the SHA-256 of the list of
   all probabilities sorted by value, written "p/q" and joined by commas.

   Usage:  exactSolve[5]        (6 seconds; E = 6 needs more than a five-minute limit)  *)

rule[s_] := Join[
   ReplaceList[s, ({p___, {a_, a_}, q___, {b_, c_}, r___} /; a =!= b && a =!= c && b =!= c) :> {p, q, r, {a, b}, {c, a}}],
   ReplaceList[s, ({p___, {b_, c_}, q___, {a_, a_}, r___} /; a =!= b && a =!= c && b =!= c) :> {p, q, r, {a, b}, {c, a}}]];
restart[s_] := Map[If[#[[1]] =!= #[[2]] && Count[s, {#[[2]], w_} /; w =!= #[[2]]] == 0, {#[[2]], #[[2]]}, #] &, s];
enc[s_] := Graph[Flatten[MapIndexed[{v[#1[[1]]] -> e[First[#2]], e[First[#2]] -> v[#1[[2]]]} &, s]]];
key[s_] := Sort[EdgeList[CanonicalGraph[enc[s]]]];
extend[s_] := With[{n = Max[s, 0] + 2}, Flatten[Table[Append[s, {u, w}], {u, n}, {w, n}], 1]];
classes[0] = {{}};
classes[n_] := classes[n] = DeleteDuplicatesBy[Flatten[extend /@ classes[n - 1], 1], key];

exactSolve[n_] := Module[{cl = classes[n], m, idx, succ, rst, frozen, nxt, g, can, trans, pos, f, rows, rhs, x, str},
   m = Length[cl];
   idx = AssociationThread[key /@ cl, Range[m]];
   succ = Table[Counts[idx[key[#]] & /@ rule[s]], {s, cl}];           (* successor -> number of matches *)
   rst = Table[idx[key[restart[s]]], {s, cl}];
   frozen = Table[Length[succ[[i]]] == 0 && rst[[i]] == i, {i, m}];
   nxt = Table[If[Length[succ[[i]]] == 0, {rst[[i]]}, Keys[succ[[i]]]], {i, m}];
   g = Graph[Range[m], Flatten[Table[DirectedEdge[i, t], {i, m}, {t, DeleteCases[nxt[[i]], i]}]]];
   can = VertexInComponent[g, Flatten[Position[frozen, True]]];        (* states that can freeze *)
   trans = Select[can, ! frozen[[#]] &];
   pos = AssociationThread[trans, Range[Length[trans]]];
   f = ConstantArray[0, m];                                            (* 0 on the states that cannot freeze *)
   Do[If[frozen[[i]], f[[i]] = 1], {i, m}];
   rows = {}; rhs = ConstantArray[0, Length[trans]];
   Do[Module[{i = trans[[r]], w},
      w = If[Length[succ[[i]]] == 0, <|rst[[i]] -> 1|>, succ[[i]]];
      AppendTo[rows, {r, r} -> Total[w]];
      KeyValueMap[Function[{t, c}, If[KeyExistsQ[pos, t], AppendTo[rows, {r, pos[t]} -> -c], rhs[[r]] += c f[[t]]]], w]], {r, Length[trans]}];
   x = LinearSolve[SparseArray[rows, {Length[trans], Length[trans]}], rhs];
   If[! VectorQ[x, NumericQ], Return["LinearSolve failed"]];
   Do[f[[trans[[r]]]] = x[[r]], {r, Length[trans]}];
   str = StringRiffle[(ToString[Numerator[#]] <> "/" <> ToString[Denominator[#]]) & /@ Sort[f], ","];
   <|"E" -> n, "universes" -> m, "frozen" -> Count[frozen, True], "immortal" -> m - Length[can], "transient" -> Length[trans],
     "meanPfreeze" -> Mean[f], "distinctValues" -> Length[Union[f]], "sha256OfSortedValues" -> Hash[StringToByteArray[str], "SHA256", "HexString"]|>];
