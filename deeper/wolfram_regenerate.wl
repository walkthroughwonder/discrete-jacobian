(* wolfram_regenerate.wl

   States, matches, restarts and aeon endings of the splice system for small E,
   regenerated from the rule text alone with tools neither author of this
   repository wrote:

     - the Wolfram Language pattern matcher (ReplaceList) applies the rule;
     - CanonicalGraph identifies isomorphic states;
     - the Wolfram Function Repository's MultiwaySystem explores every update order.

   The only inputs are the two definitions `rule` and `restart` below. The output is
   a fingerprint per E that ref_fingerprint.py computes independently from the
   Python reference (ccc_crossover.py): number of classes, of matchless and of frozen
   states, of matches, of aeon endings, and a SHA-256 based checksum over one line per
   class (signature of the state, its matches, its restart and all its endings).

   Usage:  fingerprint /@ Range[6]     (E = 6 takes about 90 seconds)            *)

(* The rule {(a,a),(b,c)} -> {(a,b),(c,a)}, a, b, c distinct; one result per match. *)
rule[s_] := Join[
   ReplaceList[s, ({p___, {a_, a_}, q___, {b_, c_}, r___} /; a =!= b && a =!= c && b =!= c) :> {p, q, r, {a, b}, {c, a}}],
   ReplaceList[s, ({p___, {b_, c_}, q___, {a_, a_}, r___} /; a =!= b && a =!= c && b =!= c) :> {p, q, r, {a, b}, {c, a}}]];

(* Sink restart: a non-loop edge into a vertex with no outgoing non-loop edge becomes a loop there. *)
restart[s_] := Map[If[#[[1]] =!= #[[2]] && Count[s, {#[[2]], w_} /; w =!= #[[2]]] == 0, {#[[2]], #[[2]]}, #] &, s];

(* A multigraph as a simple digraph: every edge occurrence becomes a path of length two. *)
enc[s_] := Graph[Flatten[MapIndexed[{v[#1[[1]]] -> e[First[#2]], e[First[#2]] -> v[#1[[2]]]} &, s]]];
key[s_] := Sort[EdgeList[CanonicalGraph[enc[s]]]];

(* All multigraphs with n edges up to isomorphism, by adding one edge at a time. *)
extend[s_] := With[{n = Max[s, 0] + 2}, Flatten[Table[Append[s, {u, w}], {u, n}, {w, n}], 1]];
classes[0] = {{}};
classes[n_] := classes[n] = DeleteDuplicatesBy[Flatten[extend /@ classes[n - 1], 1], key];

sigv[s_, x_] := {Count[s, {x, w_} /; w =!= x], Count[s, {w_, x} /; w =!= x], Count[s, {x, x}]};
sig[s_] := Sort[{sigv[s, #[[1]]], sigv[s, #[[2]]]} & /@ s];
fmt[x_] := StringReplace[ToString[x, InputForm], " " -> ""];
mws = ResourceFunction["MultiwaySystem"];

fingerprint[n_] := Module[{cl = classes[n], rep, step, lines},
   rep = AssociationThread[key /@ cl, cl];
   step[s_] := DeleteDuplicates[rep[key[#]] & /@ rule[s]];
   lines = Table[Module[{m = Length[rule[s]], r = restart[s], all, ends},
      all = DeleteDuplicates[Flatten[mws[<|"StateEvolutionFunction" -> step, "StateEquivalenceFunction" -> SameQ,
           "StateEventFunction" -> ({} &), "EventDecompositionFunction" -> ({} &), "EventApplicationFunction" -> ({} &),
           "SystemType" -> "None", "EventSelectionFunction" -> Identity|>, {s}, n + 1, "AllStatesList"], 1]];
      ends = Select[all, rule[#] === {} &];
      {m, m == 0 && r === s, Length[ends],
       fmt[sig[s]] <> "|" <> ToString[m] <> "|" <> If[m == 0 && r === s, "F", "-"] <> "|" <> fmt[sig[r]] <> "|" <>
        StringRiffle[fmt /@ Sort[sig /@ ends], "&"]}], {s, cl}];
   <|"E" -> n, "classes" -> Length[cl], "matchless" -> Count[lines, {0, __}], "frozen" -> Count[lines, {_, True, __}],
    "matches" -> Total[lines[[All, 1]]], "endings" -> Total[lines[[All, 3]]],
    "hash" -> IntegerString[Mod[Total[FromDigits[Hash[StringToByteArray[#[[4]]], "SHA256", "HexString"], 16] & /@ lines], 2^256], 16, 64]|>];
