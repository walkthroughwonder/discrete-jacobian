(* ccc_exact_check.wl : verify a certificate of ccc_exact.py by substitution alone.
   No equation is solved. The rule and the restart are restated here in Wolfram Language,
   isomorphic states are identified by CanonicalGraph, and every state is checked locally:
     F  no match, the restart changes nothing, f = 1, d = 0
     I  f = 0 and every move leads to an I state
     T  some move leads to a state with smaller d, and
        f = the mean of f over the matches (or f of the restarted state if there is no match)
   Usage:  checkCertificate[Import["certificates/E4.json", "RawJSON"]]
   Returns {number of states, number of failures, mean probability of freezing}.            *)

rule[s_] := Join[
   ReplaceList[s, ({p___, {a_, a_}, q___, {b_, c_}, r___} /; a =!= b && a =!= c && b =!= c) :> {p, q, r, {a, b}, {c, a}}],
   ReplaceList[s, ({p___, {b_, c_}, q___, {a_, a_}, r___} /; a =!= b && a =!= c && b =!= c) :> {p, q, r, {a, b}, {c, a}}]];
restart[s_] := Map[If[#[[1]] =!= #[[2]] && Count[s, {#[[2]], w_} /; w =!= #[[2]]] == 0, {#[[2]], #[[2]]}, #] &, s];
enc[s_] := Graph[Flatten[MapIndexed[{v[#1[[1]]] -> e[First[#2]], e[First[#2]] -> v[#1[[2]]]} &, s]]];
key[s_] := Sort[EdgeList[CanonicalGraph[enc[s]]]];

checkEntries[entries_] := Module[{tab, bad = 0},
   tab = Association[(key[#[[1]]] -> #) & /@ entries];          (* entry = {state, f, kind, d} *)
   Do[Module[{s = c[[1]], succ, r, cs, ok},
      succ = rule[s]; r = restart[s];
      cs = Lookup[tab, key /@ If[succ === {}, {r}, succ], {{}, -1, "?", -1}];
      ok = Switch[c[[3]],
         "F", succ === {} && r === s && c[[2]] == 1 && c[[4]] == 0,
         "I", c[[2]] == 0 && AllTrue[cs, #[[3]] === "I" &],
         "T", AnyTrue[cs, #[[3]] =!= "I" && #[[3]] =!= "?" && #[[4]] < c[[4]] &] && c[[2]] == Mean[cs[[All, 2]]],
         _, False];
      If[! TrueQ[ok], bad++]], {c, entries}];
   {Length[tab], bad, Mean[entries[[All, 2]]]}];

checkCertificate[json_] := checkEntries[
   {#["state"], ToExpression[#["f"]], #["kind"], Lookup[#, "d", -1]} & /@ json["certificate"]];
