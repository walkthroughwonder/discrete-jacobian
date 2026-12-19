#!/usr/bin/env python3
"""Re-derives the numbers quoted in DEEPER.md from the files in results/ and
certificates/, and fails if one of them does not match.

Usage:  python3 deeper/check_deeper.py
"""
import hashlib, json, math, os, re, sys
from fractions import Fraction as Fr

D = os.path.dirname(os.path.abspath(__file__))
doc = open(os.path.join(D, "DEEPER.md")).read()
flat = " ".join(doc.split())
ok = bad = 0
def check(label, cond):
    global ok, bad
    if cond: ok += 1
    else: bad += 1; print("MISMATCH:", label)
def has(text):
    return " ".join(text.split()) in flat
def rows(name):
    return [json.loads(l) for l in open(os.path.join(D, "results", name)) if l.strip()]

deep = rows("deep_E2_8.jsonl") + rows("deep_E9_10.jsonl")
cert = {r["E"]: r for r in deep if r.get("analysis") == "certificate"}
und = {r["E"]: r for r in deep if r.get("analysis") == "undecided classes"}
pop = {r["E"]: r for r in deep if r.get("analysis") == "population" and r["start"] == "uniform over classes"}
popl = {r["E"]: r for r in deep if r.get("analysis") == "population" and r["start"] != "uniform over classes"}
lab = {r["E"]: {x["n"]: x for x in r["rows"]} for r in deep if r.get("analysis") == "labelled measure"}
info = {r["E"]: r for r in deep if r.get("analysis") == "mutual information"}

# --- numbers of universes
N = [2, 11, 52, 296, 1724, 11060, 74527, 533046, 3999187, 31412182]
check("universe counts", all(cert[E]["states"] == N[E - 1] for E in range(2, 11)) and has("2, 11, 52, 296, 1724, 11060, 74527, 533046, 3999187, 31412182"))

# --- exact probabilities
exact = {}
for E in (2, 3, 4, 5, 6):
    c = json.load(open(os.path.join(D, "certificates", f"E{E}.json")))["certificate"]
    exact[E] = 1 - sum(Fr(x["f"]) for x in c) / len(c)
    check(f"E={E} certificate has one entry per universe", len(c) == N[E - 1])
check("exact fractions E = 2, 3, 4", exact[2] == Fr(2, 11) and exact[3] == Fr(23, 52) and exact[4] == Fr(7237081, 41718240) and has("2/11, 23/52, 7237081/41718240"))
check("denominator digits E = 5, 6", len(str(exact[5].denominator)) == 41 and len(str(exact[6].denominator)) == 332)
exact[7], exact[8] = Fr(0), Fr(77322349043, 596789889696000)
bounds = {}
for E, r in cert.items():
    n, one = r["states"], 1 << r["scale_log2"]
    bounds[E] = (Fr(n * one - int(r["sum_qf"]), n * one), Fr(int(r["sum_qz"]), n * one))
    check(f"E={E} certificate: no violation", r["violations"] == 0)
for E in exact:
    check(f"E={E} exact value inside the certified interval", bounds[E][0] <= exact[E] <= bounds[E][1])
check("E=8 one in 7,718.2", abs(float(1 / exact[8]) - 7718.2) < 0.05)
check("E=9 interval as printed", Fr("1.204378043745683e-4") <= bounds[9][0] and bounds[9][1] <= Fr("1.204378043746111e-4") and abs(float(1 / bounds[9][1]) - 8303.0) < 0.05)
check("E=10 interval as printed", Fr("3.197460501460207e-5") <= bounds[10][0] and bounds[10][1] <= Fr("3.197460501464923e-5") and abs(float(1 / bounds[10][1]) - 31274.8) < 0.05)
check("relative widths below 2e-12", all((bounds[E][1] - bounds[E][0]) / bounds[E][1] < Fr(2, 10 ** 12) for E in (9, 10)))
check("E=7 largest distance 32, E=10 widest interval 42 units", cert[7]["largest_distance_to_frozen"] == 32 and cert[10]["widest_interval_units"] == 42)

# --- independent checks of the certificates
cpp, py = rows("cert_check_cpp.jsonl"), rows("cert_check_python.jsonl")
tot = {}
for r in cpp:
    t = tot.setdefault(r["E"], [0, 0, 0, 0])
    t[0] += r["universes_checked"]; t[1] += r["matches_recomputed"]; t[2] += r["links_checked"]; t[3] += r["failures"]
check("C++ checker: every universe, E = 2..10, no failure", all(tot[E][0] == N[E - 1] and tot[E][3] == 0 for E in range(2, 11)))
check("C++ checker totals at E = 10", tot[10][1] == 218460407 and tot[10][2] == 161225993 and has("218,460,407 matches and 161,225,993 successor links"))
pt = {}
for r in py:
    t = pt.setdefault(r["E"], [0, 0]); t[0] += r["universes_checked"]; t[1] += r["failures"]
check("Python checker coverage", all(pt[E] == [N[E - 1], 0] for E in range(2, 9)) and pt[9] == [1999594, 0])
bugs = json.load(open(os.path.join(D, "results", "planted_bugs.json")))
check("planted bugs: own check passes, both checkers fail alike", all(max(b["own_check_violations_E2_to_E6"]) == 0 and all(b["python_checker"][E]["failures"] == b["cpp_checker"][E]["failures"] > 0 for E in ("3", "4", "5", "6")) for b in bugs))

# --- Perron roots, quasi-stationary distribution
check("E=4 root is (1 + sqrt 13)/6", und[4]["spectral_radius_lower"] <= (1 + math.sqrt(13)) / 6 <= und[4]["spectral_radius_upper"])
check("E=5 root 0.744668189194847...", und[5]["spectral_radius_lower"] <= 0.744668189194847591 <= und[5]["spectral_radius_upper"])
check("E=10 root 0.72836 and limit 27.164%", round(und[10]["spectral_radius_lower"], 5) == 0.72836 and f"{100 * (1 - und[10]['spectral_radius_lower']):.3f}" == "27.164")
check("classes and leading class at E = 10", und[10]["classes_with_more_than_one_state"] == 12686 and und[10]["classes"][0]["states"] == 2406567 and und[10]["classes"][0]["without_a_match"] == 1035471)
for E in range(4, 11):
    q, ql = pop[E]["quasi_stationary"], popl[E]["quasi_stationary"]
    check(f"E={E} limiting distribution independent of the start", abs(q["entropy_bits"] - ql["entropy_bits"]) < 1e-6 and abs(pop[E]["ratio_after_removal"] - popl[E]["ratio_after_removal"]) < 1e-12)
    check(f"E={E} limit reached", pop[E]["change_in_one_more_step"] < 1e-13 and und[E]["spectral_radius_lower"] - 1e-12 <= pop[E]["ratio_after_removal"] <= und[E]["spectral_radius_upper"] + 1e-12)
check("E=10 effective number about 121,000 and 17% inside", round(pop[10]["quasi_stationary"]["effective_number_of_states"], -3) == 121000 and round(100 * pop[10]["quasi_stationary"]["share_inside_the_leading_class"]) == 17)
f10, u10 = pop[10]["frozen_after_exactly_k_big_bangs"], pop[10]["undecided_after_aeon_k"]
check("published hazards at E = 10: 18% at the first, 26.8% at the 59th", round(100 * f10[1] / u10[0]) == 18 and f"{100 * f10[59] / u10[58]:.1f}" == "26.8")

# --- labelled measure
check("labelled, E = 10, n = 10: 1.7e-5, 1 in 59,753", f"{lab[10][10]['p_never_freezes_upper']:.1e}" == "1.7e-05" and round(1 / lab[10][10]["p_never_freezes_upper"]) == 59753)
check("labelled, E = 8, n = 8: about 230 times smaller", 225 < float(exact[8]) / lab[8][8]["p_never_freezes_upper"] < 240)
nauty9 = {x["n"]: x for x in json.load(open(os.path.join(D, "results", "labelled_nauty_E9.json")))["rows"]}
check("labelled, E = 9: nauty weights agree with the C++ weights", all(abs(nauty9[n]["p_never_freezes_upper"] / lab[9][n]["p_never_freezes_upper"] - 1) < 1e-11 for n in (3, 4, 5, 6, 8, 10, 12, 15, 20)))
check("labelled, E = 9, n = 9 five times smaller", 5 < float(bounds[9][1]) / nauty9[9]["p_never_freezes_upper"] < 5.6)
check("labelled ranges for n = 8..100", all(1.05e-5 < lab[9][n]["p_never_freezes_upper"] < 2.45e-5 and 1.05e-5 < lab[10][n]["p_never_freezes_upper"] < 1.85e-5 for n in (8, 10, 12, 15, 20, 30, 50, 100)))
check("weights identity", all(r["weights_sum_to_n_power_2E_for_n_1_to_20"] for r in deep if r.get("analysis") == "labelled measure"))

# --- information
b = {E: info[E]["bits_after_k_cycles"] for E in info}
check("first cycle keeps about 60%", all(0.58 < b[E][0] / info[E]["bits_at_start"] < 0.64 for E in range(3, 8)))
check("second cycle keeps 71% to 83% (E = 4..7)", all(0.705 < b[E][1] / b[E][0] < 0.835 for E in range(4, 8)))
check("3.2 to 3.6 bits after five cycles (E = 4..7)", all(3.17 < b[E][4] < 3.6 for E in range(4, 8)))
check("2.6 to 2.95 bits after 40 cycles (E = 3..7)", all(2.6 < b[E][39] < 2.95 for E in range(3, 8)))
check("E=7: 9.52 of 16.19 bits, 6.7 gone, about 3 left after ten", f"{b[7][0]:.2f}" == "9.52" and f"{info[7]['bits_at_start']:.2f}" == "16.19" and f"{info[7]['bits_at_start'] - b[7][0]:.1f}" == "6.7" and round(b[7][9]) == 3)

# --- closed classes, prediction, fingerprints
cc = [r for r in rows("closed_classes_E2_10.jsonl") if not r.get("summary")]
check("twelve closed classes, eleven clocks", sum(r["closed_classes_without_a_frozen_state"] for r in cc) == 12 and sum(r["doubling_clocks"] for r in cc) == 11)
check("E=8: 56 immortal universes", [r for r in cc if r["E"] == 8][0]["immortal"] == 56)
v4 = {r["E"]: r for r in rows("small_v4_E2_16.jsonl")}
a050929 = [1, 2, 11, 47, 198, 713, 2423, 7388, 21003, 55433, 137944, 324659, 729022, 1567139, 3242954, 6479759, 12547894]
check("four-vertex counts equal OEIS A050929", all(v4[E]["states"] == a050929[E] for E in range(2, 17)))
check("prediction held, E = 11..16", all(v4[E]["clocks_found"] == v4[E]["clocks_predicted"] and v4[E]["other_closed_classes"] == 0 for E in range(11, 17)) and v4[11]["immortal"] == 0 and v4[13]["immortal"] == 0)
v3 = rows("small_v3_E2_24.jsonl")
check("three vertices, E <= 24: 27 classes, all clocks", sum(len(r["closed_classes"]) for r in v3) == 27 and all(r["other_closed_classes"] == 0 for r in v3))
check("prediction file unchanged", hashlib.sha256(open(os.path.join(D, "PREDICTION.md"), "rb").read()).hexdigest() == "108df6b4322def59ca37c6b68a46b3a40811a4cafc529e69f6875d458ef7a015")
fp, fw = json.load(open(os.path.join(D, "results", "fingerprint_python.json"))), json.load(open(os.path.join(D, "results", "fingerprint_wolfram.json")))
check("Wolfram and Python fingerprints equal, E = 1..6", len(fw) == 6 and all(all(w[k] == p[k] for k in w) for w, p in zip(fw, fp)))
check("fingerprint numbers as printed", [p["matchless"] for p in fp[:6]] == [2, 10, 36, 161, 758, 4363] and [p["frozen"] for p in fp[:6]] == [1, 3, 7, 25, 83, 398] and [p["matches"] for p in fp[:6]] == [0, 1, 24, 296, 3024, 28790] and [p["endings"] for p in fp[:6]] == [2, 11, 54, 400, 3690, 42480])
ew = json.load(open(os.path.join(D, "results", "exact_python_vs_wolfram.json")))
check("exact chain: Python and Wolfram agree, E = 2..5", all(r["equal"] for r in ew if r["E"] <= 5) and [r["python_ccc_exact"]["distinctValues"] for r in ew if r["E"] <= 5] == [2, 2, 38, 459])
wc = json.load(open(os.path.join(D, "results", "wolfram_certificate_check.json")))
check("Wolfram certificate check, E = 2..6: no failure, same means", [r["E"] for r in wc] == [2, 3, 4, 5, 6] and all(r["equal"] and r["wolfram_checkCertificate"]["failures"] == 0 and r["wolfram_checkCertificate"]["states"] == N[r["E"] - 1] for r in wc))
sim = {r["E"]: r for r in json.load(open(os.path.join(D, "results", "sim_compare.json")))}
check("simulation numbers as printed", f"{sim[9]['chi_square']:.1f}" == "39.5" and f"{sim[10]['chi_square']:.1f}" == "60.9" and sim[9]["still_running_after_60_observed"] == 853 and sim[10]["still_running_after_60_observed"] == 627 and max(sim[9]["largest_abs_z"], sim[10]["largest_abs_z"]) < 2.5)

print(f"{ok} checks passed, {bad} failed")
sys.exit(1 if bad else 0)
