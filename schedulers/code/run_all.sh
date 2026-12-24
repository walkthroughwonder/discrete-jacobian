#!/bin/sh
# Recomputes everything that the paper takes from a program.  Compile first: make NAUTY=/path/to/nauty
# About half an hour.  The Lean data files in ../lean/Sched are written anew (they do not change).
set -e
python3 gen_rules.py                                             # rules_python.json, rules.txt: the 1501 rules
./classify 5 > full5.jsonl                                       # all rules, up to five edges
: > extra6.jsonl; : > extra8.jsonl                               # the four rules that are left
for r in "ab ac -> ba bc " "ab cb -> ac bc "; do ./classify 6 "$r" 6 >> extra6.jsonl; done
for r in "aa bb -> aa ab " "aa bb -> aa ba "; do ./classify 8 "$r" 6 >> extra8.jsonl; done
python3 certs.py                                                 # certs.json: the 1466 certificates
python3 gen_failures.py; python3 gen_table.py; python3 gen_tree.py        # the data files of the Lean project
python3 local_inverse.py                                         # local_inverse.json: local invertibility from the definition
python3 first_failure.py | tee first_failure.log                 # first failing sizes, second program (no nauty)
python3 first_failure8.py | tee first_failure8.log               # the same for the two rules that fail first at e = 8
./halting 4 > halting.jsonl                                      # hypotheses of Theorem 3
python3 check_schedulers.py 7 | tee check_schedulers.log         # Theorem 6 and Table 1 on all graphs with at most 7 edges
python3 numbers.py | tee numbers.log                             # the numbers quoted in the paper
cd three                                                         # rules with three edges on each side (Sect. 9)
(python3 gen3.py 1; python3 gen3.py 2; python3 gen3.py 3) > rules.txt
./three 6 0 1 > upto6.txt
cp rules.txt all.txt; python3 - <<'PY'
# the rules without a certificate so far go to seven edges
def name(l):
    f = list(map(int, l.split())); e = [chr(97 + x) for x in f[4:]]; p = [e[i] + e[i+1] for i in range(0, len(e), 2)]
    return ' '.join(p[:f[2]]) + ' -> ' + ' '.join(p[f[2]:]) + ' '
ok = {l.split('|')[0] for l in open('upto6.txt') if 'OK' in l}
rest = [l for l in open('all.txt') if name(l) in ok]; open('rules.txt', 'w').writelines(rest); print("left after six edges:", len(rest))
PY
./three 7 0 1 7 > upto7.txt; mv all.txt rules.txt
python3 star.py | tee star.log
python3 verify_three.py | tee verify_three.log
cd ../right3                                                     # rules with three edges on the right (Sect. 6)
python3 gen_right3.py > rules.txt
./first_size 6 > size6.txt                                       # one and a half minutes
mkdir -p rest; python3 - <<'PY'
# the rules without a certificate so far go to seven edges
def name(l):
    f = list(map(int, l.split())); e = [chr(97 + x) for x in f[4:]]; p = [e[i] + e[i+1] for i in range(0, len(e), 2)]
    return ' '.join(p[:f[2]]) + ' -> ' + ' '.join(p[f[2]:]) + ' '
left = {l.split('|')[0] for l in open('size6.txt') if l.rstrip().endswith('first 0')}
open('rest/rules.txt', 'w').writelines(l for l in open('rules.txt') if name(l) in left); print("left after six edges:", len(left))
PY
(cd rest; ../first_size 7 0 1 7 > ../size7.txt)                  # ten minutes
python3 summary.py | tee summary.log
awk '$3 == 2 && $4 == 3' rules.txt | ./interfere > interfere.log # which rules that add one edge are non-interfering
rm -r rest rules.txt
cd ../fair; ./fair_test 6 | tee fair_test.log                    # which edges can be used in the first or second step (end of Sect. 5)
