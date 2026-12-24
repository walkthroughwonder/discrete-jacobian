# Writes ../lean/Sched/Failures.lean and ../lean/Sched/Failures/: all 1466 certificates from certs.json.  Data only; the kernel of Lean checks them.
import json,os
d=json.load(open('certs.json')); certs=d['certs']
g=lambda G:'['+', '.join(f'({a},{b})' for a,b in G)+']'
gs=lambda L:'['+', '.join(g(x) for x in L)+']'
out='../lean/Sched/Failures'; os.makedirs(out,exist_ok=True)
CH=123; n=0
for i in range(0,len(certs),CH):
    n+=1; part=certs[i:i+CH]
    with open(f'{out}/Part{n:02d}.lean','w') as f:
        f.write('import Sched.Search\nnamespace Sched\n\n')
        f.write(f'def failures{n:02d} : List (Rule × List Graph × List Graph) := [\n')
        f.write(',\n'.join(f'  (⟨{g(r[0])}, {g(r[1])}⟩, {gs(A)}, {gs(N)})' for k,r,e,A,N in part))
        f.write(f']\n\nset_option maxRecDepth 100000 in\ntheorem failures{n:02d}_ok : ∀ p ∈ failures{n:02d}, failCert p.1 p.2.1 p.2.2 = true := by decide +kernel\n\nend Sched\n')
with open('../lean/Sched/Failures.lean','w') as f:
    for k in range(1,n+1): f.write(f'import Sched.Failures.Part{k:02d}\n')
    f.write('''/-
  Sched/Failures.lean -- 1466 rules for which no scheduler is reversible, each with a certificate:
  a list A of pairwise non-isomorphic graphs whose successors all lie in a shorter list N.
-/
namespace Sched

def failures : List (Rule × List Graph × List Graph) :=
'''+'  '+' ++ '.join(f'failures{k:02d}' for k in range(1,n+1))+'''

theorem failures_ok : ∀ p ∈ failures, failCert p.1 p.2.1 p.2.2 = true := by
  intro p hp
  simp only [failures, List.mem_append] at hp
  rcases hp with '''+'('*(n-2)+'hp | hp'+''.join(') | hp' for _ in range(n-2))+'''
'''+''.join(f'  · exact failures{k:02d}_ok p hp\n' for k in range(1,n+1))+'''
/-- No rule in the list has a reversible scheduler. -/
theorem failures_not_reversible : ∀ p ∈ failures, ¬ ∃ s : Scheduler p.1, s.Reversible :=
  fun p hp => no_reversible_scheduler (failures_ok p hp)

theorem failures_length : failures.length = '''+str(len(certs))+''' := by decide +kernel

end Sched
''')
print(n,"parts",len(certs))
