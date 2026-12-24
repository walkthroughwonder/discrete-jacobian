# Writes ../lean/Sched/Table.lean, TableCheck.lean and Lists.lean: the list of the 1501 rules and, for every rule in normal form
# (variables numbered by first occurrence), the number of the equivalent rule in the list and the renaming.  Data only; the
# kernel of Lean checks every entry.
import json
from itertools import permutations
d=json.load(open('certs.json'))
fails=[(tuple(map(tuple,r[0])),tuple(map(tuple,r[1]))) for k,r,e,A,N in d['certs']]
def R(k):
    l,r=k.split(' -> '); f=lambda t:tuple((ord(x[0])-97,ord(x[1])-97) for x in t.split())
    return f(l),f(r)
always=['aa -> aa','aa -> aa bb','aa -> aa bc','ab -> ab','ab -> ab cc','ab -> ab cd','aa aa -> aa aa','aa ab -> aa ab','aa ba -> aa ba','aa bb -> aa bb','aa bc -> aa bc','ab ab -> ab ab','ab ac -> ab ac','ab ba -> ab ba','ab bc -> ab bc','ab cb -> ab cb','ab cd -> ab cd']
some=['aa -> aa aa','aa -> aa ab','aa -> aa ba','aa -> ab bb','aa -> ba bb','ab -> aa ab','ab -> ab ab','ab -> ab ac','ab -> ab bb','ab -> ab bc','ab -> ab ca','ab -> ab cb','ab -> ac ba','ab -> ac cb','ab -> ac db','ab -> ba bc','ab -> ba ca','ab -> ba cb']
assert sorted(always+some)==sorted(d['ok']) and len(always)==17 and len(some)==18
rl=fails+[R(k) for k in some]+[R(k) for k in always]; print("rules in the list",len(rl))
def key(L,Rr):
    vs=sorted({v for e in L+Rr for v in e}); best=None
    for p in permutations(range(len(vs))):
        m=dict(zip(vs,p)); c=(tuple(sorted((m[a],m[b]) for a,b in L)),tuple(sorted((m[a],m[b]) for a,b in Rr)))
        if best is None or c<best: best=c; bm=m
    return best,bm
idx={}
for j,(L,Rr) in enumerate(rl):
    k,m=key(L,Rr); assert k not in idx; idx[k]=(j,{b:a for a,b in m.items()})   # canonical name -> name in the list
print("pairwise inequivalent: yes")
def rgs(m,n):
    if n==0: yield (); return
    for a in range(m+1):
        for w in rgs(max(m,a+1),n-1): yield (a,)+w
g=lambda G:'['+', '.join(f'({a},{b})' for a,b in G)+']'
out=open('../lean/Sched/Table.lean','w')
out.write("""/-
  Sched/Table.lean -- data: the 1501 rules in blocks of 39, and for every rule in normal form the number of an
  equivalent rule together with the renaming.  Every entry is checked in Sched/Classification.lean.
-/
import Sched.Basic
namespace Sched

""")
B=39; blocks=[rl[i:i+B] for i in range(0,len(rl),B)]
for n,q in enumerate(blocks):
    out.write(f'def block{n} : List Rule := [\n'+',\n'.join('  '+', '.join(f'⟨{g(a)}, {g(b)}⟩' for a,b in q[i:i+3]) for i in range(0,len(q),3))+']\n')
out.write('\ndef blocks : List (List Rule) := ['+', '.join(f'block{n}' for n in range(len(blocks)))+']\n')
hit=set(); names={}
for l,r in ((1,1),(1,2),(2,1),(2,2)):
    ent=[]
    for w in rgs(0,2*(l+r)):
        E=[(w[2*i],w[2*i+1]) for i in range(l+r)]; k,m=key(tuple(E[:l]),tuple(E[l:])); j,inv=idx[k]; hit.add(j)
        pi=[inv[m[x]] for x in range(max(w)+1)]; ent.append((j,pi))
    parts=[ent[i:i+230] for i in range(0,len(ent),230)]; names[(l,r)]=len(parts)
    for n,q in enumerate(parts):
        out.write(f'\ndef table{l}{r}_{n} : List (Nat × List Nat) := [\n')
        out.write(',\n'.join('  '+', '.join(f'({j},[{",".join(map(str,p))}])' for j,p in q[i:i+8]) for i in range(0,len(q),8)))
        out.write(']\n')
    print((l,r),len(ent),"parts",len(parts))
out.write('\nend Sched\n'); out.close()
print("list rules hit:",len(hit),"blocks",len(blocks))
# the slice theorems
c=open('../lean/Sched/TableCheck.lean','w')
c.write("""/-
  Sched/TableCheck.lean -- the kernel checks the table slice by slice.
-/
import Sched.Entry
namespace Sched

""")
for (l,r),n in names.items():
    for k in range(n):
        c.write(f'set_option maxRecDepth 1000000 in\ntheorem slice{l}{r}_{k} : tableOk {l} (((rgs 0 {2*(l+r)}).drop {230*k}).take 230) table{l}{r}_{k} = true := by decide +kernel\n')
c.write('\nend Sched\n'); c.close()
f=open('../lean/Sched/Lists.lean','w')
f.write('''/-
  Sched/Lists.lean -- the rules with one or two edges on each side that have a reversible scheduler.
-/
import Sched.Failures
import Sched.Subdivide
namespace Sched

/-- every scheduler is reversible -/
def always : List Rule := [
'''+',\n'.join(f'  ⟨{g(R(k)[0])}, {g(R(k)[1])}⟩' for k in always)+''']

/-- some schedulers are reversible and some are not -/
def sometimes : List Rule := [
'''+',\n'.join(f'  ⟨{g(R(k)[0])}, {g(R(k)[1])}⟩' for k in some)+''']

end Sched
'''); f.close()
