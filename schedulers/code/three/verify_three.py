# Checks the claim of the conclusion: a rule L -> R with connected L, |R| = |L| <= 3 and R != L has no reversible scheduler.
# By Corollary 1 only rules without created or forgotten vertices matter whose two sides become isomorphic when the loops are deleted;
# gen3.py lists them (1 + 14 + 241).  For each of them this program checks a certificate: graphs that are pairwise non-isomorphic and
# have fewer successors than there are graphs.  The certificates were found by three.cpp (upto6.txt, upto7.txt) and, for the star with
# three leaves, by star.py.  Isomorphism test and successors are those of ../first_failure.py (pure Python, no nauty).
import sys, json, re; sys.path.insert(0,'..'); import first_failure as F
nm=lambda E:' '.join(chr(97+a)+chr(97+b) for a,b in E)
rules={}
for l in open('rules.txt'):
    f=list(map(int,l.split())); a,b=f[2],f[3]; e=f[4:]; p=[(e[2*i],e[2*i+1]) for i in range(a+b)]; rules[nm(p[:a])+' -> '+nm(p[a:])]=(p[:a],p[a:])
print("rules by number of edges:",[sum(len(L)==k for L,R in rules.values()) for k in (1,2,3)])
# the 1 + 14 rules with at most two edges must agree with the list of the 1501 rules
def conn(L):
    V={x for e in L for x in e}; seen={next(iter(V))}
    for _ in L:
        for a,b in L:
            if (a in seen)!=(b in seen): seen|={a,b}
    return seen==V
small=0
for L,R in json.load(open('../rules_python.json')):
    L=[tuple(e) for e in L]; R=[tuple(e) for e in R]; vl={x for e in L for x in e}; vr={x for e in R for x in e}; nl=lambda X:[e for e in X if e[0]!=e[1]]
    small+= conn(L) and len(L)==len(R) and vl==vr and len(nl(L))==len(nl(R)) and F.canon(nl(L))==F.canon(nl(R)) and sorted(L)!=sorted(R)
print("rules of this kind among the 1501:",small)
cert={}
for fn in ('upto6.txt','upto7.txt'):
    for l in open(fn):
        k=l.split('|')[0].strip()
        if 'fails' in l: cert[k]=[[tuple(map(int,x.split('>'))) for x in g.split()] for g in re.findall(r'\[([^\]]*)\]',l)]
star=lambda i,n=4:[(i,j) for j in range(n) if j!=i]
A=[star(0)*4, star(0)*2+star(1)*2, star(0)+star(1)+star(2)+star(3)]; rev=lambda G:[(b,a) for a,b in G]
cert['ab ac ad -> ba bc bd']=A; cert['ab cb db -> ac bc dc']=[rev(G) for G in A]
bad=[]; sizes={}
for k,(L,R) in rules.items():
    if k not in cert: bad.append(k); continue
    A=cert[k]; n={len(G) for G in A}; canon={F.canon(G) for G in A}; succ=set()
    for G in A:
        s=F.successors(L,R,F.canon(G)); assert s,k; succ|=s
    if len(n)!=1 or len(canon)!=len(A) or not len(succ)<len(A): bad.append(k)
    sizes[n.pop()]=sizes.get(max(map(len,A)),0)+1
print("rules without a valid certificate:",bad); print("edges of the certificates:",dict(sorted(sizes.items())))
