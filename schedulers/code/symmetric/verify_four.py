# Rules L -> R with four edges on each side, L connected, R not equal to L: none of them has a reversible scheduler.
# Pure Python, no other files than certificates.txt.  What is used from the paper: Corollary 1 (only rules matter that neither create nor
# forget a vertex and whose sides become isomorphic when the loops are deleted) and Theorem 4 (no exception if L without its loops has no
# symmetry).  For every other rule certificates.txt has a list of graphs that have fewer successors than there are graphs.  The two stars
# with four leaves have no small certificate; for them the program checks the counting argument of open-question-1.md.
import itertools
from collections import Counter
from math import comb
name=lambda E:' '.join(chr(97+a)+chr(97+b) for a,b in E)
parse=lambda s:[tuple(ord(c)-97 for c in w) for w in s.split()]
nl=lambda E:tuple(sorted(e for e in E if e[0]!=e[1]))
def connected(E):
    V={x for e in E for x in e}; seen={next(iter(V))}
    for _ in V:
        for a,b in E:
            if (a in seen)!=(b in seen): seen|={a,b}
    return seen==V
def rules(K):
    """all candidates, each once, with the information whether L without its loops is symmetric"""
    for v in range(1,K+2):
        S=[(a,b) for a in range(v) for b in range(v)]; P=list(itertools.permutations(range(v))); act=lambda p,E:tuple(sorted((p[a],p[b]) for a,b in E))
        G=[E for E in itertools.combinations_with_replacement(S,K) if len({x for e in E for x in e})==v]; key=lambda E:(len(nl(E)),min(act(p,nl(E)) for p in P)); shape={}
        for E in G: shape.setdefault(key(E),[]).append(E)
        for L in {min(act(p,E) for p in P) for E in G if connected(E)}:
            st=[p for p in P if act(p,L)==L]; sym=sum(act(p,nl(L))==nl(L) for p in P)>1
            for R in {min(act(p,R) for p in st) for R in shape[key(L)] if R!=L}: yield L,R,sym
def canon(E):
    """canonical form: all orders of the vertices that respect degrees, multiplicities and loops"""
    m=Counter(E); V=sorted({x for e in E for x in e}); cl={}
    for v in V: cl.setdefault((tuple(sorted(k for (a,b),k in m.items() if a==v!=b)),tuple(sorted(k for (a,b),k in m.items() if b==v!=a)),m.get((v,v),0)),[]).append(v)
    ks=sorted(cl); best=None
    for ps in itertools.product(*[itertools.permutations(cl[k]) for k in ks]):
        pos={v:i for i,v in enumerate(v for p in ps for v in p)}; t=tuple(sorted((pos[a],pos[b],k) for (a,b),k in m.items()))
        if best is None or t<best: best=t
    return tuple(ks),best
def successors(L,R,E):
    m=Counter(E); V=sorted({x for e in E for x in e}); vs=sorted({x for e in L for x in e}); need=Counter(L); out=set()
    for p in itertools.permutations(V,len(vs)):
        s=dict(zip(vs,p))
        if all(m.get((s[a],s[b]),0)>=k for (a,b),k in need.items()):
            n=Counter(m); n.subtract((s[a],s[b]) for a,b in L); n.update((s[a],s[b]) for a,b in R); out.add(canon(list(n.elements())))
    return out
cert={}
for l in open('certificates.txt'):
    k,g=l.split(' | '); cert[k]=[[tuple(map(int,x.split('>'))) for x in h.split()] for h in g.split(' ; ')]
total=rigid=checked=0; left=[]; bad=[]
for L,R,sym in rules(4):
    total+=1
    if not sym: rigid+=1; continue
    # the file may use another choice of letters for the same rule
    P=list(itertools.permutations(range(len({x for e in L for x in e})))); act=lambda p,E:tuple(sorted((p[a],p[b]) for a,b in E))
    k=next((k for k in {name(act(p,L))+' -> '+name(act(p,R)) for p in P} if k in cert),None)
    if k is None: left.append(name(L)+' -> '+name(R)); continue
    l,r=map(parse,k.split(' -> ')); A=cert[k]; S=[successors(l,r,g) for g in A]
    if len({canon(g) for g in A})==len(A) and len({len(g) for g in A})==1 and all(S) and len(set().union(*S))<len(A): checked+=1
    else: bad.append(k)
print('rules',total,'| Theorem 4 applies to',rigid,'| certificates checked',checked,'| wrong',bad,'| left',left)
# the stars with q leaves: n0 clean vertices, y busy ones; before > after shows that no scheduler is reversible
M=lambda N,k:comb(N+k-2,k); q,n0,y=4,3,14; N=n0+y; before=n0*comb(y,q)*M(N,q-1); after=y*M(N,2*q-1)
print('star with four leaves:',before,'>',after,before>after,'(common factor left out)')
