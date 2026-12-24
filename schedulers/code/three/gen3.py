# Lists the rules L -> R != L with K edges on each side that may have a reversible scheduler by Corollary 1: L is connected, no
# vertex is created or forgotten, and L and R have the same number of loops and become isomorphic if the loops are deleted.
# Usage: python3 gen3.py K   (prints them in the format of rules.txt; the number of rules goes to stderr)
from itertools import permutations, combinations_with_replacement as cwr
import sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 3
def conn(L):
    V={x for e in L for x in e}; seen={next(iter(V))}; ch=True
    while ch:
        ch=False
        for a,b in L:
            if (a in seen)!=(b in seen): seen|={a,b}; ch=True
    return seen==V
def nl(L): return tuple(sorted(e for e in L if e[0]!=e[1]))
def ren(L,p): return tuple(sorted((p[a],p[b]) for a,b in L))
rules={}
for v in range(1,K+2):
    E=[(a,b) for a in range(v) for b in range(v)]
    G=[L for L in cwr(E,K) if len({x for e in L for x in e})==v]
    Gc=[L for L in G if conn(L)]
    P=list(permutations(range(v)))
    # canonical left-hand sides
    canonL={}
    for L in Gc:
        c=min(ren(L,p) for p in P); canonL.setdefault(c,None)
    shapes={}
    for R in G: shapes.setdefault((K-len(nl(R)), min(ren(nl(R),p) for p in P) if nl(R) else ()),[]).append(R)
    for L in canonL:
        key=(K-len(nl(L)), min(ren(nl(L),p) for p in P) if nl(L) else ())
        aut=[p for p in P if ren(L,p)==L]
        for R in shapes[key]:
            if R==L: continue
            c=min(ren(R,p) for p in aut)
            rules[(v,L,c)]=1
print(len(rules),file=sys.stderr)
for v,L,R in sorted(rules):
    print(v,v,len(L),len(R),*[x for e in L+R for x in e])
