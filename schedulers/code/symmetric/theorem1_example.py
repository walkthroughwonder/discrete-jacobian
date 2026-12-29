#!/usr/bin/env python3
"""Builds the two graphs x(f) and x(f') of the proof of Theorem 1 for one rule, exactly as described there (cells, frame of links, marks), and checks
   (1) L occurs only in the cells, (2) all successors of both graphs are isomorphic to one graph, (3) the two graphs are not isomorphic (nauty).
       python3 theorem1_example.py "ab ba ac bc -> ac ca ab cb" [alternating] [count] [star]
   For L (without loops) = two directed paths from one vertex, Step 7: alternating legs if the paths have length 2 or more; star: length 1, with loops,
   marks moved away from the middle vertices.   count: only (1), for large graphs"""
import sys, os, itertools, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from check_lists import parse, embeddings, canon
flat=lambda E:[e for e in E if e[0]!=e[1]]; lp=lambda E:Counter(a for a,b in E if a==b)
def sign(p):
    p=list(p); s=1
    for i in range(len(p)):
        while p[i]!=i: j=p[i]; p[i],p[j]=p[j],p[i]; s=-s
    return s
def main(rule,alternating=False,only=False,star=False):
    L,R=[parse(z) for z in rule.split(' -> ')]; n=max(max(e) for e in L)+1; e=tuple(range(n)); act=lambda g,E:tuple(sorted((g[a],g[b]) for a,b in E)); mul=lambda g,h:tuple(g[h[i]] for i in range(n))
    A=[g for g in itertools.permutations(range(n)) if act(g,L)==act(e,L)]; S=[g for g in itertools.permutations(range(n)) if act(g,L)==act(e,R)]; gens=A+S[:1]; G={e}; q=[e]
    for g in q:
        for h in gens:
            x=mul(h,g)
            if x not in G: G.add(x); q.append(x)
    P=sorted({act(g,L) for g in G}|{act(g,R) for g in G}); C=range(len(P)); a,b=P.index(act(e,L)),P.index(act(e,R)); onP=lambda g:tuple(P.index(act(g,p)) for p in P)
    pts=[(c,x) for c in C for x in range(n)]; ix={p:i for i,p in enumerate(pts)}; K=sorted({tuple(ix[p[c],g[x]] for c,x in pts) for g in G for p in itertools.permutations(C) if sign(p)==sign(onP(g))})
    leg=max(n,4) if star else n if not alternating else n+1-n%2; m0=len(L)+1
    print(f'{rule}: {len(A)} symmetries of L, G of order {len(G)}, {len(P)} cells, frame group of order {len(K)}, legs of length {leg}{" (alternating)" if alternating else ""}{", marks on the third inner vertices" if star else ""}')
    def build(f):
        E=[]; mark=[0]*len(pts)
        def new(k=0): mark.append(k); return len(mark)-1
        for c in C:
            for u,v in P[f[c]]: E.append((ix[c,u],ix[c,v]))
        def path(s,t,mk=0):                       # mk: mark for the third inner vertex
            cur=s
            for i in range(leg):
                x=t if i==leg-1 else new(mk if i==2 else 0); E.append((cur,x) if not alternating or i%2==0 else (x,cur)); cur=x
        for k in K:
            t=new(m0)
            for w,im in enumerate(k): m=new(0 if star else m0+1+w); path(m,t,m0+1+w if star else 0); path(m,im)
        return E+[(v,v) for v,k in enumerate(mark) for _ in range(k)],len(mark)
    key=lambda E,N:canon([flat(E),[z for z in E if z[0]==z[1]]],N); f=list(C); g=list(C); g[a],g[b]=g[b],g[a]; need=lp(L); out=[]
    for name,h in (("x(f) ",f),("x(f')",g)):
        E,N=build(h); have=lp(E); emb=[p for p in embeddings(flat(L),flat(E),n,N) if all(have[p[v]]>=k for v,k in need.items())]; ok=all(max(p)<len(pts) for p in emb); succ=set()
        if not only:
            for p in emb: c=Counter(E); c.subtract((p[u],p[v]) for u,v in L); c.update((p[u],p[v]) for u,v in R); succ.add(key(sorted(c.elements()),N))
            out.append((key(E,N),succ))
        print(f'  {name}: {N} vertices; {len(emb)} embeddings of L, all in the cells: {ok}'+('' if only else f'; different successors: {len(succ)}'),flush=True)
    if not only: print('  the two graphs are isomorphic:',out[0][0]==out[1][0],'| different successors of both together:',len(out[0][1]|out[1][1]))
if __name__=='__main__': main(sys.argv[1],'alternating' in sys.argv[2:],'count' in sys.argv[2:],'star' in sys.argv[2:])
