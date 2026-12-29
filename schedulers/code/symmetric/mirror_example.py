#!/usr/bin/env python3
"""Builds the two graphs x+ and x- of Theorem 3 for one rule in full, with X = L, and checks with nauty:
   (1) L occurs only in the cells, (2) all successors of x+ and of x- are isomorphic to one graph, (3) x+ and x- are not isomorphic.

       python3 mirror_example.py "cd da db -> bd da dc" "<<<."                    (rule; kinds of the tails at the vertices a, b, c, ...)
       python3 mirror_example.py "ab ac da dd dd dd -> ab ad ca cc dd dd" "...<"  (loops; here R is no copy of L: the second form of the theorem)

   If the rule has no loops, the points are marked by their orbits; with loops they are not marked.  Kinds: . none, < in, > out, z Z alternating."""
import sys, os, itertools, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from check_lists import parse, orbits, canon
from check_loops import copies, isos, flat, loops, size

def sign(p):
    p=list(p); s=1
    for i in range(len(p)):
        while p[i]!=i: j=p[i]; p[i],p[j]=p[j],p[i]; s=-s
    return s

def main(rule,kinds):
    L,R=[parse(z) for z in rule.split(' -> ')]; n=size(L,R); e=tuple(range(n)); act=lambda g,E:tuple(sorted((g[a],g[b]) for a,b in E)); mul=lambda g,h:tuple(g[h[i]] for i in range(n))
    A=isos(L,L,n); S=isos(L,R,n); gens=A+S[:1]; G={e}; q=[e]
    for g in q:
        for h in gens:
            x=mul(h,g)
            if x not in G: G.add(x); q.append(x)
    G=sorted(G); orb=orbits(n,gens); T=[v for v in range(n) if kinds[v]!='.']; free=bool(loops(L)); m0=len(L)+n+2; ro=sorted(set(orb))
    P=sorted({act(g,L) for g in G}|{act(g,R) for g in G}); G0=[g for g in itertools.permutations(range(n)) if all(g[t]==t for t in T) and (free or all(orb[g[v]]==orb[v] for v in range(n)))]
    cls={p:min(act(g,p) for g in G0) for p in P}; names=sorted(set(cls.values())); l0,r0=act(e,L),act(e,R); assert cls[l0]!=cls[r0],'condition (d) fails'
    f=[l0 if cls[l0]==c else r0 if cls[r0]==c else c for c in names]; a,b=names.index(cls[l0]),names.index(cls[r0]); C=range(len(names)); onC=lambda g:tuple(names.index(cls[act(g,f[c])]) if act(g,f[c]) in cls else names.index(min(act(h,act(g,f[c])) for h in G0)) for c in C)
    pts=[(c,t) for c in C for t in T]; K={tuple((p[c],g[t]) for c,t in pts) for g in G for p in itertools.permutations(C) if sign(p)==sign(onC(g))}
    print(f'{rule}   tails {kinds}: {len(A)} symmetries of L, G of order {len(G)}, {"R is a copy of L" if S else "R is no copy of L"}, {len(names)} cells, frame group of order {len(K)} on {len(pts)} points')
    leg=n
    def build(content):
        E=[]; mark=[]
        def new(k=0): mark.append(k); return len(mark)-1
        P0={(c,v):new(0 if free else 1+ro.index(orb[v])) for c in C for v in range(n)}
        for c in C: E.extend((P0[c,x],P0[c,y]) for x,y in content[c])
        def path(s,t):                            # directed path of length leg from s to t
            cur=s
            for _ in range(leg-1): x=new(); E.append((cur,x)); cur=x
            E.append((cur,t))
        end={}
        for c,t in pts:
            z=end[c,t]=new(m0); p=P0[c,t]; k=kinds[t]
            if k=='<': x=new(); path(x,p); path(x,z)
            elif k=='>': x=new(); path(p,x); path(x,z)
            else:
                cur=p
                for i in range(leg): x=new(); E.append((x,cur) if (i%2==0)==(k=='z') else (cur,x)); cur=x
                path(cur,z)
        for k in sorted(K):
            t=new(m0+1)
            for i,w in enumerate(k): x=new(m0+2+i); path(x,t); path(x,end[w])
        return E+[(v,v) for v,k in enumerate(mark) for _ in range(k)],len(mark)
    key=lambda E,N:canon([flat(E),loops(E)],N); minus=list(f); minus[a],minus[b]=f[b],f[a]; out=[]
    for name,content in (('x+',f),('x-',minus)):
        t0=time.time(); E,N=build(content); emb=copies(L,E); ok=all(max(p.values())<n*len(names) for p in emb); succ=set()
        for p in emb:
            c=Counter(E); c.subtract((p[x],p[y]) for x,y in L); c.update((p[x],p[y]) for x,y in R); succ.add(key(sorted(c.elements()),N))
        out.append((key(E,N),succ)); print(f'  {name}: {N} vertices; {len(emb)} embeddings of L, all in the cells: {ok}; different successors: {len(succ)}   ({time.time()-t0:.0f} s)',flush=True)
    print('  x+ and x- are isomorphic:',out[0][0]==out[1][0],'| different successors of both together:',len(out[0][1]|out[1][1]))
if __name__=='__main__': main(sys.argv[1],sys.argv[2])
