#!/usr/bin/env python3
"""How many of the hard rules are settled by the arguments that are proved by hand for every size?

    python3 general_arguments.py rules-3.txt [rules-4.txt ...]        (the lists of two.cpp: L symmetric, a source leaf and a sink leaf, R another copy of L)

more leaves     Theorem 2, for L -> R or for R -> L
longest legs    the corollary of Theorem 3, for L itself or for L without one kind of leaves; the number of copies of L in L with tails is also checked
common leaves   Lemma B: L and R have the same edges at their leaves of one kind; these are deleted until one of the other arguments applies"""
import sys, os, itertools
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from collections import Counter, defaultdict
from check_lists import parse, embeddings, orbits

def leaves(E,n):
    """leaf -> (its neighbour, kind); kind '<' for a source leaf, '>' for a sink leaf"""
    d=Counter(v for e in E for v in e); r={}
    for a,b in E:
        if d[a]==1: r[a]=(b,'<')
        if d[b]==1: r[b]=(a,'>')
    return r

def without(E,A): return [e for e in E if e[0] not in A and e[1] not in A]
def kind(E,n,k): return {x for x,(w,kk) in leaves(E,n).items() if kk==k}

def symmetries(E,pts):
    """symmetries of the graph E on the vertices pts, as dictionaries; without edges there is only one vertex"""
    if not E: return [{v:v for v in pts}]
    vs=sorted(pts); ix={v:i for i,v in enumerate(vs)}; F=[(ix[a],ix[b]) for a,b in E]; return [{vs[i]:vs[g[i]] for i in range(len(vs))} for g in embeddings(F,F,len(vs),len(vs))]

def more_leaves(L,R,n):
    lam,lamR=leaves(L,n),leaves(R,n)
    for k in '<>':
        pts=[v for v in range(n) if not (v in lam and lam[v][1]==k)]; G=symmetries(without(L,kind(L,n,k)),pts); cl={v:frozenset(g[v] for g in G) for v in pts}; orb=sorted(set(cl.values()),key=sorted)
        for r in range(1,len(orb)+1):
            for ch in itertools.combinations(orb,r):
                W=frozenset().union(*ch)
                if sum(kk==k and w in W and x not in W for x,(w,kk) in lamR.items())>sum(kk==k and w in W for x,(w,kk) in lam.items()): return True
    return False

def leg_ends(E):
    """the leaves at the ends of the longest legs; None if no vertex lies on three edges or there is no leaf"""
    d=Counter(v for e in E for v in e); adj=defaultdict(list); ln={}
    for a,b in E: adj[a].append(b); adj[b].append(a)
    if not d or max(d.values())<3: return None
    for x in d:
        if d[x]!=1: continue
        p,c,k=None,x,0
        while d[c]<3: q=[u for u in adj[c] if u!=p]; p,c,k=c,q[0],k+1
        ln[x]=k
    return frozenset(x for x in ln if ln[x]==max(ln.values())) if ln else None

def longest_legs(L,R,n):
    A=embeddings(L,L,n,n); S=embeddings(L,R,n,n); o=orbits(n,A+S[:1])
    for k in (None,'<','>'):
        T,TR=[leg_ends(without(E,kind(E,n,k)) if k else E) for E in (L,R)]
        if not T or T!=TR or any(all(g[t]==t for t in T) and all(o[g[v]]==o[v] for v in range(n)) for g in S): continue
        X,N=list(L),n                             # check: with tails L occurs only as L (first edge out of T if the source leaves are deleted, into T otherwise)
        for t in T:
            c=t
            for i in range(len(L)+1): X.append((c,N) if k=='<' else (N,c)); c=N; N+=1
        assert len(embeddings(L,X,n,N))==len(A); return True
    return False

def common_leaves(L,R,n):
    lam,lamR=leaves(L,n),leaves(R,n)
    for k in '<>':
        A=kind(L,n,k)
        if A and A==kind(R,n,k) and all(lam[x]==lamR[x] for x in A):
            E,F=without(L,A),without(R,A)
            if E and sorted(E)!=sorted(F): vs=sorted({v for e in E for v in e}); ix={v:i for i,v in enumerate(vs)}; yield [(ix[a],ix[b]) for a,b in E],[(ix[a],ix[b]) for a,b in F],len(vs)

def argument(L,R,n):
    if len(embeddings(L,L,n,n))==1: return 'Theorem 4 of the paper'
    if len({k for w,k in leaves(L,n).values()})<2: return 'Theorem 1'
    if more_leaves(L,R,n) or more_leaves(R,L,n): return 'more leaves'
    if longest_legs(L,R,n): return 'longest legs'
    return 'common leaves' if any(argument(*r) for r in common_leaves(L,R,n)) else None

if __name__=='__main__':
    for fn in sys.argv[1:]:
        c=Counter()
        for l in open(fn):
            L,R=[parse(z) for z in l.split('|')[0].strip().split(' -> ')]; c[argument(L,R,max(max(e) for e in L)+1)]+=1
        s=sum(c.values()); print(f'{fn}: {s} rules; '+', '.join(f'{k} {v}' for k,v in c.most_common() if k)+f'; settled {s-c[None]} ({100*(s-c[None])/s:.1f} %), not settled {c[None]}',flush=True)
