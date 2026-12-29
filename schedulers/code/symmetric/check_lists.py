#!/usr/bin/env python3
"""Second, independent check of the lists for rules L -> R without loops (|L| = |R| = K, the same vertices, L connected and symmetric,
with a source leaf and a sink leaf, R another copy of L).  Uses nauty (pynauty) for all symmetry groups and shares no code with two.cpp.

    python3 check_lists.py K file [sample]

(1) Completeness: all connected loopless directed multigraphs with K edges are generated anew; the number of rules is computed by counting
    double cosets A \\ S_n / A; the lines of the file must be pairwise inequivalent rules, as many as this number.
(2) Each line is checked:
    C leaves how   counting lemma: X = L + leaves, Y = R + leaves.  All embeddings of L in X equivalent under Aut(X); then |Aut Y| > |Aut X| ("count"),
                   or the orbits of Aut X on the vertices cannot be matched into the orbits of Aut Y ("one mark").
    M kinds        mirror theorem with X = L and tails at the vertices (. none, < in, > out, z Z alternating).
    G period p     grading lemma: the step graph on the positions of L has a period p >= 2.
    rev ...        the reverse rule R -> L is, up to renaming, one of the rules checked directly.
"""
import sys, random, itertools
from collections import Counter, defaultdict
from math import factorial
import pynauty

def parse(s): return [(ord(w[0])-97,ord(w[1])-97) for w in s.split()]

def nauty_graph(layers,n):
    """undirected coloured graph for nauty: every arrow a -> b (with its multiplicity m and layer i) becomes a path a - s - t - b, s and t coloured by (i,m)"""
    adj=defaultdict(list); col=defaultdict(set); N=n
    for v in range(n): col[(0,0,0)].add(v)
    for i,E in enumerate(layers):
        for (a,b),m in Counter(E).items(): adj[a].append(N); adj[N].append(N+1); adj[N+1].append(b); col[(1,i,m)].add(N); col[(2,i,m)].add(N+1); N+=2
    keys=sorted(col); return pynauty.Graph(N,directed=False,adjacency_dict=dict(adj),vertex_coloring=[col[k] for k in keys]),tuple((k,len(col[k])) for k in keys)

def canon(layers,n): g,k=nauty_graph(layers,n); return k,pynauty.certificate(g)

def aut(E,n):
    g,_=nauty_graph([E],n); gen,m,e,orb,_=pynauty.autgrp(g); return int(round(m*10**e)),[tuple(x[:n]) for x in gen],orb[:n]

def embeddings(L,X,n,N):
    """all injective maps of the vertices of L to vertices of X with L contained in X (multiplicities count)"""
    out=[Counter() for _ in range(N)]; inn=[Counter() for _ in range(N)]
    for a,b in X: out[a][b]+=1; inn[b][a]+=1
    E=Counter(L); order=[L[0][0]]
    while len(order)<n: order.append(next(v for v in range(n) if v not in order and any((v,u) in E or (u,v) in E for u in order)))
    res=[]; f={}
    def rec(k):
        if k==n: res.append(tuple(f[v] for v in range(n))); return
        v=order[k]; need=[(u,E[(v,u)],E[(u,v)]) for u in order[:k] if (v,u) in E or (u,v) in E]
        if need: u,a,b=need[0]; cand=list(inn[f[u]]) if a else list(out[f[u]])
        else: cand=range(N)
        for x in cand:
            if x not in f.values() and all(out[x][f[u]]>=a and inn[x][f[u]]>=b for u,a,b in need): f[v]=x; rec(k+1); del f[v]
    rec(0); return res

def no_matching(a,b):
    adj=defaultdict(set); mate={}
    for x,y in zip(a,b): adj[x].add(y)
    def aug(u,seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if v not in mate or aug(mate[v],seen): mate[v]=u; return True
        return False
    return sum(aug(u,set()) for u in adj)<len(adj)

def check_C(L,R,n,words):
    leaves=[w for w in words if w[0].isalpha() and len(w)>2 and w[1] in '<>' and w[2:].isdigit()]; how=' '.join(w for w in words if w not in leaves and w!='none')
    X,Y,N,extra=list(L),list(R),n,1; cnt=Counter()
    for w in leaves:
        v,k=ord(w[0])-97,int(w[2:]); cnt[(v,w[1])]+=k
        for j in range(k): e=(N,v) if w[1]=='<' else (v,N); X.append(e); Y.append(e); N+=1; extra*=j+1
    ax,_,ox=aut(X,N); ay,_,oy=aut(Y,N)
    # the pointwise stabiliser of the vertices of L permutes only the extra leaves at each vertex
    if len(embeddings(L,X,n,N))*extra!=ax: return False
    if how=='count': return ay>ax
    if how=='one mark': return no_matching(ox,oy)
    return False

def orbits(n,perms):
    p=list(range(n))
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for g in perms:
        for i in range(n):
            a,b=f(i),f(g[i])
            if a!=b: p[a]=b
    return [f(i) for i in range(n)]

def check_M(L,R,n,kinds):
    A=embeddings(L,L,n,n); s=embeddings(L,R,n,n)
    if not s or len(kinds)!=n or set(kinds)<={'.'}: return False
    o=orbits(n,A+[s[0]])
    if any(kinds[i]!=kinds[j] for i in range(n) for j in range(n) if o[i]==o[j]): return False
    # (d) no permutation that fixes the vertices with tails and keeps the orbits maps L to R
    if any(all((kinds[v]=='.' or g[v]==v) and o[g[v]]==o[v] for v in range(n)) for g in s): return False
    # (c) with tails L occurs only as L
    X,N=list(L),n
    for v in range(n):
        cur=v
        for i in range(len(L)+1 if kinds[v]!='.' else 0):
            into={'<':True,'>':False,'z':i%2==0,'Z':i%2==1}[kinds[v]]; X.append((N,cur) if into else (cur,N)); cur=N; N+=1
    return len(embeddings(L,X,n,N))==len(A)

def check_G(L,R,n,p):
    from math import gcd
    A=embeddings(L,L,n,n); s=embeddings(L,R,n,n)[0]; key=lambda g:tuple(sorted((g[a],g[b]) for a,b in L)); e=tuple(range(n)); lev={key(e):0}; q=[e]; g=0
    for t in q:
        for a in A:
            w=tuple(t[a[s[i]]] for i in range(n)); k=key(w)
            if k not in lev: lev[k]=lev[key(t)]+1; q.append(w)
            else: g=gcd(g,abs(lev[key(t)]+1-lev[k]))
    return g==p and p>=2

def rules_expected(K):
    """number of rules, from new lists of graphs and the numbers of double cosets"""
    cur={canon([[(0,1)]],2):([(0,1)],2)}
    for e in range(2,K+1):
        nxt={}
        for E,n in cur.values():
            for a in range(n+1):
                for b in range(n+1):
                    if a==b: continue
                    F=E+[(a,b)]; m=n+1 if n in (a,b) else n; nxt.setdefault(canon([F],m),(F,m))
        cur=nxt
    tot=sym=both=0; classes=set()
    for k,(E,n) in cur.items():
        A=embeddings(E,E,n,n); ty=Counter()
        for g in A:
            seen=set(); c=[]
            for i in range(n):
                if i in seen: continue
                j,l=i,0
                while j not in seen: seen.add(j); j=g[j]; l+=1
                c.append(l)
            ty[tuple(sorted(c))]+=1
        # double cosets: 1/|A|^2 * sum over cycle types t of (number of elements of A of type t)^2 * (size of the centraliser in S_n)
        z=0
        for t,m in ty.items():
            cen=1
            for l,r in Counter(t).items(): cen*=l**r*factorial(r)
            z+=m*m*cen
        assert z%(len(A)**2)==0; r=z//len(A)**2-1; tot+=r
        i=Counter(b for a,b in E); o=Counter(a for a,b in E); so=any(o[v]==1 and i[v]==0 for v in range(n)); si=any(i[v]==1 and o[v]==0 for v in range(n))
        if len(A)>1:
            sym+=r
            if so and si: both+=r; classes.add(k)
    return len(cur),tot,sym,both,classes

if __name__=='__main__':
    K,fn=int(sys.argv[1]),sys.argv[2]; sample=int(sys.argv[3]) if len(sys.argv)>3 else 0
    lines=[l.rstrip('\n') for l in open(fn)]; total=len(lines)
    if not sample:
        ng,tot,sym,both,classes=rules_expected(K); print(f'{K} edges: {ng} connected graphs, {tot} rules, {sym} with symmetric L, {both} of them with both kinds of leaves')
    else: random.seed(1); lines=random.sample(lines,sample)
    keys={}; res=Counter(); revs=[]; bad=0
    for l in lines:
        a,info,cert=[x.strip() for x in l.split('|',2)]; Ls,Rs=a.split(' -> '); L,R=parse(Ls),parse(Rs); n=max(max(e) for e in L)+1
        if not sample:
            assert len(L)==len(R)==K and sorted(L)!=sorted(R) and canon([L],n)==canon([R],n) and canon([L],n) in classes
            k=canon([L,R],n); assert k not in keys; keys[k]=cert.startswith('rev')
        w=cert.split()
        if w[0]=='C': ok=check_C(L,R,n,w[1:]); t='counting, '+('more symmetries' if w[-1]=='count' else 'one mark')
        elif w[0]=='M': ok=check_M(L,R,n,w[1]); t='mirror'
        elif w[0]=='G': ok=check_G(L,R,n,int(w[2])); t='grading'
        elif w[0]=='rev': revs.append((L,R,n)); continue
        else: ok=False; t='open'
        if ok: res[t]+=1
        else: bad+=1; print('NOT CONFIRMED',l)
    for L,R,n in revs:
        if sample: res['reverse (not checked in a sample)']+=1; continue
        k=canon([R,L],n)
        if k in keys and not keys[k]: res['reverse of a checked rule']+=1
        else: bad+=1; print('NOT CONFIRMED (reverse)',L,R)
    if not sample: assert len(keys)==total==both, (len(keys),total,both)
    print(f'{len(lines)} of {total} lines checked:',', '.join(f'{t} {m}' for t,m in sorted(res.items())),'| not confirmed',bad)
