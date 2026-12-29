#!/usr/bin/env python3
"""Checks the lists loops-K.txt: all rules L -> R with K edges in which L has loops and L without its loops is symmetric and has both kinds of
leaves (|R| = |L|, the same vertices, the same number of loops, R without loops a copy of L without loops, R != L).

    python3 check_loops.py K file

    count, picture ... for RULE   Lemma A for rules with loops: RULE is the rule without its loops, and in the picture Y has more symmetries than X
    graphs g1 / g2 / ...          a list of graphs with fewer successors than members
    mirror KINDS                  Theorem 3 with X = L; one letter for the tail at each vertex (. none, < in, > out, z Z alternating)
    one-way KINDS                 Theorem 3, second form: R is not a copy of L, and with the tails R contains no copy of L
Graphs are compared with nauty.  Copies of L are searched edge by edge here, in check_lists.py and in the search programs vertex by vertex."""
import sys, os, itertools
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from check_lists import parse, canon, check_C, orbits, embeddings

flat=lambda E:[e for e in E if e[0]!=e[1]]; loops=lambda E:[e for e in E if e[0]==e[1]]
key=lambda E,n:canon([flat(E),loops(E)],n)
size=lambda *Es:max(max(e) for E in Es for e in E)+1

def copies(L,E):
    """all injective maps of the vertices of the connected graph L (loops allowed) into E, found edge by edge"""
    m=Counter(E); need=Counter(L); todo=[e for e in need if e[0]!=e[1]]; order=[todo.pop(0)] if todo else []; seen=set(order[0]) if order else set()
    while todo:
        e=next(e for e in todo if e[0] in seen or e[1] in seen); todo.remove(e); order.append(e); seen|=set(e)
    lp=[(e[0],k) for e,k in need.items() if e[0]==e[1]]; cur=[{}]
    out=Counter(); inn=Counter()
    succ={}; pred={}
    for (a,b),k in m.items():
        if a!=b: succ.setdefault(a,[]).append(b); pred.setdefault(b,[]).append(a)
    for a,b in order:
        k=need[(a,b)]; new=[]
        for f in cur:
            if a in f and b in f: cand=[(f[a],f[b])]
            elif a in f: cand=[(f[a],y) for y in succ.get(f[a],[])]
            elif b in f: cand=[(x,f[b]) for x in pred.get(f[b],[])]
            else: cand=[e for e in m if e[0]!=e[1]]
            for x,y in cand:
                if m[(x,y)]<k: continue
                g=dict(f); g[a]=x; g[b]=y
                if len(set(g.values()))==len(g) and (a not in f or f[a]==x) and (b not in f or f[b]==y): new.append(g)
        cur=new
    return [f for f in cur if all(m[(f[v],f[v])]>=k for v,k in lp)]

def successors(L,R,E):
    N=size(E); out=set()
    for f in copies(L,E):
        c=Counter(E); c.subtract((f[a],f[b]) for a,b in L); c.update((f[a],f[b]) for a,b in R); out.add(key(list(c.elements()),N))
    return out

def with_tails(E,n,kinds,length):
    X,N=list(E),n
    for v,k in enumerate(kinds):
        if k=='.': continue
        cur=v
        for i in range(length):
            into={'<':True,'>':False,'z':i%2==0,'Z':i%2==1}[k]; X.append((N,cur) if into else (cur,N)); cur=N; N+=1
    return X

def isos(E,F,n):
    """all permutations of the vertices that map E to F (loops included)"""
    c=Counter(F); return [tuple(f[v] for v in range(n)) for f in copies(E,F) if Counter((f[a],f[b]) for a,b in E)==c]

def check_mirror(L,R,n,kinds):
    A=isos(L,L,n); S=isos(L,R,n)
    if not S or len(kinds)!=n or set(kinds)=={'.'}: return False
    o=orbits(n,A+S[:1]); T=[v for v in range(n) if kinds[v]!='.']
    return all(kinds[v]==kinds[w] for v in range(n) for w in range(n) if o[v]==o[w]) and len(copies(L,with_tails(L,n,kinds,len(L)+1)))==len(A) and not any(all(g[t]==t for t in T) for g in S)

def check_one_way(L,R,n,kinds):
    A=isos(L,L,n)
    if isos(L,R,n) or len(kinds)!=n or set(kinds)=={'.'}: return False
    o=orbits(n,A)
    return all(kinds[v]==kinds[w] for v in range(n) for w in range(n) if o[v]==o[w]) and len(copies(L,with_tails(L,n,kinds,len(L)+1)))==len(A) and not copies(L,with_tails(R,n,kinds,len(L)+1))

def expected(K):
    """number of rules by Burnside's lemma: orbits of A = Aut(L without loops) on triples (loops of L, copy of L without loops, loops of R), minus the case R = L"""
    tot=0
    for e in range(2,K):
        cur={canon([[(0,1)]],2):([(0,1)],2)}
        for m in range(2,e+1):
            nx={}
            for E,n in cur.values():
                for a in range(n+1):
                    for b in range(n+1):
                        if a!=b: F=E+[(a,b)]; w=n+1 if n in (a,b) else n; nx.setdefault(canon([F],w),(F,w))
            cur=nx
        for E,n in cur.values():
            i=Counter(b for a,b in E); o=Counter(a for a,b in E); A=embeddings(E,E,n,n)
            if len(A)==1 or not any(o[v]==1 and i[v]==0 for v in range(n)) or not any(i[v]==1 and o[v]==0 for v in range(n)): continue
            pos={tuple(sorted((g[a],g[b]) for a,b in E)) for g in itertools.permutations(range(n))}; lv=[c for c in itertools.product(range(K-e+1),repeat=n) if sum(c)==K-e]; s1=s2=0
            for g in A:
                fl=sum(all(c[g[v]]==c[v] for v in range(n)) for c in lv); fp=sum(tuple(sorted((g[a],g[b]) for a,b in P))==P for P in pos); s1+=fl*fp*fl; s2+=fl
            assert s1%len(A)==s2%len(A)==0; tot+=s1//len(A)-s2//len(A)
    return tot

if __name__=='__main__':
    K=int(sys.argv[1]); seen=set(); res=Counter(); sizes=Counter(); done={}
    for l in open(sys.argv[2]):
        a,t=l.rstrip('\n').split(' | '); L,R=[parse(z) for z in a.split(' -> ')]; n=size(L,R)
        assert len(L)==len(R)==K and len(loops(L))==len(loops(R))>0 and sorted(L)!=sorted(R) and canon([flat(L)],n)==canon([flat(R)],n)
        k=canon([flat(L),loops(L),flat(R),loops(R)],n); assert k not in seen; seen.add(k); ok=False
        if t.startswith('graphs'):
            G=[parse(g) for g in t[7:].split(' / ')]; S=[successors(L,R,g) for g in G]; kind='list of graphs'; sizes[len(G)]+=1
            ok=len({key(g,size(g)) for g in G})==len(G) and len({len(g) for g in G})==1 and all(S) and len(set().union(*S))<len(G)
        elif t.startswith('count'):
            p,q=t[len('count, picture '):].split(' for '); L0,R0=[parse(z) for z in q.split(' -> ')]; kind='Lemma A with loops'
            if (p,q) not in done: done[(p,q)]=check_C(L0,R0,size(L0,R0),p.split()+['count'])
            ok=done[(p,q)] and canon([L0,R0],n)==canon([flat(L),flat(R)],n)
        elif t.startswith('mirror'): kind='mirror'; ok=check_mirror(L,R,n,t.split()[1])
        elif t.startswith('one-way'): kind='one-way mirror'; ok=check_one_way(L,R,n,t.split()[1])
        else: kind='?'
        if not ok: print('NOT CONFIRMED',l[:160]); kind='NOT CONFIRMED'
        res[kind]+=1
    print(K,'edges: rules in the file',len(seen),'| number of such rules',expected(K),'|',dict(res),'| sizes of the lists',dict(sorted(sizes.items())))
