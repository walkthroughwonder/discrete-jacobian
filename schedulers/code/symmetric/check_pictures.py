#!/usr/bin/env python3
"""Checks the 43 rules with seven edges for which the picture X = L was not enough (seven_special.txt), again with nauty and check_lists.py.
   picture ... tails ...   mirror theorem with X = L + leaves: conditions (a) to (d)
   graphs g1 / g2 / ...    a list of graphs with fewer successors than members (all steps are carried out)"""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from check_lists import parse, embeddings, aut, orbits, canon
def picture(L,R,text):
    left,right=text.split(' tails '); n=max(max(e) for e in L)+1; X,Y,N,extra=list(L),list(R),n,1
    for w in left.split()[1:]:
        if w=='none': continue
        v,k=ord(w[0])-97,int(w[2:])
        for j in range(k): e=(N,v) if w[1]=='<' else (v,N); X.append(e); Y.append(e); N+=1; extra*=j+1
    kind={}
    for w in right.split():
        for ch in w[:-1]: kind[ord(ch)-97]=w[-1]
    ax,gen,_=aut(X,N); emb=embeddings(L,X,n,N)
    if len(emb)*extra!=ax: return 'a'                                   # (a) all embeddings of L in X are equivalent under Aut(X)
    s=embeddings(X,Y,N,N)
    if not s: return 'b'                                                # (b) Y is another copy of X on the same vertices
    o=orbits(N,gen+[s[0]])
    if any(o[u]==o[v] and kind.get(u)!=kind.get(v) for u in range(N) for v in range(N)): return 'tails'
    Z,M=list(X),N
    for v,k in kind.items():
        cur=v
        for i in range(len(L)+1):
            into={'<':True,'>':False,'z':i%2==0,'Z':i%2==1}[k]; Z.append((M,cur) if into else (cur,M)); cur=M; M+=1
    if len(embeddings(L,Z,n,M))!=len(emb): return 'c'                   # (c) no copy of L uses a tail
    if any(all((v not in kind or g[v]==v) and o[g[v]]==o[v] for v in range(N)) for g in s): return 'd'     # (d) the tails show the difference
    return ''
def graphs(L,R,text):
    n=max(max(e) for e in L)+1; A=set(); S=set(); d=Counter(R); d.subtract(Counter(L))
    for g in text.split(' / '):
        E=parse(g); N=max(max(e) for e in E)+1; key=lambda E:canon([[e for e in E if e[0]!=e[1]],[e for e in E if e[0]==e[1]]],N)
        A.add(key(E)); X=[e for e in E if e[0]!=e[1]]; emb=embeddings(L,X,n,N); assert emb
        for p in emb: c=Counter(E); c.update({(p[a],p[b]):m for (a,b),m in d.items()}); assert min(c.values())>=0; S.add(key(list(c.elements())))
    return len(A),len(S)
res=Counter()
for l in open(sys.argv[1]):
    a,t=l.rstrip('\n').split(' | '); L,R=[parse(z) for z in a.split(' -> ')]
    if t.startswith('picture'): r=picture(L,R,t); res['mirror with a larger picture' if not r else 'FAILS at '+r+': '+a]+=1
    else: x,y=graphs(L,R,t.split(' ',1)[1]); res[f'list of {x} graphs with {y} successors'+('' if y<x else ' FAILS')]+=1
print(dict(res))
