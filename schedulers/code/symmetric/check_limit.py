#!/usr/bin/env python3
"""Second check of limit.cpp (Theorem 2'), with other code: for every line that names a set of places it builds the graphs in full and counts exactly.

    python3 check_limit.py file [every k-th line] [first line]

X is L with N^u extra leaves at each named place.  All kinds of steps from X are listed with a search of its own (edge by edge), every result Y is
built in full, and |Aut X| and |Aut Y| are counted.  With n different marks at the n vertices there are n!/|Aut X| graphs X and at most the sum of
n!/|Aut Y| results, over all kinds of steps.  The line is confirmed if some N makes the second number smaller."""
import sys, re
from collections import Counter, defaultdict
from fractions import Fraction
from multiprocessing import Pool

def parse(s): return [(ord(w[0])-97,ord(w[1])-97) for w in s.split()]

def order(E):
    """|Aut|, exactly, without nauty: leaves of one vertex and kind may be exchanged freely; the rest is counted on the graph in which they are replaced by one
    leaf with their number as its colour"""
    d=Counter(v for e in E for v in e); bunch=Counter(); rest=[]
    for a,b in E:
        if d[a]==1 and d[b]>1: bunch[b,0]+=1
        elif d[b]==1 and d[a]>1: bunch[a,1]+=1
        else: rest.append((a,b))
    f=1
    for m in bunch.values():
        for i in range(2,m+1): f*=i
    V=sorted({v for e in rest for v in e}|{v for v,_ in bunch}); ix={v:i for i,v in enumerate(V)}; color={v:(bunch[v,0],bunch[v,1]) for v in V}
    c=Counter((ix[a],ix[b]) for a,b in rest); out=[dict() for _ in V]
    for (a,b),m in c.items(): out[a][b]=m
    n=len(V); cnt=0; im=[0]*n                      # the rest is small: count its symmetries by hand
    def go(i,used):
        nonlocal cnt
        if i==n: cnt+=1; return
        for y in range(n):
            if used>>y&1 or color[V[y]]!=color[V[i]] or out[y].get(y,0)!=out[i].get(i,0): continue
            if all(out[i].get(j,0)==out[y].get(im[j],0) and out[j].get(i,0)==out[im[j]].get(y,0) for j in range(i)): im[i]=y; go(i+1,used|1<<y)
    go(0,0); return f*cnt

def steps(L,X):
    """all embeddings of L in X, edge by edge; the edges of X are used at most as often as they occur"""
    todo=[L[0]]; rest=list(L[1:])
    while rest:
        s={v for e in todo for v in e}; e=next(e for e in rest if e[0] in s or e[1] in s); rest.remove(e); todo.append(e)
    C=Counter(X); f={}; out=[]
    def go(i):
        if i==len(todo): out.append(dict(f)); return
        a,b=todo[i]
        for (x,y) in [e for e in C if C[e]]:
            if a in f and f[a]!=x or b in f and f[b]!=y: continue
            if a not in f and x in f.values() or b not in f and y in f.values(): continue
            new=[v for v in (a,b) if v not in f]; f[a]=x; f[b]=y; C[x,y]-=1; go(i+1); C[x,y]+=1
            for v in new: del f[v]
    go(0); return out

def check(line):
    rule,h=line.split('#'); h=h.strip(); L,R=[parse(z) for z in rule.split('|')[0].split(' -> ')]
    if h=='no': return None
    if h.startswith('rev'): L,R=R,L; h=h[3:]
    H=[(ord(a)-97,'<>'.index(k),int(u or 1)) for a,k,u in re.findall(r'([a-z])([<>])(\d?)',h)]; n=max(max(e) for e in L)+1; q=len(L)
    def build(count):
        X=list(L); N=n; first={}
        for v,k,u in H:
            first[v,k]=N
            for i in range(count(u)): X.append((N,v) if k==0 else (v,N)); N+=1
        return X,N,first
    small,N0,first=build(lambda u:q)               # q leaves at each place are enough to see every kind of step
    kinds=[]
    where={first[p]+i:(p,i) for p in first for i in range(q)}
    for f in steps(L,small):
        ex=defaultdict(list)
        for x,y in f.items():
            if y in where: ex[where[y][0]].append(where[y][1])
        if all(sorted(z)==list(range(len(z))) and z==sorted(z) for z in ex.values()): kinds.append({x:where.get(y,y) for x,y in f.items()})
    for N1 in (2,4,8,16,32,64):
        cnt=lambda u:max(q,N1**u)
        if sum(cnt(u) for _,_,u in H)>5000: return False
        X,N,first=build(cnt); ax=order(X); Ys={}
        for f in kinds:
            g={x:(y if isinstance(y,int) else first[y[0]]+y[1]) for x,y in f.items()}; c=Counter(X); c.subtract((g[a],g[b]) for a,b in L); assert min(c.values())>=0
            c.update((g[a],g[b]) for a,b in R); Y=sorted(c.elements()); Ys.setdefault(tuple(Y),None)
        tot=sum(Fraction(ax,order(list(Y))) for Y in Ys)     # results that are isomorphic are counted more than once: this only makes the test harder
        if tot<1: return N1
    return False

if __name__=='__main__':
    k=int(sys.argv[2]) if len(sys.argv)>2 else 1; s=int(sys.argv[3]) if len(sys.argv)>3 else 0; lines=[l.strip() for l in open(sys.argv[1])][s::k]; c=Counter()
    with Pool(4) as p:
        for l,r in zip(lines,p.imap(check,lines,20)):
            c['no places named' if r is None else 'NOT CONFIRMED' if r is False else f'confirmed with N = {r}']+=1
            if r is False: print('NOT CONFIRMED',l)
    print(len(lines),'lines:',', '.join(f'{a} {b}' for a,b in sorted(c.items())))
