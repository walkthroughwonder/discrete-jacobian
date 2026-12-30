"""Section 7 of SYMMETRY.md: m equal markers on n equal places; a step moves one marker to any other place.  For n = 2 to 9 the smallest m <= 16
for which some states have together fewer successors than their number, with the states.  Takes a few seconds, needs nothing."""
import sys
sys.setrecursionlimit(100000)
def parts(m,n,mx=None):
    mx=m if mx is None else mx
    if n==0:
        if m==0: yield ()
        return
    for a in range(min(m,mx),-1,-1):
        if a*n<m: break
        for r in parts(m-a,n-1,a): yield (a,)+r
def viol(n,m):
    S={}
    for p in parts(m,n):
        t=set()
        for i in range(n):
            if p[i]:
                for j in range(n):
                    if j!=i: q=list(p); q[i]-=1; q[j]+=1; t.add(tuple(sorted(q,reverse=True)))
        S[p]=t
    mate={}
    def aug(u,seen):
        for v in S[u]:
            if v not in seen:
                seen.add(v)
                if v not in mate or aug(mate[v],seen): mate[v]=u; return 1
        return 0
    for u in S:
        seen=set()
        if not aug(u,seen): return {u}|{mate[v] for v in seen},seen
for n in range(2,10):
    for m in range(1,17):
        r=viol(n,m)
        if r: print(n,m,len(r[0]),len(r[1]),sorted(r[0]) if len(r[0])<9 else ''); break
    else: print(n,'none')
