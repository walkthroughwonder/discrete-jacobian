# The rule that moves the centre of a star with k leaves to one of the leaves, on n = k+1 vertices without further edges: a graph is
# a partition of t into at most n parts (how many stars have their centre at each vertex), and a step moves one unit from one part to
# another.  Is there an injective choice of steps?  For k = 3 the answer is no at t = 4, that is, for graphs with 12 edges; the
# certificate is written out in verify_three.py.
import sys
sys.setrecursionlimit(100000)
def parts(t,n,m=None):
    if m is None: m=t
    if n==0:
        if t==0: yield ()
        return
    for a in range(min(t,m),-1,-1):
        if a*n<t: break
        for r in parts(t-a,n-1,a): yield (a,)+r
def succ(p):
    out=set()
    for i in range(len(p)):
        if p[i]==0: continue
        for j in range(len(p)):
            if i!=j:
                q=list(p); q[i]-=1; q[j]+=1; out.add(tuple(sorted(q,reverse=True)))
    return out
def deficit(t,n):
    S=list(parts(t,n)); adj={p:sorted(succ(p)) for p in S}; to={}
    def aug(p,seen):
        for q in adj[p]:
            if q in seen: continue
            seen.add(q)
            if q not in to or aug(to[q],seen): to[q]=p; return True
        return False
    return len(S)-sum(aug(p,set()) for p in S), len(S)
for n in range(2,9):
    T={2:40,3:40,4:30,5:26,6:22,7:20,8:20}[n]
    bad=[(t,deficit(t,n)[0]) for t in range(1,T+1)]
    print("leaves",n-1,"tested t <=",T,"fails for t =",[b for b in bad if b[1]])
