# Independent recomputation (pure Python, no nauty, own matching) of the first failing number of edges of every rule.
import json, itertools, collections, sys, time
from functools import lru_cache
sys.setrecursionlimit(100000)
@lru_cache(maxsize=None)
def canon_comp(G):                                   # G: sorted tuple of edges of a connected graph on 0..n-1
    vs=sorted({v for e in G for v in e}); lo=collections.Counter(a for a,b in G if a==b); o=collections.Counter(a for a,b in G); i=collections.Counter(b for a,b in G)
    col={v:(lo[v],o[v],i[v]) for v in vs}
    for _ in range(len(vs)):                          # colour refinement
        new={v:(col[v],tuple(sorted(col[b] for a,b in G if a==v)),tuple(sorted(col[a] for a,b in G if b==v))) for v in vs}
        ids={c:k for k,c in enumerate(sorted(set(new.values())))}; new={v:ids[new[v]] for v in vs}
        if len(set(new.values()))==len(set(col.values())) : col=new; break
        col=new
    groups=collections.defaultdict(list)
    for v in vs: groups[col[v]].append(v)
    best=None
    for ps in itertools.product(*[itertools.permutations(groups[k]) for k in sorted(groups)]):
        nm={}
        for p in ps:
            for v in p: nm[v]=len(nm)
        s=tuple(sorted((nm[a],nm[b]) for a,b in G))
        if best is None or s<best: best=s
    return best
def canon(G):
    p={}
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for a,b in G:
        p.setdefault(a,a); p.setdefault(b,b); p[f(a)]=f(b)
    comps=collections.defaultdict(list)
    for a,b in G: comps[f(a)].append((a,b))
    out=[]
    for c in comps.values():
        nm={}
        for a,b in sorted(c): nm.setdefault(a,len(nm)); nm.setdefault(b,len(nm))
        out.append(canon_comp(tuple(sorted((nm[a],nm[b]) for a,b in c))))
    return tuple(sorted(out))
def edges(c):
    G=[]; k=0
    for comp in c:
        G+=[(a+k,b+k) for a,b in comp]; k+=1+max(max(e) for e in comp)
    return G,k
def levels(E):
    lev=[{()}]
    for e in range(E):
        new=set()
        for c in lev[-1]:
            G,n=edges(c)
            for a in range(n+1):
                for b in range(n+1): new.add(canon(G+[(a,b)]))
            new.add(canon(G+[(n,n+1)]))
        lev.append(new)
    return lev
def successors(L,R,c):
    G,n=edges(c); cnt=collections.Counter(G); out=set(); ds=list(cnt); vl={v for e in L for v in e}
    def rec(i,m,used):
        if i==len(L):
            H=cnt-used; mm=dict(m); k=n
            for v in sorted({v for e in R for v in e}):
                if v not in mm: mm[v]=k; k+=1
            out.add(canon(list(H.elements())+[(mm[a],mm[b]) for a,b in R])); return
        a,b=L[i]
        for (x,y) in ds:
            if used[(x,y)]>=cnt[(x,y)] or (a==b)!=(x==y): continue
            if m.get(a,x)!=x or m.get(b,y)!=y: continue
            if a not in m and x in m.values(): continue
            if b not in m and a!=b and (y in m.values()): continue
            m2=dict(m); m2[a]=x; m2[b]=y; u=used.copy(); u[(x,y)]+=1; rec(i+1,m2,u)
    rec(0,{},collections.Counter()); return out
def covers(adj):                                    # is there a matching that covers every key of adj?
    mate={}
    def aug(s,seen):
        for t in adj[s]:
            if t in seen: continue
            seen.add(t)
            if t not in mate or aug(mate[t],seen): mate[t]=s; return True
        return False
    return all(aug(s,set()) for s in adj)
if __name__=="__main__":
    t0=time.time(); lev=levels(6); print("graphs by edges",[len(x) for x in lev],round(time.time()-t0),"s",flush=True)
    rules=json.load(open('rules_python.json')); name=lambda X:''.join(chr(97+a)+chr(97+b)+' ' for a,b in X); res={}
    todo=[([tuple(e) for e in L],[tuple(e) for e in R]) for L,R in rules]
    for e in range(1,6):
        rest=[]
        for L,R in todo:
            adj={c:successors(L,R,c) for c in lev[e]}; adj={c:s for c,s in adj.items() if s}
            if covers(adj): rest.append((L,R))
            else: res[name(L)+'-> '+name(R)]=e
        todo=rest; print("e =",e,"first failures",sum(v==e for v in res.values()),"left",len(todo),round(time.time()-t0),"s",flush=True)
    left6=[(L,R) for L,R in todo if len(L)==2 and sorted(L)!=sorted(R)]
    for L,R in left6:
        adj={c:successors(L,R,c) for c in lev[6]}; adj={c:s for c,s in adj.items() if s}; k=name(L)+'-> '+name(R)
        if not covers(adj): res[k]=6
        print("e = 6",k,"fails" if k in res else "still fine",round(time.time()-t0),"s",flush=True)
    json.dump(res,open('first_failure.json','w')); by=collections.defaultdict(dict)
    for r in map(json.loads,open('full5.jsonl')): by[r['rule']][r['e']]=r['fibre']
    for r in map(json.loads,open('extra6.jsonl')): by[r['rule']][r['e']]=r['fibre']
    cpp={k:min(e for e,f in d.items() if f>1) for k,d in by.items() if any(f>1 for f in d.values())}
    print("agrees with the C++ program:",cpp==res or {k:(cpp.get(k),res.get(k)) for k in set(cpp)|set(res) if cpp.get(k)!=res.get(k)}, collections.Counter(res.values()))
