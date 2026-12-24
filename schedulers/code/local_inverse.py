# Second, independent test of local invertibility, straight from the definition (no use of the criterion in classify.cpp).
# A rule is locally invertible if the graph H together with the place (the set of edges just written) determines the graph
# before the step up to isomorphism.  We build H = C + R in contexts C that mark any chosen set of vertices of the place by
# pairwise different numbers of loops (10, 20, ...), and two further marked vertices outside it, list every graph G with a step
# G => H at that place, and compare them up to isomorphism by brute force.
import json, itertools, collections
def canon(G):
    vs=sorted({v for e in G for v in e}); lo=collections.Counter(a for a,b in G if a==b); deg=collections.Counter(v for e in G for v in e)
    out=collections.Counter(a for a,b in G); key={v:(lo[v],out[v],deg[v]) for v in vs}; groups=collections.defaultdict(list)
    for v in vs: groups[key[v]].append(v)
    ks=sorted(groups); best=None
    for ps in itertools.product(*[itertools.permutations(groups[k]) for k in ks]):
        nm={}; 
        for p in ps:
            for v in p: nm[v]=len(nm)
        s=tuple(sorted((nm[a],nm[b]) for a,b in G))
        if best is None or s<best: best=s
    return (tuple((k,len(groups[k])) for k in ks),best)
def predecessors(L,R,ctx,extra):
    vl=sorted({v for e in L for v in e}); vr=sorted({v for e in R for v in e}); new=[v for v in vr if v not in vl]; forgotten=[v for v in vl if v not in vr]
    ctxv={v for e in ctx for v in e}; place=sorted(tuple(e) for e in R); res=set()
    for p in itertools.permutations(vr):                       # how the variables of R sit on the place
        m=dict(zip(vr,p))
        if sorted((m[a],m[b]) for a,b in R)!=place: continue
        if any(m[v] in ctxv for v in new): continue            # created vertices are new: the context cannot use them
        free=[w for w in extra if True]+[200+i for i in range(len(forgotten))]
        newimg={m[v] for v in new}
        # a forgotten vertex may sit on any vertex that is not the image of another variable; the vertices of the place are all used by m
        for q in itertools.permutations(free,len(forgotten)):
            mm=dict(m); mm.update(zip(forgotten,q)); G=list(ctx)+[(mm[a],mm[b]) for a,b in L]
            if any(v in newimg for e in G for v in e): continue
            res.add(canon(G))
    return res
rules=json.load(open('rules_python.json')); li=[]; nonforget=0
for L,R in rules:
    L=[tuple(e) for e in L]; R=[tuple(e) for e in R]; vr=sorted({v for e in R for v in e}); vl={v for e in L for v in e}
    nonforget+= vl<=set(vr)
    ok=True
    for k in range(len(vr)+1):
        for marked in itertools.combinations(vr,k):
            ctx=[(v,v) for i,v in enumerate(marked) for _ in range(10*(i+1))]+[(100,100)]*70+[(101,101)]*90
            if len(predecessors(L,R,ctx,[100,101]))>1: ok=False; break
        if not ok: break
    if ok: li.append((L,R))
print("rules",len(rules),"| no forgotten vertex",nonforget,"| locally invertible by the definition, in marking contexts:",len(li),"| of these forgetting:",sum(not {v for e in L for v in e}<={v for e in R for v in e} for L,R in li))
name=lambda X:' '.join(chr(97+a)+chr(97+b) for a,b in X)
json.dump([[L,R] for L,R in li],open('local_inverse.json','w'))
