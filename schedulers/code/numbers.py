# All numbers about the 1501 rules that the paper quotes, recomputed from the data files.
import json, collections, itertools
rules=json.load(open('rules_python.json')); name=lambda X:''.join(chr(97+a)+chr(97+b)+' ' for a,b in X)
first=json.load(open('first_failure.json')); first['aa bb -> aa ab ']=8; first['aa bb -> aa ba ']=8          # e = 7, 8: first_failure8.py
li={name(L)+'-> '+name(R) for L,R in json.load(open('local_inverse.json'))}; halt={r['rule']:r for r in map(json.loads,open('halting.jsonl'))}
V=lambda X:sorted({v for e in X for v in e}); loops=lambda X:sum(a==b for a,b in X)
def auts(X,vs):
    key=sorted(map(tuple,X)); out=[]
    for p in itertools.permutations(vs):
        m=dict(zip(vs,p))
        if sorted((m[a],m[b]) for a,b in X)==key: out.append(m)
    return out
def leaves(X,side): return [e[side] for e in X if e[0]!=e[1] and sum(e[side] in f for f in X)==1]          # 0: source-leaves, 1: sink-leaves
def connected(X):
    vs=V(X); seen={vs[0]}; todo=[vs[0]]
    while todo:
        x=todo.pop()
        for a,b in X:
            for u,w in ((a,b),(b,a)):
                if u==x and w not in seen: seen.add(w); todo.append(w)
    return len(seen)==len(vs)
T=collections.OrderedDict((k,set()) for k in ('2a','2b','3a','3b','4')); keys=[]; info={}
for L,R in rules:
    k=name(L)+'-> '+name(R); keys.append(k); vl,vr=V(L),V(R); N=[x for x in vr if x not in vl]; forg=not set(vl)<=set(vr)
    nonloop=[e for e in L if e[0]!=e[1]]; star=set(V(nonloop))==set(vl) or not nonloop; pure=len(nonloop) in (0,len(L))
    if forg and star: T['2a'].add(k)
    if not forg and pure:
        gamma={tuple(m[x] for x in vl) for m in auts(R,vr) if {m[x] for x in N}==set(N)}
        if len(gamma)>len(auts(L,vl)): T['2b'].add(k)
    if halt[k]['halting']>=2: T['3a'].add(k)
    if not N and (loops(R)<loops(L) or len(R)-loops(R)<len(L)-loops(L)): T['3b'].add(k)
    # Theorem 4: L connected, and without automorphisms once its loops are deleted, or without source-leaves, or without sink-leaves;
    # then R = L or R has more edges
    if connected(L) and (len(auts(nonloop,V(nonloop)))==1 or not leaves(L,0) or not leaves(L,1)) and len(R)<=len(L) and sorted(map(tuple,L))!=sorted(map(tuple,R)): T['4'].add(k)
    info[k]=dict(conn=connected(L),forg=forg,li=k in li,l=len(L),r=len(R),same=sorted(map(tuple,L))==sorted(map(tuple,R)))
none=set(first); keep=set(keys)-none
print("rules",len(keys),"none",len(none),"keepers",len(keep),"forget none",sum(not info[k]['forg'] for k in keys),"locally invertible",len(li))
print("a theorem hits a keeper:",[(t,k) for t in T for k in T[t]&keep])
for t in T: print("Theorem",t,len(T[t]))
U=set().union(*T.values()); print("explained",len(U),"| locally invertible failures",len(none&li),"explained",len(U&li),"by 3 alone",len((T['3a']|T['3b'])&li),"by 2 alone",len((T['2a']|T['2b'])&li),"by 4 alone",len(T['4']&li))
print("explained by 2 and 3 only",len(set().union(*(T[t] for t in ('2a','2b','3a','3b')))),"; new by 4:",sorted(T['4']-set().union(*(T[t] for t in ('2a','2b','3a','3b')))))
print("connected failures without explanation:",sorted(k for k in none-U if info[k]['conn']))
print("rest",len(none-U),sorted(collections.Counter(k.split(' -> ')[0] for k in none-U).items(),key=lambda x:(-x[1],x[0])))
conn=[k for k in none if info[k]['conn']]; print("connected failures",len(conn),"explained",len(U&set(conn)))
print("two edges left, locally invertible, not trivial:",sum(info[k]['l']==2 and k in li and not info[k]['same'] for k in keys))
print("one edge to two, locally invertible:",sum(info[k]['l']==1 and info[k]['r']==2 and k in li for k in keys),"with scheduler",sum(info[k]['l']==1 and info[k]['r']==2 for k in keep))
tab=collections.Counter((('forgets' if info[k]['forg'] else 'LI' if k in li else 'keeps, not LI'),first[k]) for k in none)
for kind in ('forgets','keeps, not LI','LI'): print(kind,[tab[(kind,e)] for e in range(2,9)],sum(tab[(kind,e)] for e in range(2,9)))
print('all',[sum(first[k]==e for k in none) for e in range(2,9)])
certs=json.load(open('certs.json'))['certs']; print("certificates",len(certs),"sizes of A",sorted(collections.Counter(len(c[3]) for c in certs).items()),"| at the first failing size:",all(c[2]==first[c[0]+' '] for c in certs))
