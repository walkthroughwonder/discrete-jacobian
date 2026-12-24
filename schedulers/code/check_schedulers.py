# Tests the explicit schedulers of the paper on every graph with at most EMAX edges.
# "allowed(S)" lists every move the scheduler may choose; the claim is that the result
# determines S up to isomorphism, whichever allowed move is taken.  Independent of classify.cpp.
import sys, pynauty
from collections import Counter, defaultdict
EMAX=int(sys.argv[1]) if len(sys.argv)>1 else 5
def canon(G):
    vs=sorted({v for e in G for v in e}); n=len(vs); m=len(G); ix={v:i for i,v in enumerate(vs)}
    adj={i:[] for i in range(n+m)}
    for k,(a,b) in enumerate(G): adj[ix[a]].append(n+k); adj[n+k].append(ix[b])
    if n==0: return ()
    g=pynauty.Graph(n+m,directed=True,adjacency_dict=adj,vertex_coloring=[set(range(n)),set(range(n,n+m))])
    lab=pynauty.canon_label(g); pos={v:i for i,v in enumerate(lab)}
    return tuple(sorted((pos[ix[a]],pos[ix[b]]) for a,b in G))
levels=[{()}]
for e in range(1,EMAX+1):
    out=set()
    for G in levels[-1]:
        V=max([v for x in G for v in x],default=-1)+1
        for a in range(V+1):
            for b in range(V+2 if a==V else V+1): out.add(canon(G+((a,b),)))
    levels.append(out)
print("graphs by edges:",[len(l) for l in levels])
class D:   # degree data
    def __init__(s,G):
        s.G=G; s.c=Counter(G); s.V=sorted({v for e in G for v in e}); s.new=max(s.V,default=-1)+1
        s.lo=Counter(a for a,b in G if a==b); s.out=Counter(a for a,b in G if a!=b); s.inn=Counter(b for a,b in G if a!=b)
    def nl(s): return [e for e in s.c if e[0]!=e[1]]
    def sinkleaf(s,v): return s.lo[v]==0 and s.out[v]==0 and s.inn[v]==1
    def srcleaf(s,v): return s.lo[v]==0 and s.out[v]==1 and s.inn[v]==0
    def through(s,v): return s.lo[v]==0 and s.out[v]==1 and s.inn[v]==1
    def outn(s,v): return [b for a,b in s.c if a==v and b!=v]
    def inn_(s,v): return [a for a,b in s.c if b==v and a!=v]
def upd(G,rem,add):
    H=list(G)
    for e in rem: H.remove(e)
    return tuple(H+list(add))
def rev(G): return tuple((b,a) for a,b in G)
# ---- additive rules: eligible(S) gives the possible new edges; site = edge without fresh vertex
def additive(elig,count):
    def allowed(G):
        d=D(G); el=elig(d)
        if not el: return []
        m=max(count(d,x) for x in el); return [upd(G,[],[x[1]]) for x in el if count(d,x)==m]
    return allowed
nleaf_out=lambda d,v: sum(1 for w in d.outn(v) if d.sinkleaf(w))      # sink-leaves at v
nleaf_in=lambda d,v: sum(1 for w in d.inn_(v) if d.srcleaf(w))        # source-leaves at v
R={}
R['aa -> aa aa']=additive(lambda d:[(v,(v,v)) for v in d.V if d.lo[v]], lambda d,x:d.lo[x[0]])
R['aa -> aa ab']=additive(lambda d:[(v,(v,d.new)) for v in d.V if d.lo[v]], lambda d,x:nleaf_out(d,x[0]))
R['aa -> aa ba']=additive(lambda d:[(v,(d.new,v)) for v in d.V if d.lo[v]], lambda d,x:nleaf_in(d,x[0]))
R['ab -> aa ab']=additive(lambda d:[(v,(v,v)) for v in d.V if d.out[v]], lambda d,x:d.lo[x[0]])
R['ab -> ab bb']=additive(lambda d:[(v,(v,v)) for v in d.V if d.inn[v]], lambda d,x:d.lo[x[0]])
R['ab -> ab ab']=additive(lambda d:[(e,e) for e in d.nl()], lambda d,x:d.c[x[0]])
R['ab -> ab ac']=additive(lambda d:[(v,(v,d.new)) for v in d.V if d.out[v]], lambda d,x:nleaf_out(d,x[0]))
R['ab -> ab bc']=additive(lambda d:[(v,(v,d.new)) for v in d.V if d.inn[v]], lambda d,x:nleaf_out(d,x[0]))
R['ab -> ab ca']=additive(lambda d:[(v,(d.new,v)) for v in d.V if d.out[v]], lambda d,x:nleaf_in(d,x[0]))
R['ab -> ab cb']=additive(lambda d:[(v,(d.new,v)) for v in d.V if d.inn[v]], lambda d,x:nleaf_in(d,x[0]))
# ---- bud rule aa -> ab bb
def bud(d,v): return d.lo[v]==1 and d.inn[v]==1 and d.out[v]==0
def stem(d,b):
    k=1; x=d.inn_(b)[0]
    while d.through(x): k+=1; x=d.inn_(x)[0]
    return k
def budrule(G):
    d=D(G); L=[v for v in d.V if d.lo[v]]
    if not L: return []
    B=[v for v in L if bud(d,v)]
    if B: m=max(stem(d,b) for b in B); L=[b for b in B if stem(d,b)==m]
    return [upd(G,[(a,a)],[(a,d.new),(d.new,d.new)]) for a in L]
R['aa -> ab bb']=budrule; R['aa -> ba bb']=lambda G:[rev(T) for T in budrule(rev(G))]
# ---- cut rule ab -> ac db
def cut(G):
    d=D(G); E=d.nl()
    lf=[(a,b) for a,b in E if d.sinkleaf(b) or d.srcleaf(a)]
    return [upd(G,[e],[(e[0],d.new),(d.new+1,e[1])]) for e in (lf or E)]
R['ab -> ac db']=cut
# ---- subdivision ab -> ac cb
def run(d,x):
    k=0; seen=set()
    while d.through(x) and x not in seen: seen.add(x); k+=1; x=d.outn(x)[0]
    return k
def subdiv(G):
    d=D(G); E=d.nl()
    if not E: return []
    F=[(a,b) for a,b in E if not d.through(a)] or E   # front edges; otherwise the non-loop edges form disjoint cycles
    m=max(run(d,b) for a,b in F); E=[(a,b) for a,b in F if run(d,b)==m]
    return [upd(G,[e],[(e[0],d.new),(d.new,e[1])]) for e in E]
R['ab -> ac cb']=subdiv
# ---- flip a->b to b->a, new sink-leaf at the old tail a:  ab -> ac ba
def fliptail(G):
    d=D(G); E=d.nl()
    if not E: return []
    A=[v for v in d.V if nleaf_out(d,v)]
    if A: m=max(nleaf_in(d,v) for v in A); E=[(a,b) for a,b in E if a in A and nleaf_in(d,a)==m and d.sinkleaf(b)]
    elif any(d.inn[a]==0 for a,b in E): E=[(a,b) for a,b in E if d.inn[a]==0]
    else: m=max(d.out[b]+d.lo[b] for a,b in E); E=[(a,b) for a,b in E if d.out[b]+d.lo[b]==m]   # head of largest out-degree (loops count)
    return [upd(G,[e],[(e[1],e[0]),(e[0],d.new)]) for e in E]
R['ab -> ac ba']=fliptail; R['ab -> ba cb']=lambda G:[rev(T) for T in fliptail(rev(G))]
# ---- flip a->b to b->a, new sink-leaf at the old head b:  ab -> ba bc
def tail(d,c):          # v <- w1 <- ... <- wk -> c ; returns k
    w=d.inn_(c)[0]; 
    if not (d.lo[w]==0 and d.inn[w]==0 and d.out[w]==2 and len(set(d.outn(w)))==2): return 0
    k=1; x=[y for y in d.outn(w) if y!=c][0]
    while d.through(x): k+=1; x=d.outn(x)[0]
    return k
def fliphead(G):
    d=D(G); E=d.nl()
    if not E: return []
    C=[(a,b) for a,b in E if d.sinkleaf(b)]
    if C: m=max(tail(d,b) for a,b in C); E=[(a,b) for a,b in C if tail(d,b)==m]
    elif any(d.out[b]==0 for a,b in E): E=[(a,b) for a,b in E if d.out[b]==0]
    else: m=max(d.inn[a]+d.lo[a] for a,b in E); E=[(a,b) for a,b in E if d.inn[a]+d.lo[a]==m]   # tail of largest in-degree (loops count)
    return [upd(G,[e],[(e[1],e[0]),(e[1],d.new)]) for e in E]
R['ab -> ba bc']=fliphead; R['ab -> ba ca']=lambda G:[rev(T) for T in fliphead(rev(G))]
# ---- generic check that every allowed move is a legal step of the rule
def steps(G,rule):
    l,r=[ [ (ord(x[0])-97,ord(x[1])-97) for x in side.split()] for side in rule.split(' -> ')]
    out=set(); d=D(G); res=[]
    def rec(i,b,H):
        if i==len(l):
            bb=dict(b); n=d.new
            for e in r:
                for v in e:
                    if v not in bb: bb[v]=n; n+=1
            out.add(canon(tuple(H)+tuple((bb[x],bb[y]) for x,y in r))); return
        p=l[i]
        for e in set(H):
            nb=dict(b); ok=True
            for pv,v in zip(p,e):
                if pv in nb: ok&=nb[pv]==v
                elif v in nb.values(): ok=False
                else: nb[pv]=v
            if ok: H2=list(H); H2.remove(e); rec(i+1,nb,H2)
    rec(0,{},list(G)); return out
print("rules with a scheduler to test:",len(R)); bad=0
for rule,allowed in R.items():
    line=[]
    for e in range(1,EMAX+1):
        pre=defaultdict(set); n=0; moves=0; legal=True
        for G in levels[e]:
            ts={canon(T) for T in allowed(G)}; st=steps(G,rule)
            legal &= ts<=st and bool(ts)==bool(st); n+=bool(ts); moves+=len(ts)
            for t in ts: pre[t].add(G)
        inj=all(len(x)==1 for x in pre.values()); bad+=(not inj) or (not legal); line.append((e,n,moves,legal,inj))
    print(rule, "OK" if all(l and i for *_,l,i in line) else "FAIL", line[-1])
print("failures:",bad)
