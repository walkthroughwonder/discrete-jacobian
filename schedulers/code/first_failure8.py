import first_failure as F, time, sys
t=time.time(); lev=F.levels(8); print([len(x) for x in lev],round(time.time()-t),"s",flush=True)
for R in ([(0,0),(0,1)],[(0,0),(1,0)]):
    for e in (7,8):
        adj={c:s for c in lev[e] if (s:=F.successors([(0,0),(1,1)],R,c))}
        print("aa bb ->",R,"e =",e,"active",len(adj),"covered" if F.covers(adj) else "FAILS",round(time.time()-t),"s",flush=True)
