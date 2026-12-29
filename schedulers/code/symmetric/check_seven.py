#!/usr/bin/env python3
"""The second check for seven edges, in halves:  python3 check_seven.py run file out.npz      (one process for each file)
                                                python3 check_seven.py join out1.npz out2.npz
Every line is checked with the functions of check_lists.py.  Of the canonical form of a rule only a 64-bit hash is kept."""
import sys, os, hashlib, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
import numpy as np
from check_lists import parse, canon, check_C, check_M, check_G, rules_expected

def h(L,R,n):
    k,c=canon([L,R],n); return int.from_bytes(hashlib.blake2b(repr(k).encode()+c,digest_size=8).digest(),'big')

if sys.argv[1]=='run':
    direct=[]; rev=[]; back=[]; openk=[]; openl=[]; res=Counter(); t=time.time()
    for i,l in enumerate(open(sys.argv[2])):
        a,info,cert=[x.strip() for x in l.split('|',2)]; Ls,Rs=a.split(' -> '); L,R=parse(Ls),parse(Rs); n=max(max(e) for e in L)+1
        assert len(L)==len(R)==7 and sorted(L)!=sorted(R) and canon([L],n)==canon([R],n)
        w=cert.split(); k=h(L,R,n)
        if w[0]=='rev': rev.append(k); back.append(h(R,L,n)); res['reverse']+=1; continue
        if w[0]=='NONE': openk.append(k); openl.append(a); res['open']+=1; continue
        ok={'C':lambda:check_C(L,R,n,w[1:]),'M':lambda:check_M(L,R,n,w[1]),'G':lambda:check_G(L,R,n,int(w[2]))}[w[0]]()
        assert ok,l
        direct.append(k); res[{'C':'counting','M':'mirror','G':'grading'}[w[0]]]+=1
        if i%200000==0: print(i,round(time.time()-t),'s',dict(res),flush=True)
    np.savez_compressed(sys.argv[3],direct=np.array(direct,dtype=np.uint64),rev=np.array(rev,dtype=np.uint64),back=np.array(back,dtype=np.uint64),open=np.array(openk,dtype=np.uint64),lines=np.array(openl))
    print('done',dict(res),round(time.time()-t),'s')
else:
    z=[np.load(f) for f in sys.argv[2:]]; g=lambda k:np.concatenate([x[k] for x in z])
    d,r,b,o=g('direct'),g('rev'),g('back'),g('open'); allk=np.concatenate([d,r,o])
    ng,tot,sym,both,_=rules_expected(7); print(f'7 edges: {ng} connected graphs, {tot} rules, {sym} with symmetric L, {both} of them with both kinds of leaves')
    print('different rules in the files:',len(np.unique(allk)),'of',len(allk),'lines; reverse rules found among the rules checked directly:',int(np.isin(b,d).sum()),'of',len(b),'; open:',len(o))
