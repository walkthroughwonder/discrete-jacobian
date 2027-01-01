#!/usr/bin/env python3
"""The table at the end of Section 5 of SYMMETRY.md: what the rules need that general_arguments.py and Theorem 2' (limit.cpp) leave open.

    python3 rest.py rules-6.txt limit-6.txt        (the lists from the two archives; about half a minute)

Every argument is checked again with the functions of check_lists.py.  "L alone": an argument that uses only L and R, of whatever size: one mark on L
(Lemma A (b) with X = L), tails (Theorem 3 with X = L) or a grading.  Otherwise the number of additional leaves in the picture X for Lemma A."""
import sys, os, re
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from multiprocessing import Pool
from check_lists import parse, check_C, check_M, check_G
from general_arguments import argument

def look(l):
    p=l.split('|'); L,R=[parse(z) for z in p[0].split(' -> ')]; n=max(max(e) for e in L)+1
    if argument(L,R,n): return None
    w=p[2].split(); ok={'C':lambda:check_C(L,R,n,w[1:]),'M':lambda:check_M(L,R,n,w[1]),'G':lambda:check_G(L,R,n,int(w[2]))}.get(w[0],lambda:False)()
    if not ok: return 'NOT CONFIRMED'
    if w[0]=='M': return 'L alone, tails'
    if w[0]=='G': return 'L alone, grading'
    k=sum(int(x) for x in re.findall(r'[a-z][<>](\d+)',p[2])); return f'{k} additional leaves' if k else 'L alone, one mark'

if __name__=='__main__':
    done={l.split('|')[0].strip() for l in open(sys.argv[2])} if len(sys.argv)>2 else set()
    ls=[l for l in open(sys.argv[1]) if l.split('|')[0].strip() not in done]
    with Pool() as p: c=Counter(x for x in p.imap(look,ls,500) if x)
    print(sum(c.values()),'rules are left:',', '.join(f'{k}: {v}' for k,v in sorted(c.items())))
