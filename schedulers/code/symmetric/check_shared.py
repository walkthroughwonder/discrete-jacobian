#!/usr/bin/env python3
"""Checks shared.txt (Section 7 of SYMMETRY.md): lists of graphs with fewer successors than members.  Needs networkx, not nauty.

    python3 check_shared.py [shared.txt]

A line reads: rule | number of copies of the vertices that never move | marks of the vertices 0, 1, 2, ... | the graphs, separated by ";".
All steps from every graph are carried out in full, wherever the left side occurs, and the results are compared up to isomorphism."""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from multiprocessing import Pool
import networkx as nx
from networkx.algorithms.isomorphism import categorical_node_match, categorical_edge_match
from check_limit import parse, steps
NM,EM=categorical_node_match('c',0),categorical_edge_match('m',0)

def graph(E,col):
    g=nx.DiGraph(); g.add_nodes_from((v,{'c':c}) for v,c in enumerate(col)); g.add_edges_from((a,b,{'m':m}) for (a,b),m in Counter(E).items()); return g

def classes(Es,col):
    """one graph for each isomorphism class"""
    reps=[]
    for E in {tuple(sorted(E)) for E in Es}:
        g=graph(E,col); d=Counter((col[v],g.in_degree(v,'m'),g.out_degree(v,'m')) for v in g)
        if not any(d==e and nx.is_isomorphic(g,h,NM,EM) for h,e in reps): reps.append((g,d))
    return len(reps)

def check(line):
    rule,_,col,gs=[x.strip() for x in line.split('|')]; L,R=[parse(z) for z in rule.split(' -> ')]; col=[int(c) for c in col.split(',')]
    gs=[[tuple(map(int,e.split('-'))) for e in g.split()] for g in gs.split(';')]; out=[]
    for X in gs:
        S=steps(L,X); assert S
        for f in S: c=Counter(X); c.subtract((f[a],f[b]) for a,b in L); c.update((f[a],f[b]) for a,b in R); assert min(c.values())>=0; out.append(tuple(c.elements()))
    return classes(gs,col)==len(gs) and classes(out,col)<len(gs)

if __name__=='__main__':
    ls=open(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'shared.txt')).read().splitlines()
    with Pool() as p: r=p.map(check,ls)
    for l,x in zip(ls,r):
        if not x: print('NOT CONFIRMED',l)
    print(f'{sum(r)} of {len(ls)} lists confirmed')
