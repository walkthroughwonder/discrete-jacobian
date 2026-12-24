import json,collections
by=collections.defaultdict(dict)
for fn in ('full5.jsonl','extra6.jsonl','extra8.jsonl'):
    for l in open(fn):
        r=json.loads(l); by[r['rule']][r['e']]=r
def G(s): return [tuple(int(x) for x in p.split('>')) for p in s.split()]
def R(k):
    l,r=k.split('->'); f=lambda t:[(ord(x[0])-97,ord(x[1])-97) for x in t.split()]
    return f(l),f(r)
certs=[]; ok=[]
for k,d in by.items():
    bad=[e for e in sorted(d) if d[e]['fibre']>1]
    if not bad: ok.append(k.strip()); continue
    # smallest number of edges first; among equal, a pair with a common single successor if there is one
    r=d[bad[0]]
    if 'cert_T' in r: A=[G(x) for x in r['cert_S']]; N=[G(r['cert_T'])]
    else: A=[G(x) for x in r['hall_A']]; N=[G(x) for x in r['hall_N']]
    certs.append((k.strip(),R(k),bad[0],A,N))
print("rules",len(by),"failing",len(certs),"with scheduler",len(ok))
print("sizes |A|:",sorted(collections.Counter(len(c[3]) for c in certs).items()))
print("edges:",sorted(collections.Counter(c[2] for c in certs).items()))
json.dump({'certs':certs,'ok':ok},open('certs.json','w'))
print(ok)
