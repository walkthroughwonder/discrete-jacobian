// grow.cpp -- one rule L -> R with |L| = |R|: builds level by level all graphs that contain L (every one arises from a smaller one by
// adding an edge), joins them to their successors and looks for a matching that covers all of them.
// usage: ./grow RULENUMBER EMAX [noloops]      reads rules.txt
#include "graphs.hpp"
#include <chrono>
typedef unsigned __int128 u128;
static u128 h128(const string& s){ uint64_t a=0x9E3779B97F4A7C15ull,b=0xC2B2AE3D27D4EB4Full; for(unsigned char c:s){ a=(a^c)*0x100000001B3ull; a^=a>>29; b=(b+c+1)*0xD6E8FEB86659FD93ull; b^=b>>32; } a^=b<<7; a*=0xff51afd7ed558ccdull; a^=a>>33; return ((u128)a<<64)|b; }
struct H{ size_t operator()(const u128&x)const{return (size_t)(x^(x>>64));} };
// Hopcroft-Karp without recursion
struct HK{ int nS,nT; const vector<int>&st,&ad; vector<int> ms,mt,d; HK(int a,int b,const vector<int>&s,const vector<int>&t):nS(a),nT(b),st(s),ad(t),ms(a,-1),mt(b,-1),d(a){}
  int run(){ int m=0; for(int s=0;s<nS;s++) for(int k=st[s];k<st[s+1];k++) if(mt[ad[k]]<0){ mt[ad[k]]=s; ms[s]=ad[k]; m++; break; }
    vector<int> q,ptr(nS); while(true){ q.clear(); for(int s=0;s<nS;s++){ d[s]=ms[s]<0?0:-1; if(!d[s]) q.push_back(s);} bool f=false; for(size_t i=0;i<q.size();i++){int s=q[i]; for(int k=st[s];k<st[s+1];k++){int u=mt[ad[k]]; if(u<0) f=true; else if(d[u]<0){d[u]=d[s]+1;q.push_back(u);}}} if(!f) break;
      for(int s=0;s<nS;s++) ptr[s]=st[s]; int g=0; for(int r=0;r<nS;r++) if(ms[r]<0){ vector<int> stk{r}; while(!stk.empty()){ int s=stk.back(); if(ptr[s]==st[s+1]){ d[s]=-1; stk.pop_back(); if(!stk.empty()) ptr[stk.back()]++; continue; } int t=ad[ptr[s]],u=mt[t]; if(u<0){ for(int i=stk.size()-1;i>=0;i--){int x=stk[i]; int tt=ad[ptr[x]]; mt[tt]=x; ms[x]=tt;} g++; break; } else if(d[u]==d[s]+1) stk.push_back(u); else ptr[s]++; } }
      if(!g) break; m+=g; } return m; } };
int main(int c,char**v){ int which=atoi(v[1]),Emax=atoi(v[2]); bool nol=c>3; auto rules=enumerateRules(); auto it=rules.begin(); std::advance(it,which); const Rule&r=it->second; printf("%s\n",it->first.c_str()); fflush(stdout);
  Graph L0; for(auto&e:r.L) L0.push_back(e); vector<string> lev{canon(L0)};
  for(int e=r.L.size(); e<=Emax; e++){ auto t0=std::chrono::steady_clock::now();
    if(e>(int)r.L.size()){ std::unordered_map<u128,int,H> seen; vector<string> nx; for(auto&s:lev){ Graph G=decode(s); int V=nverts(G); for(int u=0;u<=V;u++) for(int w=0;w<=(u==V?V+1:V);w++){ if(nol&&u==w) continue; Graph K=G; K.push_back({u,w}); string t=canon(K); if(seen.emplace(h128(t),1).second) nx.push_back(t); } } lev.swap(nx); }
    int nS=lev.size(); std::unordered_map<u128,int,H> id; id.reserve(nS*2); bool closed=true; for(int i=0;i<nS;i++) id.emplace(h128(lev[i]),i); int nT=nS; vector<int> st{0},ad;
    for(int i=0;i<nS;i++){ Graph G=decode(lev[i]); std::set<string> named; vector<int> a; matches(r,G,[&](const int*b){ Graph K=applyRule(r,G,b); std::sort(K.begin(),K.end()); string nm; for(auto&x:K){nm.push_back((char)x.first);nm.push_back((char)x.second);} if(!named.insert(nm).second) return; string t=canon(K); auto q=id.emplace(h128(t),nT); if(q.second) nT++; a.push_back(q.first->second); });
      std::sort(a.begin(),a.end()); a.erase(std::unique(a.begin(),a.end()),a.end()); for(int x:a) ad.push_back(x); st.push_back(ad.size()); }
    HK M(nS,nT,st,ad); int m=M.run(); double dt=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count(); printf("  e=%d graphs with a place %d, successors outside %d, matched %d%s  (%.0f s)\n",e,nS,nT-nS,m,m<nS?"  FAILS":"",dt); fflush(stdout);
    if(m<nS){ vector<vector<int>> back(nT); for(int s=0;s<nS;s++) for(int k=st[s];k<st[s+1];k++) back[ad[k]].push_back(s); size_t best=1e9; vector<int> bA,bN; for(int s0=0;s0<nS;s0++) if(M.ms[s0]<0){ std::set<int> A{s0},N; vector<int> q{s0}; while(!q.empty()&&A.size()<best){ int s=q.back(); q.pop_back(); for(int k=st[s];k<st[s+1];k++) if(N.insert(ad[k]).second){int u=M.mt[ad[k]]; if(u>=0&&A.insert(u).second) q.push_back(u);} } if(q.empty()&&A.size()<best){best=A.size(); bA.assign(A.begin(),A.end()); bN.assign(N.begin(),N.end());} }
      printf("  |A|=%zu |N(A)|=%zu A:",bA.size(),bN.size()); for(int s:bA) printf(" [%s]",show(lev[s]).c_str()); puts(""); return 0; } } puts("  no certificate"); }
