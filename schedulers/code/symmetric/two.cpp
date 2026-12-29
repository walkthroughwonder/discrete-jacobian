// All rules L -> R without loops, |L|=|R|=K, same vertices, L connected with a symmetry, L with a source leaf AND a sink leaf, R another copy of L.
// Two statements are tested for each rule (and for its reverse):
//  C  counting: x = H + r leaves of one kind at every vertex of some orbits of A; all copies of H in x equivalent under Aut(x);
//     y = H' + the same leaves; then (a) |Aut(y)|>|Aut(x)| or (b) one mark: orbits of Aut(x) on points cannot be matched into orbits of Aut(y).
//  M  mirror: a set Y of vertices invariant under G=<A,sigma> gets tails (kind constant on orbits); H occurs in H+tails only as H;
//     no permutation that fixes Y pointwise and keeps the orbits of G maps H to H'.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> VI; typedef unsigned char u8;
struct G{int n; u8 m[8][8]; G(){memset(this,0,sizeof *this);} bool operator<(const G&o)const{ if(n!=o.n) return n<o.n; return memcmp(m,o.m,sizeof m)<0;} bool operator==(const G&o)const{return n==o.n&&!memcmp(m,o.m,sizeof m);} };
static G act(const G&g,const VI&p){ G h; h.n=g.n; for(int a=0;a<g.n;a++)for(int b=0;b<g.n;b++) h.m[p[a]][p[b]]=g.m[a][b]; return h; }
static G canon(const G&g){ int n=g.n; vector<array<int,3>> inv(n); for(int a=0;a<n;a++){int o=0,i=0,s=0; for(int b=0;b<n;b++){o+=g.m[a][b]; i+=g.m[b][a]; } inv[a]={o,i,0};} auto i0=inv; for(int a=0;a<n;a++){ int s=0; for(int b=0;b<n;b++) s+=g.m[a][b]*g.m[a][b]*(1+i0[b][0]*37+i0[b][1]*101)+7*g.m[b][a]*g.m[b][a]*(3+i0[b][0]*41+i0[b][1]*73); inv[a][2]=s; }
  VI ord(n); iota(ord.begin(),ord.end(),0); sort(ord.begin(),ord.end(),[&](int a,int b){return inv[a]<inv[b];}); G best; bool have=false; VI p(n); vector<char> used(n,0);
  function<void(int)> rec=[&](int i){ if(i==n){ G h=act(g,p); if(!have||h<best){best=h;have=true;} return;} for(int k=0;k<n;k++){int v=ord[k]; if(used[v]||inv[v]!=inv[ord[i]]) continue; used[v]=1; p[v]=i; rec(i+1); used[v]=0;} }; rec(0); return best; }
static vector<VI> autos(const G&g){ int n=g.n; vector<VI> A; VI p(n,-1); vector<char> used(n,0); function<void(int)> rec=[&](int i){ if(i==n){A.push_back(p);return;} for(int w=0;w<n;w++) if(!used[w]){ bool ok=true; for(int j=0;j<i&&ok;j++) ok=g.m[i][j]==g.m[w][p[j]]&&g.m[j][i]==g.m[p[j]][w]; if(!ok) continue; used[w]=1;p[i]=w;rec(i+1);used[w]=0;} }; rec(0); return A; }
static string nm(const G&g){ string s; for(int a=0;a<g.n;a++)for(int b=0;b<g.n;b++){int k=g.m[a][b]; while(k--){ if(!s.empty()) s+=' '; s+=char('a'+a); s+=char('a'+b);} } return s; }
struct X{ int n=0; vector<array<u8,84>> m; void add(){ for(auto&r:m) r[n]=0; m.push_back({}); m.back().fill(0); n++; } };
static X lift(const G&g){ X x; for(int i=0;i<g.n;i++) x.add(); for(int a=0;a<g.n;a++)for(int b=0;b<g.n;b++) x.m[a][b]=g.m[a][b]; return x; }
// order of the automorphism group (as double) and orbits on points, by the skeleton without leaves
static double group(const X&x,VI&orb,int&cnt){ int n=x.n; VI dg(n,0),par(n,-1),dir(n,0); for(int a=0;a<n;a++)for(int b=0;b<n;b++) if(x.m[a][b]){dg[a]+=x.m[a][b];dg[b]+=x.m[a][b];}
  VI sk; for(int a=0;a<n;a++) if(dg[a]==1){ for(int b=0;b<n;b++){ if(x.m[a][b]){par[a]=b;dir[a]=0;} if(x.m[b][a]){par[a]=b;dir[a]=1;} } } else sk.push_back(a);
  int k=sk.size(); vector<array<int,2>> lf(k,{0,0}); VI ix(n,-1); for(int i=0;i<k;i++) ix[sk[i]]=i; double f=1; for(int a=0;a<n;a++) if(dg[a]==1){ int&c=lf[ix[par[a]]][dir[a]]; c++; f*=c; }
  VI uf(k); iota(uf.begin(),uf.end(),0); function<int(int)> fi=[&](int z){return uf[z]==z?z:uf[z]=fi(uf[z]);}; long c=0; VI p(k,-1); vector<char> us(k,0);
  function<void(int)> rec=[&](int i){ if(i==k){c++; for(int j=0;j<k;j++) uf[fi(j)]=fi(p[j]); return;} for(int w=0;w<k;w++) if(!us[w]&&lf[w]==lf[i]&&dg[sk[w]]==dg[sk[i]]){ bool ok=true; for(int j=0;j<i&&ok;j++) ok=x.m[sk[i]][sk[j]]==x.m[sk[w]][sk[p[j]]]&&x.m[sk[j]][sk[i]]==x.m[sk[p[j]]][sk[w]]; if(!ok)continue; us[w]=1;p[i]=w;rec(i+1);us[w]=0;} }; rec(0);
  orb.assign(n,0); map<int,int> id; cnt=0; for(int a=0;a<n;a++){ int key=dg[a]==1?(fi(ix[par[a]])*3+1+dir[a]):fi(ix[a])*3; if(!id.count(key)) id[key]=cnt++; orb[a]=id[key]; } return f*c; }
struct Emb{ int n; VI ord; const G&H; Emb(const G&H):n(H.n),H(H){ VI dg(n,0); for(int a=0;a<n;a++)for(int b=0;b<n;b++){dg[a]+=H.m[a][b];dg[b]+=H.m[a][b];} vector<char> in(n,0); ord.push_back(max_element(dg.begin(),dg.end())-dg.begin()); in[ord[0]]=1;
    while((int)ord.size()<n){ int bw=-1,bs=-1; for(int w=0;w<n;w++) if(!in[w]){int s=0; for(int o:ord) s+=(H.m[w][o]>0)+(H.m[o][w]>0); if(s&&s*100+dg[w]>bs){bs=s*100+dg[w];bw=w;}} ord.push_back(bw);in[bw]=1; } }
  double count(const X&x,double lim)const{ double c=0; int f[8]; vector<VI> nb(x.n); for(int a=0;a<x.n;a++)for(int b=0;b<x.n;b++) if(x.m[a][b]){nb[a].push_back(b);nb[b].push_back(a);} for(auto&v:nb){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());} vector<char> u(x.n,0); VI pa(n,-1); for(int i=1;i<n;i++) for(int j=0;j<i;j++) if(H.m[ord[i]][ord[j]]||H.m[ord[j]][ord[i]]) pa[i]=j;
    function<void(int)> rec=[&](int i){ if(c>lim) return; if(i==n){c++;return;} int w=ord[i]; auto tryy=[&](int y){ if(u[y]) return; for(int j=0;j<i;j++){int o=ord[j]; if(x.m[y][f[o]]<H.m[w][o]||x.m[f[o]][y]<H.m[o][w]) return;} u[y]=1;f[w]=y;rec(i+1);u[y]=0; }; if(i==0) for(int y=0;y<x.n;y++) tryy(y); else for(int y:nb[f[ord[pa[i]]]]) tryy(y); }; rec(0); return c; } };
static bool unmatched(const VI&o0,int c0,const VI&o1,int c1){ vector<set<int>> adj(c0); for(size_t i=0;i<o0.size();i++) adj[o0[i]].insert(o1[i]); VI mt(c1,-1); int m=0; function<bool(int,vector<char>&)> aug=[&](int a,vector<char>&vis)->bool{ for(int v:adj[a]) if(!vis[v]){vis[v]=1; if(mt[v]<0||aug(mt[v],vis)){mt[v]=a;return true;}} return false; }; for(int a=0;a<c0;a++){vector<char> vis(c1,0); if(aug(a,vis)) m++;} return m<c0; }
int main(int argc,char**argv){ int K=atoi(argv[1]); int part=argc>2?atoi(argv[2]):0,parts=argc>3?atoi(argv[3]):1; int maxsum=argc>4?atoi(argv[4]):12;
  vector<vector<G>> gr(K+1); { G g; g.n=2; g.m[0][1]=1; gr[1].push_back(canon(g)); }
  for(int e=2;e<=K;e++){ set<G> S; for(auto&g:gr[e-1]){ int n=g.n; for(int a=0;a<=n;a++)for(int b=0;b<=n;b++) if(a!=b&&n<8){ G h=g; if(a==n||b==n) h.n=n+1; if(h.n>8) continue; h.m[a][b]++; S.insert(canon(h)); } } gr[e].assign(S.begin(),S.end()); fprintf(stderr,"%d edges: %zu connected graphs\n",e,gr[e].size()); }
  long rules=0; map<string,long> st; long idx=0;
  for(auto&H:gr[K]){ int n=H.n; VI in(n,0),out(n,0); for(int a=0;a<n;a++)for(int b=0;b<n;b++){out[a]+=H.m[a][b];in[b]+=H.m[a][b];} bool so=false,si=false; for(int a=0;a<n;a++){ so|=out[a]==1&&in[a]==0; si|=in[a]==1&&out[a]==0; } if(!so||!si) continue;
    auto A=autos(H); if(A.size()==1) continue; if(idx++%parts!=part) continue; Emb em(H);
    VI orb(n,-1); int no=0; for(int v=0;v<n;v++) if(orb[v]<0){ for(auto&g:A) orb[g[v]]=no; no++; } VI sz(no,0); for(int v=0;v<n;v++) sz[orb[v]]++;
    // pictures, valid ones cached with their data
    struct Pic{ VI c; X e; double ax; VI ox; int cx; string d; }; vector<Pic> pics; vector<pair<array<int,3>,VI>> T; { VI c(2*no,0); function<void(int,int,int,int)> gen=[&](int i,int t,int used,int mx){ if(i==2*no){T.push_back({{used,mx,t},c});return;} for(int k=0;k<=6;k++){ int nt=t+k*sz[i/2]; if(nt>maxsum) break; if(used+(k>0)>2) break; if(used+(k>0)==2&&max(mx,k)>3) break; c[i]=k;gen(i+1,nt,used+(k>0),max(mx,k)); } c[i]=0; }; gen(0,0,0,0); } sort(T.begin(),T.end()); size_t tp=0;
    auto more=[&]()->bool{ while(tp<T.size()){ auto&c=T[tp++].second; Pic P; P.c=c; P.e=lift(H); double fx=1; for(int o=0;o<2*no;o++) if(c[o]){ for(int v=0;v<n;v++) if(orb[v]==o/2){ for(int j=0;j<c[o];j++){ int t=P.e.n; P.e.add(); if(o&1) P.e.m[v][t]=1; else P.e.m[t][v]=1; fx*=j+1; } P.d+=char('a'+v); P.d+=(o&1)?'>':'<'; P.d+=to_string(c[o]); P.d+=' '; } }
        P.ax=group(P.e,P.ox,P.cx); double want=P.ax/fx; if(em.count(P.e,want)!=want) continue; pics.push_back(P); return true; } return false; };
    auto ctest=[&](const Pic&P,const G&R)->string{ X y=P.e; for(int a=0;a<n;a++)for(int b=0;b<n;b++) y.m[a][b]=R.m[a][b]; VI oy; int cy; double ay=group(y,oy,cy); if(ay>P.ax) return "count"; if(unmatched(P.ox,P.cx,oy,cy)) return "one mark"; return ""; };
    map<VI,bool> cache; auto uniq=[&](const VI&kind){ auto it=cache.find(kind); if(it!=cache.end()) return it->second; X t=lift(H); for(int a=0;a<n;a++) if(kind[a]){ int cur=a; for(int i=0;i<K+1;i++){ int nx=t.n; t.add(); bool inn=kind[a]==1?true:kind[a]==2?false:kind[a]==3?i%2==0:i%2==1; if(inn) t.m[nx][cur]=1; else t.m[cur][nx]=1; cur=nx; } }
      return cache[kind]=(em.count(t,(double)A.size())==(double)A.size()); };
    // positions
    map<G,VI> S; { VI p(n); iota(p.begin(),p.end(),0); do { G h=act(H,p); if(!S.count(h)) S[h]=p; } while(next_permutation(p.begin(),p.end())); }
    auto rep=[&](const G&h){ G b=h; for(auto&p:A){ G q=act(h,p); if(q<b) b=q;} return b; };
    map<G,string> res; vector<pair<G,VI>> R; for(auto&s:S){ if(s.first==H) continue; if(rep(s.first)==s.first){R.push_back(s);res[s.first]="";} } rules+=R.size();
    auto inv=[&](const VI&p){VI q(n); for(int i=0;i<n;i++) q[p[i]]=i; return q;}; auto settle=[&](const G&h,const VI&sg,const string&w){ if(res[h].empty()) res[h]=w; };
    // stage 1: pictures with at most one orbit and at most 2 leaves; stage 2: mirror; stage 3: all other pictures
    size_t left=R.size(); auto stage=[&](function<bool(const pair<array<int,3>,VI>&)> okp){ for(size_t i=0;left;i++){ if(i>=pics.size()){ if(tp>=T.size()||!okp(T[tp])) break; if(!more()) break; i=pics.size()-1; } for(auto&r:R) if(res[r.first].empty()){ string w=ctest(pics[i],r.first); if(!w.empty()){ res[r.first]="C "+(pics[i].d.empty()?string("none "):pics[i].d)+w; left--; } } } };
    auto rev=[&](){ for(auto&r:R) if(res[r.first].empty()){ G q=rep(act(H,inv(r.second))); auto it=res.find(q); if(it!=res.end()&&!it->second.empty()&&it->second.substr(0,3)!="rev"){ res[r.first]="rev "+it->second; left--; } } };
    stage([&](const pair<array<int,3>,VI>&t){return t.first[0]<=1&&t.first[1]<=2;}); 
    for(auto&r:R) if(res[r.first].empty()){ const G&Hr=r.first; VI o(n); iota(o.begin(),o.end(),0); function<int(int)> f=[&](int x){return o[x]==x?x:o[x]=f(o[x]);}; for(auto&p:A) for(int a=0;a<n;a++) o[f(a)]=f(p[a]); for(int a=0;a<n;a++) o[f(a)]=f(r.second[a]); VI rp; for(int a=0;a<n;a++) if(f(a)==a) rp.push_back(a); int k=rp.size(); long tot=1; for(int j=0;j<k;j++) tot*=5;
      string how; for(long z=1;z<tot&&how.empty();z++){ VI kind(n); map<int,int> kr; long y=z; for(int j=0;j<k;j++){kr[rp[j]]=y%5;y/=5;} for(int a=0;a<n;a++) kind[a]=kr[f(a)];
        VI p(n,-1); vector<char> us(n,0); function<bool(int)> rec=[&](int a){ if(a==n) return true; for(int b=0;b<n;b++) if(!us[b]&&f(b)==f(a)&&(!kind[a]||a==b)){ p[a]=b; bool ok=true; for(int d=0;d<=a&&ok;d++) ok=H.m[a][d]==Hr.m[b][p[d]]&&H.m[d][a]==Hr.m[p[d]][b]; if(ok){ us[b]=1; if(rec(a+1)) return true; us[b]=0; } } return false; };
        if(rec(0)) continue; if(uniq(kind)) for(int a=0;a<n;a++) how+=".<>zZ"[kind[a]]; }
      if(!how.empty()){ res[r.first]="M "+how; left--; } }
    for(auto&r:R) if(res[r.first].empty()){ map<G,int> lev; map<G,VI> tau; vector<G> q{H}; VI id(n); iota(id.begin(),id.end(),0); lev[H]=0; tau[H]=id; int g=0; for(size_t i=0;i<q.size();i++){ G u=q[i]; VI t=tau[u]; for(auto&a:A){ VI w(n); for(int z=0;z<n;z++) w[z]=t[a[r.second[z]]]; G h=act(H,w); auto it=lev.find(h); if(it==lev.end()){ lev[h]=lev[u]+1; tau[h]=w; q.push_back(h);} else g=__gcd(g,abs(lev[u]+1-it->second)); } if(g==1) break; } if(g>=2){ res[r.first]="G period "+to_string(g); left--; } }
    rev(); if(left){ stage([&](const pair<array<int,3>,VI>&t){return true;}); rev(); }
    string LN=nm(H); for(auto&r:R){ string w=res[r.first]; string cl=w.empty()?"NONE":w.substr(0,3)=="rev"?(w[4]=='M'?"M":w[4]=='G'?"G":w.find("count")!=string::npos?"C count":"C mark"):w[0]=='M'?"M":w[0]=='G'?"G":w.find("count")!=string::npos?"C count":"C mark"; st[cl]++; printf("%s -> %s | loops 0 vertices %d aut %zu | %s\n",LN.c_str(),nm(r.first).c_str(),n,A.size(),w.empty()?"NONE":w.c_str()); }
  }
  fprintf(stderr,"K=%d symmetric rules with both kinds of leaves: %ld",K,rules); for(auto&s:st) fprintf(stderr," | %s %ld",s.first.c_str(),s.second); fprintf(stderr,"\n"); }
