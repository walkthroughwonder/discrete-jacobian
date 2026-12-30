// Theorem 2' of SYMMETRY.md: L plus very many leaves at a set H of places.  g++ -O2 -std=c++17 -o limit limit.cpp; ./limit 4 all < rules > result (4: at most four places)
// A place is a vertex and a kind.  Kind 0 (<): the edge enters the vertex (source leaf), kind 1 (>): the edge leaves it (sink leaf).
#include <bits/stdc++.h>
using namespace std;
typedef vector<pair<int,int>> G;
G parse(const string&s){G g; stringstream t(s); string w; while(t>>w) g.push_back({w[0]-'a',w[1]-'a'}); return g;}
struct Emb{ vector<int> f; };               // f[x] = own vertex, or -(1+place) for an extra leaf; place = 2*v+k
int n; 
void embeds(const G&L, vector<Emb>&out){    // all embeddings of L into L + unlimited leaves everywhere, extra leaves of one place not distinguished
  vector<vector<int>> m(n,vector<int>(n)),d(n,vector<int>(2)); for(auto e:L){m[e.first][e.second]++;d[e.first][1]++;d[e.second][0]++;}
  auto leaf=[&](int x){return d[x][0]+d[x][1]==1;};
  vector<int> order{L[0].first}; if(leaf(order[0])) order[0]=L[0].second; vector<char> in(n); in[order[0]]=1;
  while((int)order.size()<n) for(int v=0;v<n;v++) if(!in[v]){bool a=false; for(int u:order) if(m[u][v]||m[v][u]) a=true; if(a){order.push_back(v);in[v]=1;}}
  vector<int> f(n); vector<char> used(n);
  function<void(int)> rec=[&](int i){
    if(i==n){out.push_back({f});return;}
    int x=order[i];
    for(int y=0;y<n;y++) if(!used[y]){ bool ok=true;
      for(int j=0;j<i&&ok;j++){int u=order[j]; int a=m[x][u],b=m[u][x]; if(!a&&!b) continue; if(f[u]<0) ok=false; else ok=m[y][f[u]]>=a&&m[f[u]][y]>=b;}
      if(ok){used[y]=1;f[x]=y;rec(i+1);used[y]=0;} }
    if(leaf(x)&&i>0){int u=-1,k=0; for(int w=0;w<n;w++){if(m[x][w])u=w,k=0; if(m[w][x])u=w,k=1;} if(f[u]>=0){f[x]=-(1+2*f[u]+k);rec(i+1);}} };
  rec(0);}
bool settle(const G&L,const G&R,int maxH,string&how){
  vector<Emb> E; embeds(L,E); vector<vector<int>> m(n,vector<int>(n)),mr(n,vector<int>(n)); vector<int> dl(n),dr(n);
  for(auto e:L){m[e.first][e.second]++;dl[e.first]++;dl[e.second]++;} for(auto e:R){mr[e.first][e.second]++;dr[e.first]++;dr[e.second]++;}
  int P=2*n; vector<int> own(n,-1);          // own leaf -> its place
  for(auto e:L){ if(dl[e.first]==1) own[e.first]=2*e.second; if(dl[e.second]==1) own[e.second]=2*e.first+1; }
  struct Rec{unsigned used; vector<array<int,3>> t;}; // t: (place, sign, own vertex that must not carry leaves or -1)
  vector<Rec> rs; set<pair<unsigned,vector<array<int,3>>>> seen;
  for(auto&e:E){ auto&f=e.f; unsigned u=0; vector<array<int,3>> t;
    vector<int> usedDeg(n); for(int x=0;x<n;x++) if(f[x]>=0) usedDeg[f[x]]=dl[x];
    for(int x=0;x<n;x++){ if(f[x]<0){u|=1u<<(-f[x]-1); t.push_back({-f[x]-1,-1,-1});} else if(own[f[x]]>=0) t.push_back({own[f[x]],-1,f[x]}); }
    // leaves of Y inside the image
    for(int x=0;x<n;x++) if(dr[x]==1){ int res=f[x]<0?0:dl[f[x]]-usedDeg[f[x]]; if(res) continue; int w=-1,k=0; for(int z=0;z<n;z++){if(mr[x][z])w=z,k=0;if(mr[z][x])w=z,k=1;}
      if(f[w]>=0) t.push_back({2*f[w]+k,1,f[x]>=0?f[x]:-1}); }
    // an own vertex of X outside the image keeps its edges; it is a leaf before and after, except if its neighbour changes, which cannot happen
    sort(t.begin(),t.end()); if(seen.insert({u,t}).second) rs.push_back({u,t}); }
  vector<int> w(P);
  auto test=[&](unsigned H){ for(auto&r:rs) if(!(r.used&~H)){int g=0; for(auto&a:r.t) if(w[a[0]]&&(a[2]<0||!((H>>(2*a[2]))&3))) g+=a[1]*w[a[0]]; if(g<=0) return false;} return true;};
  // sets H by size, weights 1..2
  vector<int> c; function<bool(int,unsigned)> go=[&](int from,unsigned H)->bool{
    if(H&&test(H)){how=""; for(int p:c){how+=(char)('a'+p/2);how+=p%2?'>':'<';if(w[p]>1)how+=to_string(w[p]);how+=' ';} return true;}
    if((int)c.size()==maxH) return false;
    for(int p=from;p<P;p++) for(int x=1;x<=2;x++){ c.push_back(p);w[p]=x; bool r=go(p+1,H|1u<<p); c.pop_back();w[p]=0; if(r) return true;} return false;};
  for(int s=1;s<=maxH;s++){int k=maxH;maxH=s;bool r=go(0,0);maxH=k;if(r)return true;} return false;}
int main(int c,char**v){int maxH=atoi(v[1]); string l; long N=0,ok=0,rv=0;
  while(getline(cin,l)){string r=l.substr(0,l.find('|')); size_t a=r.find("->"); G L=parse(r.substr(0,a)),R=parse(r.substr(a+2)); n=0; for(auto e:L)n=max({n,e.first+1,e.second+1}); N++; string h;
    if(settle(L,R,maxH,h)){ok++; if(c>2)cout<<l<<" # "<<h<<"\n";} else if(settle(R,L,maxH,h)){ok++;rv++; if(c>2)cout<<l<<" # rev "<<h<<"\n";} else cout<<l<<" # no\n"; }
  cerr<<N<<" rules, settled "<<ok<<" ("<<rv<<" by the reverse rule)\n";}
