// Rules L -> R with |L| = |R|, the same vertices and L connected; loops are allowed.  Input: one rule per line, for example  ab ac aa -> ab ac bb
// Closed system for m = 1, 2, ...: all connected graphs with |L|+m edges (loops allowed) that contain L.  Every step stays among the graphs with |L|+m edges.
// A reversible scheduler would map these finitely many graphs to different successors: test by maximum matching.  If it fails, the program prints a set of
// graphs with fewer successors than members.
#include <bits/stdc++.h>
extern "C" void canon_lab(int N,const unsigned char*adj,int*lab,int*ptn);
using namespace std; typedef unsigned char u8; const int MX=13;
struct St{ int n; u8 m[MX][MX]; };
static string canon(const St&s){ int n=s.n,L=1; for(int a=0;a<n;a++)for(int b=0;b<n;b++) if(a!=b){ if(s.m[a][b]>1) L=max(L,2); if(s.m[a][b]>3) L=max(L,3);} int N=n*L; static u8 g[64*64]; static int lab[64],ptn[64]; memset(g,0,N*N);
  for(int l=0;l<L;l++) for(int a=0;a<n;a++){ for(int b=0;b<n;b++) if(a!=b&&(s.m[a][b]>>l&1)) g[(l*n+a)*N+l*n+b]=1; if(l+1<L){ g[(l*n+a)*N+(l+1)*n+a]=1; g[((l+1)*n+a)*N+l*n+a]=1;} }
  static array<int,5> key[64]; for(int l=0;l<L;l++) for(int a=0;a<n;a++){ int o=0,i=0; for(int b=0;b<n;b++) if(b!=a){o+=s.m[a][b];i+=s.m[b][a];} key[l*n+a]={l,s.m[a][a],o,i,l*n+a}; } sort(key,key+N); for(int i=0;i<N;i++){ lab[i]=key[i][4]; ptn[i]=(i+1<N&&key[i][0]==key[i+1][0]&&key[i][1]==key[i+1][1]&&key[i][2]==key[i+1][2]&&key[i][3]==key[i+1][3])?1:0; }
  canon_lab(N,g,lab,ptn); string r(1+n*n,0); r[0]=n; for(int a=0;a<n;a++)for(int b=0;b<n;b++) r[1+a*n+b]=s.m[lab[a]][lab[b]]; return r; }
static St dec(const string&r){ St s; memset(&s,0,sizeof s); s.n=r[0]; for(int a=0;a<s.n;a++)for(int b=0;b<s.n;b++) s.m[a][b]=r[1+a*s.n+b]; return s; }
int main(int argc,char**argv){ string line; int M=atoi(argv[1]); bool loops=argc>2?atoi(argv[2]):1; long cap=argc>3?atol(argv[3]):3000000;
  while(getline(cin,line)){ istringstream is(line.substr(0,line.find('|'))); string w; vector<string> E[2]; int sd=0; while(is>>w){ if(w=="->"){sd=1;continue;} E[sd].push_back(w);} map<char,int> id; for(auto&e:E[0]) for(char c:e) if(!id.count(c)){int k=id.size();id[c]=k;}
    St H,R; memset(&H,0,sizeof H); memset(&R,0,sizeof R); H.n=R.n=id.size(); for(auto&e:E[0]) H.m[id[e[0]]][id[e[1]]]++; for(auto&e:E[1]) R.m[id[e[0]]][id[e[1]]]++; int n=H.n; int d[MX][MX]; for(int a=0;a<n;a++)for(int b=0;b<n;b++) d[a][b]=(int)R.m[a][b]-(int)H.m[a][b];
    vector<int> ord; { vector<int> dg(n,0); for(int a=0;a<n;a++)for(int b=0;b<n;b++){dg[a]+=H.m[a][b];dg[b]+=H.m[a][b];} vector<char> in(n,0); ord.push_back(max_element(dg.begin(),dg.end())-dg.begin()); in[ord[0]]=1; while((int)ord.size()<n){ int bw=-1,bs=-1; for(int z=0;z<n;z++) if(!in[z]){int s=0; for(int o:ord) s+=(H.m[z][o]>0)+(H.m[o][z]>0); if(s&&s*100+dg[z]>bs){bs=s*100+dg[z];bw=z;}} ord.push_back(bw);in[bw]=1; } }
    vector<string> cur{canon(H)}; printf("%s:",line.substr(0,line.find('|')).c_str()); bool done=false;
    for(int m=1;m<=M&&!done;m++){ unordered_set<string> S; for(auto&r:cur){ St s=dec(r); int k=s.n; for(int a=0;a<=k;a++)for(int b=0;b<=k;b++){ if(a==k&&b==k) continue; if(a==b&&!loops) continue; St t=s; if(a==k||b==k){ if(k+1>=MX) continue; t.n=k+1; } t.m[a][b]++; S.insert(canon(t)); } if((long)S.size()>cap) break; }
      if((long)S.size()>cap){ printf(" m=%d more than %ld graphs, stopped",m,cap); break; }
      vector<string> v(S.begin(),S.end()); sort(v.begin(),v.end()); unordered_map<string,int> ix; for(size_t i=0;i<v.size();i++) ix[v[i]]=i; vector<vector<int>> adj(v.size()); unordered_map<string,int> rx; 
      for(size_t i=0;i<v.size();i++){ St s=dec(v[i]); int k=s.n; int f[MX]; bool u[MX]={0}; std::set<string> sc; std::set<vector<int>> seen;
        function<void(int)> rec=[&](int j){ if(j==n){ St t=s; bool ok=true; for(int a=0;a<n;a++)for(int b=0;b<n;b++) if(d[a][b]) t.m[f[a]][f[b]]+=d[a][b]; vector<int> key; for(int a=0;a<k;a++)for(int b=0;b<k;b++) if(t.m[a][b]!=s.m[a][b]){key.push_back(a*k+b);key.push_back(t.m[a][b]);} if(!seen.insert(key).second) return; sc.insert(canon(t)); return; } int z=ord[j]; for(int y=0;y<k;y++) if(!u[y]&&s.m[y][y]>=H.m[z][z]){ bool ok=true; for(int q=0;q<j&&ok;q++){int o=ord[q]; ok=s.m[y][f[o]]>=H.m[z][o]&&s.m[f[o]][y]>=H.m[o][z];} if(!ok) continue; u[y]=1;f[z]=y;rec(j+1);u[y]=0; } }; rec(0);
        for(auto&c:sc){ auto it=rx.find(c); if(it==rx.end()) it=rx.insert({c,(int)rx.size()}).first; adj[i].push_back(it->second); } }
      // Hopcroft-Karp
      int N=v.size(); vector<int> ml(N,-1),mr(rx.size(),-1),di(N); int mt=0; while(true){ queue<int> q; for(int i=0;i<N;i++){ if(ml[i]<0){di[i]=0;q.push(i);} else di[i]=INT_MAX; } bool f=false; while(!q.empty()){int a=q.front();q.pop(); for(int b:adj[a]){int c=mr[b]; if(c<0) f=true; else if(di[c]==INT_MAX){di[c]=di[a]+1;q.push(c);} } } if(!f) break; function<bool(int)> dfs=[&](int a)->bool{ for(int b:adj[a]){int c=mr[b]; if(c<0||(di[c]==di[a]+1&&dfs(c))){ml[a]=b;mr[b]=a;return true;}} di[a]=INT_MAX; return false; }; for(int i=0;i<N;i++) if(ml[i]<0&&dfs(i)) mt++; }
      printf(" m=%d: %d graphs, matched %d;",m,N,mt); fflush(stdout);
      if(mt<N){ done=true; // violating set: reachable from an unmatched graph by alternating paths; smallest one
        size_t bs=SIZE_MAX; vector<int> best; for(int i=0;i<N;i++) if(ml[i]<0){ std::set<int> A{i}; vector<int> q{i}; for(size_t z=0;z<q.size()&&q.size()<bs;z++) for(int b:adj[q[z]]) if(A.insert(mr[b]).second) q.push_back(mr[b]); if(q.size()<bs){bs=q.size();best=q;} }
        printf(" VIOLATION with %zu graphs:",best.size()); for(size_t z=0;z<best.size()&&z<40;z++){ St s=dec(v[best[z]]); string t; for(int a=0;a<s.n;a++)for(int b=0;b<s.n;b++) for(int c=0;c<s.m[a][b];c++){ t+=char('a'+a); t+=char('a'+b); t+=' '; } printf(" [%s]",t.c_str()); } }
      cur=v; }
    puts(""); fflush(stdout); } }
