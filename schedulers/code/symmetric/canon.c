#include "nauty.h"
#include "nautinv.h"
static DEFAULTOPTIONS_DIGRAPH(opt); static statsblk stats_;
/* adjacency N x N (0/1), initial lab/ptn given; returns the canonical labelling in lab */
void canon_lab(int N,const unsigned char*adj,int*lab,int*ptn){ static graph g[64],cg[64]; static int orbs[64]; int a,b; EMPTYGRAPH(g,1,N); for(a=0;a<N;a++)for(b=0;b<N;b++) if(adj[a*N+b]) ADDONEARC(g,a,b,1); opt.getcanon=TRUE; opt.defaultptn=FALSE; densenauty(g,lab,ptn,orbs,&opt,&stats_,1,N,cg); }
