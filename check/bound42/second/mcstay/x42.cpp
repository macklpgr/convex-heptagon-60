// Own encoding of the second family of "at most 42 points" (from the text of the argument). Not made from term44.cpp.
// X: ordered points, no 6-cap, no 6-cup, no convex heptagon, no point ending both a 5-cap and a 5-cup; last point y starts a 5-cup y q0 q1 q2 q3.
// name of a point = its label: down-set of pairs (cap edges a, cup edges b) of edges into it, f[a] = largest b.  50 labels + 4 tail points.
// usage: x42 OUT W ulo uhi RC RA out(0/1) [units: +abcd / -abcd ...] [plant FILE]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
using namespace std; typedef vector<int> V; const int T=1,F=-1,N=54,L=50; int nv=1; long nc=0; FILE*out;
int nw(){return ++nv;}
void add(const V&c){for(int x:c)if(x==T)return;for(int x:c)if(x!=F)fprintf(out,"%d ",x);fputs("0\n",out);nc++;}
int f[L][4],occ[N],P[N][N],g[N][N][N],R[2][N][N][6],Q[2][N][N][6]; // R[0] cup in, R[1] cap in; Q out
int rk(int c,int i,int j,int k){return P[i][j]==F||k>4?F:k<=1?P[i][j]:R[c][i][j][k];}
int ro(int c,int i,int j,int k){return P[i][j]==F||k>4?F:k<=1?P[i][j]:Q[c][i][j][k];}
void atleast(V x,int k){ // sequential counter, s[j] true only if at least j among the first i
  if(k<=0)return;V s(k+1,F);s[0]=T;for(int l:x){V t(k+1,F);t[0]=T;for(int j=1;j<=k;j++){t[j]=nw();add({-t[j],s[j],l});add({-t[j],s[j],s[j-1]});}s=t;}add({s[k]});}
void atmost(V x,int k){for(int&l:x)l=-l;atleast(x,(int)x.size()-k);}
int main(int ac,char**av){out=fopen(av[1],"w");int W=atoi(av[2]),ulo=atoi(av[3]),uhi=atoi(av[4]),RC=atoi(av[5]),RA=atoi(av[6]),wo=atoi(av[7]);fprintf(out,"%-60s\n1 0\n","p cnf 0 0");nc=1;
  int m=0;for(int a=0;a<=4;a++)for(int b=0;b<=a;b++)for(int c=0;c<=b;c++)for(int d=0;d<=c;d++)if(!(a==4&&d>0)){f[m][0]=a;f[m][1]=b;f[m][2]=c;f[m][3]=d;m++;} if(m!=L)return 9;
  for(int i=0;i<N;i++)occ[i]=i<L?nw():T;
  for(int i=0;i<N;i++)for(int j=0;j<N;j++){P[i][j]=F;for(int c=0;c<2;c++)for(int k=0;k<6;k++)R[c][i][j][k]=Q[c][i][j][k]=F;if(i==j||(i>=L&&j<=i))continue;
    int lo[2]={9,9},hi[2]={0,0};
    if(j>=L){P[i][j]=occ[i];lo[0]=lo[1]=1;int col=4,cu=4;if(i<L){cu=min(4,f[i][0]+1);col=0;for(int a=0;a<4;a++)col+=f[i][a]>0;col=min(4,col+1);}hi[0]=cu;hi[1]=col;}
    else{int col=1;for(int a=0;a<4;a++)col+=f[i][a]>0;for(int a=1;a<=min(4,col);a++)for(int b=1;b<=min(4,f[i][0]+1);b++)if(b<=f[j][a-1]&&b>f[i][a-1]){lo[0]=min(lo[0],b);hi[0]=max(hi[0],b);lo[1]=min(lo[1],a);hi[1]=max(hi[1],a);}
      if(!hi[0])continue;P[i][j]=nw();}
    for(int c=0;c<2;c++)for(int k=2;k<=4;k++)R[c][i][j][k]=k>hi[c]?F:k<=lo[c]?P[i][j]:nw();
    if(wo)for(int c=0;c<2;c++)for(int k=2;k<=4;k++)Q[c][i][j][k]=nw();}
  // order: strict and total on the occupied labels
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j){if(P[i][j]!=F&&j<L){add({-P[i][j],occ[i]});add({-P[i][j],occ[j]});}
      if(i<j&&j<L){add({-occ[i],-occ[j],P[i][j],P[j][i]});add({-P[i][j],-P[j][i]});}
      if(P[i][j]!=F)for(int k=0;k<N;k++)if(k!=i&&k!=j&&P[j][k]!=F)add({-P[i][j],-P[j][k],P[i][k]});}
  // thresholds, and the pair of edge i,j is in the label of j but not in the label of i
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(P[i][j]!=F){for(int c=0;c<2;c++)for(int k=2;k<=4;k++){add({-rk(c,i,j,k),rk(c,i,j,k-1)});if(wo){add({-ro(c,i,j,k),ro(c,i,j,k-1)});}}
      if(wo)for(int c=0;c<2;c++)for(int k=2;k<=4;k++)add({-rk(c,i,j,k),-ro(c,i,j,6-k)}); // in + out <= 5 edges
      if(j<L)for(int a=1;a<=4;a++)add({-rk(1,i,j,a),-rk(0,i,j,f[j][a-1]+1)});
      if(i<L)for(int a=1;a<=4;a++)if(f[i][a-1])add({-P[i][j],rk(1,i,j,a+1),rk(0,i,j,f[i][a-1]+1)});}
  // every corner of an occupied label comes from an edge
  for(int j=0;j<L;j++)for(int a=1;a<=4;a++){int b=f[j][a-1];if(!b||(a<4&&f[j][a]==b))continue;V w={-occ[j]};for(int i=0;i<L;i++)if(rk(1,i,j,a)!=F&&rk(0,i,j,b)!=F){int x=nw();add({-x,rk(1,i,j,a)});add({-x,rk(0,i,j,b)});w.push_back(x);}add(w);}
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){int x=nw();g[i][j][k]=g[i][k][j]=g[j][i][k]=g[j][k][i]=g[k][i][j]=g[k][j][i]=x;}
  static int H[2][N][N],C4[2][N][N][N],C5[2][N][N][N]; // H[c][i][k]: a chain of four points of colour c from i to k
  auto ok=[&](int i,int j,int k){return i!=j&&j!=k&&i!=k&&P[i][j]!=F&&P[j][k]!=F&&P[i][k]!=F;};
  for(int c=0;c<2;c++)for(int i=0;i<N;i++)for(int k=0;k<N;k++)H[c][i][k]=P[i][k]!=F?nw():F;
  for(int c=0;c<2;c++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<N;k++){bool o=ok(i,j,k);
    int a=C4[c][i][j][k]=o&&rk(c,j,k,3)!=F?nw():F,b=C5[c][i][j][k]=o&&rk(c,j,k,4)!=F?nw():F;if(a!=F){add({-a,H[c][i][k]});add({-a,rk(c,j,k,3)});}if(b!=F){add({-b,-H[1-c][i][k]});add({-b,rk(c,j,k,4)});}}
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<N;k++)if(ok(i,j,k)){int A=-P[i][j],B=-P[j][k],s=g[i][j][k];
    for(int c=0;c<2;c++){int y=c?s:-s,o=1-c; // y false: the triple has colour c
      for(int r=1;r<=4;r++){add({y,-rk(c,i,j,r),B,rk(c,j,k,r+1)});if(r>1){add({y,-rk(c,i,j,r),B,rk(c,i,k,r)});add({y,A,B,-rk(o,i,k,r),rk(o,i,j,r)});}
        if(wo){add({y,-ro(c,j,k,r),A,ro(c,i,j,r+1)});if(r>1){add({y,-ro(c,j,k,r),A,ro(c,i,k,r)});add({y,A,B,-ro(o,i,k,r),ro(o,j,k,r)});}}}}
    for(int l=0;l<N;l++)if(l!=i&&l!=j&&l!=k&&P[k][l]!=F&&P[j][l]!=F&&P[i][l]!=F){int D=-P[k][l],q[4]={s,g[i][j][l],g[i][k][l],g[j][k][l]};
      for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)for(int e=b+1;e<4;e++){add({A,B,D,-q[a],q[b],-q[e]});add({A,B,D,q[a],-q[b],q[e]});}
      for(int c=0;c<2;c++){int y=c?s:-s,z=c?q[3]:-q[3];if(rk(c,k,l,3)!=F)add({A,B,D,y,z,C4[c][i][k][l]});if(C4[c][i][j][k]!=F&&rk(c,k,l,4)!=F)add({-C4[c][i][j][k],D,z,C5[c][i][k][l]});}}}
  // tail: y = last occupied label
  add({g[50][51][52]});add({g[51][52][53]});for(int i=0;i<L;i++){V w={-occ[i],g[i][50][51]};for(int j=0;j<L;j++)if(j!=i)w.push_back(P[i][j]);add(w);}
  // counts
  V C,A,U,all;for(int i=0;i<L;i++){bool c=f[i][3]==0,a=f[i][0]<4;if(c)C.push_back(occ[i]);if(a)A.push_back(occ[i]);if(a&&c)U.push_back(occ[i]);}
  V wt=C;wt.insert(wt.end(),A.begin(),A.end());if(W)atleast(wt,W);if(RC<99)atmost(C,RC);if(RA<99)atmost(A,RA);if(uhi<20)atmost(U,uhi);if(ulo)atleast(U,ulo);
  auto lab=[&](const char*s){for(int i=0;i<L;i++)if(f[i][0]==s[0]-'0'&&f[i][1]==s[1]-'0'&&f[i][2]==s[2]-'0'&&f[i][3]==s[3]-'0')return i;exit(8);};
  for(int i=8;i<ac;i++)if(!strcmp(av[i],"plant")){FILE*q=fopen(av[++i],"r");int n;fscanf(q,"%d",&n);V id(n);char b[9];for(int k=0;k<n;k++){fscanf(q,"%8s",b);id[k]=b[0]=='q'?L+b[1]-'0':lab(b);}
      vector<char> u(N,0);for(int x:id)u[x]=1;for(int k=0;k<L;k++)add({u[k]?occ[k]:-occ[k]});for(int a=0;a<n;a++)for(int c=a+1;c<n;c++){add({P[id[a]][id[c]]});for(int d=c+1;d<n;d++){int s;fscanf(q,"%d",&s);add({s?g[id[a]][id[c]][id[d]]:-g[id[a]][id[c]][id[d]]});}}}
    else{int l=lab(av[i]+1);add({av[i][0]=='+'?occ[l]:-occ[l]});}
  rewind(out);char b[80];snprintf(b,80,"p cnf %d %ld",nv,nc);fprintf(out,"%-60s",b);fclose(out);fprintf(stderr,"vars %d clauses %ld\n",nv,nc);}
