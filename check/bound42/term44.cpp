// The second family: a set with last point y that begins a five-cup, and no point that ends both a five-cup and a five-cap.
//
//   term44 4 4 7 20 OUTPUT.cnf CUP SIG2 NOBOTH W w U u0 u1 RC 23 RA 25 [YP]
//
// Longest chains of 4 edges, no heptagon, at least 20 used diagrams. CUP: the four points after y form a cup with it.
// NOBOTH: only the 50 diagrams of points that do not end chains of both signs. W w: the weight is at least w. U u0 u1: the number
// of used small diagrams. RC 23, RA 25: the two bounds of the lemma. YP: no small diagram is the last one, for the weight 47.
// The last four names are t1,...,t4. The program also writes OUTPUT.cnf.map with the meaning of the variables.
//
// The clauses (T1) to (T9) are explained in Section "The second family: one side" of the paper "Every 60 points contain a convex heptagon".
// The points are named by their diagrams (in this file: states). The idea is from a description by Jiho Lee, erdos-szekeres-lean,
// ETV7SAT20261113, after Michael Schroeder. No code was taken from there.
// The diagram of a point v is the set of the pairs (edges of a longest cap, edges of a longest cup) that end with an edge uv,
// closed downward. Column a holds the cup heights 1..f_a. Two points never have the same diagram: for u<v the pair of the edge
// uv lies in the diagram of v and not in that of u.
// g(x,y,z) true means that the three points turn positively in their order (a cup).
// SIG0: no four-sign rule, SIG1: only for four names whose order is forced, SIG2: always.
// PLANT FILE writes no formula. It reads a set of points, given by the signs of its triples, sets all variables as the paper says
// and counts the clauses that are false. This is a test of the program. No such file is in this folder.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <string>
#include <map>
#include <algorithm>
using namespace std; typedef vector<int> V;
static const int T=1,F=-1; int nv=1; long nc=0,bad=0; FILE*out; bool plant=false; vector<char> val(2,1); map<string,long> tally,badt; string tag;
bool ev(int l){return l>0?val[l]:!val[-l];}
int fresh(bool v){val.push_back(v);return ++nv;}
void add(const V&c){static int b[4096];int m=0;for(int x:c){if(x==T)return;if(x!=F)b[m++]=x;}nc++;tally[tag]++;
  if(plant){for(int i=0;i<m;i++)if(ev(b[i]))return;bad++;badt[tag]++;return;}
  static char s[60000];char*p=s;for(int i=0;i<m;i++)p+=sprintf(p,"%d ",b[i]);strcpy(p,"0\n");fputs(s,out);}
int CA,CB,G,N,S,L,E=4,COL=-1; const int RM=4; vector<V> st; const int MX=60; int P[MX][MX],mxu[MX][MX],mxa[MX][MX],mnu[MX][MX],mna[MX][MX],occ[MX]; int cuv[MX][MX][8],cav[MX][MX][8],g[MX][MX][MX],own[MX];
bool fe(int x,int y){return P[x][y]!=F;}
int cu(int x,int y,int k){if(P[x][y]==F||k>mxu[x][y])return F;return k<=mnu[x][y]?P[x][y]:cuv[x][y][k];}
int ca(int x,int y,int k){if(P[x][y]==F||k>mxa[x][y])return F;return k<=mna[x][y]?P[x][y]:cav[x][y][k];}
int n=0; vector<vector<V>> sg; vector<V> I,D; // plant: signs, ranks
int ch[2][8][MX][MX][MX],pol[4][MX][MX];
bool chain(int c,int m,int x,int y,int z){if(m==3)return sg[x][y][z]==!c;for(int w=x+1;w<y;w++)if(sg[w][y][z]==!c&&chain(c,m-1,x,w,y))return true;return false;}
void atmost(const V&L,int m){tag="count"; /* (T9) */ int k=L.size();if(m>=k)return;vector<V> c(k,V(m+1,F));int cnt=0;for(int i=0;i<k;i++){cnt+=ev(L[i]);for(int j=1;j<=m;j++)c[i][j]=j>i+1?F:fresh(cnt>=j);
    if(m)add({-L[i],c[i][1]});else add({-L[i]});if(i)for(int j=1;j<=m;j++){add({-c[i-1][j],c[i][j]});if(j<m)add({-L[i],-c[i-1][j],c[i][j+1]});}if(i&&m)add({-L[i],-c[i-1][m]});}}
bool nob=false;int yk=0,ww=0,rc=99,ra=99,ulo=0,uhi=99;
int main(int ac,char**av){CA=atoi(av[1]);CB=atoi(av[2]);G=atoi(av[3]);N=atoi(av[4]);int sig=0;V rows;const char*pf=0;
  if(CA+1>=G||CB+1>=G){fprintf(stderr,"chains of G points must be excluded by CA, CB\n");return 6;}
  for(int i=6;i<ac;i++){string s=av[i];if(s=="SIG0")sig=0;else if(s=="SIG1")sig=1;else if(s=="SIG2")sig=2;else if(s=="NOBOTH")nob=true;else if(s=="YU")yk=1;else if(s=="YP")yk=2;else if(s=="W")ww=atoi(av[++i]);else if(s=="RC")rc=atoi(av[++i]);else if(s=="RA")ra=atoi(av[++i]);else if(s=="U"){ulo=atoi(av[++i]);uhi=atoi(av[++i]);}else if(s=="CUP")COL=0;else if(s=="CAP")COL=1;else if(s=="ROWS"){for(int j=1;j<=4;j++)rows.push_back(atoi(av[i+j]));i+=4;}else if(s=="PLANT"){plant=true;pf=av[++i];}else{fprintf(stderr,"unknown %s\n",av[i]);return 2;}}
  if(!plant){out=fopen(av[5],"w");static char big[1<<24];setvbuf(out,big,_IOFBF,1<<24);fprintf(out,"p cnf %12d %12ld\n1 0\n",0,0L);nc=1;}
  V f(CA,0);while(true){st.push_back(f);int i=CA-1;while(i>=0&&f[i]==(i?f[i-1]:CB))f[i--]=0;if(i<0)break;f[i]++;}
  sort(st.begin(),st.end(),[](const V&a,const V&b){int x=0,y=0;for(int t:a)x+=t;for(int t:b)y+=t;return x!=y?x<y:a<b;});if(nob){vector<V> k;for(auto&f:st)if(!(f[0]==CB&&f[CA-1]))k.push_back(f);st=k;}L=st.size();S=L+E;fill(own,own+MX,-1);if(COL<0)return 8;
  if(S>MX)return 7;
  if(plant){FILE*q=fopen(pf,"r");static char s[40000];if(!q||fscanf(q,"%d %39999s",&n,s)!=2)return 3;sg.assign(n,vector<V>(n,V(n,0)));int t=0;for(int k=0;k<n;k++)for(int j=0;j<k;j++)for(int i=0;i<j;i++)sg[i][j][k]=s[t++]=='+';
    I.assign(n,V(n,1));D=I;for(int y=0;y<n;y++)for(int x=0;x<y;x++)for(int w=0;w<x;w++){if(sg[w][x][y])I[x][y]=max(I[x][y],I[w][x]+1);else D[x][y]=max(D[x][y],D[w][x]+1);}
    if(n!=N+E)return 9;for(int y=n-E;y<n;y++){own[L+y-n+E]=y;for(int x=0;x<y;x++)if(D[x][y]>RM||I[x][y]>RM)return 10;}
    for(int y=0;y<n-E;y++){V h(CA,0);for(int x=0;x<y;x++){if(D[x][y]>CA||I[x][y]>CB){fprintf(stderr,"chain too long\n");return 4;}for(int a=0;a<D[x][y];a++)h[a]=max(h[a],I[x][y]);}
      int s0=find(st.begin(),st.end(),h)-st.begin();if(s0>=L||own[s0]>=0){fprintf(stderr,"state clash\n");return 5;}own[s0]=y;}}
  for(int s=0;s<L;s++)occ[s]=fresh(own[s]>=0);for(int s=L;s<S;s++)occ[s]=T;
  tag="order"; // (T1)
  for(int s=0;s<S;s++)for(int t=0;t<S;t++)if(s>=L||t>=L){P[s][t]=(t>=L&&s<t)?(s<L?occ[s]:T):F;if(P[s][t]==F)continue;mxu[s][t]=mxa[s][t]=RM;mnu[s][t]=mna[s][t]=1;bool v=own[s]>=0;
    for(int k=2;k<=RM;k++){cuv[s][t][k]=fresh(v&&plant&&I[own[s]][own[t]]>=k);cav[s][t][k]=fresh(v&&plant&&D[own[s]][own[t]]>=k);add({-cuv[s][t][k],P[s][t]});add({-cav[s][t][k],P[s][t]});}}
  for(int s=0;s<L;s++)for(int t=0;t<L;t++){P[s][t]=F;if(s==t)continue;int cs=0;for(int a=0;a<CA;a++)cs+=st[s][a]>0;int us=st[s][0];int MU=0,MA=0,mu=99,ma=99;
    for(int a=1;a<=min(CA,cs+1);a++)for(int b=1;b<=min(CB,us+1);b++)if(b<=st[t][a-1]&&b>st[s][a-1]){MU=max(MU,b);MA=max(MA,a);mu=min(mu,b);ma=min(ma,a);}
    if(!MU)continue;bool v=own[s]>=0&&own[t]>=0&&own[s]<own[t];P[s][t]=fresh(v);mxu[s][t]=MU;mxa[s][t]=MA;mnu[s][t]=mu;mna[s][t]=ma;
    for(int k=mu+1;k<=MU;k++)cuv[s][t][k]=fresh(v&&I[own[s]][own[t]]>=k);for(int k=ma+1;k<=MA;k++)cav[s][t][k]=fresh(v&&D[own[s]][own[t]]>=k);}
  for(int s=0;s<S;s++)for(int t=0;t<S;t++)if(s!=t){if(fe(s,t)){add({-P[s][t],occ[s]});add({-P[s][t],occ[t]});}if(s<t&&t<L){add({-P[s][t],-P[t][s]});add({-occ[s],-occ[t],P[s][t],P[t][s]});}
    if(fe(s,t))for(int r=0;r<S;r++)if(r!=s&&r!=t&&fe(t,r))add({-P[s][t],-P[t][r],P[s][r]});}
  tag="labels"; // (T2): the pair of the edge st lies in the diagram of t and not in that of s
  for(int s=0;s<S;s++)for(int t=0;t<S;t++)if(s!=t&&fe(s,t)){for(int k=2;k<=mxu[s][t];k++)add({-cu(s,t,k),cu(s,t,k-1)});for(int k=2;k<=mxa[s][t];k++)add({-ca(s,t,k),ca(s,t,k-1)});
    if(t<L)for(int a=1;a<=CA;a++){add({-ca(s,t,a),-cu(s,t,st[t][a-1]+1)});if(st[s][a-1])add({-P[s][t],ca(s,t,a+1),cu(s,t,st[s][a-1]+1)});}}
  tag="corner"; // (T3): every maximal cell of the diagram of t is the pair of some edge into t. Then (T4)
  for(int t=1;t<L;t++)for(int a=1;a<=CA;a++){int b=st[t][a-1];if(!b||(a<CA&&st[t][a]==b))continue;V c={-occ[t]};for(int s=0;s<L;s++)if(s!=t&&ca(s,t,a)!=F&&cu(s,t,b)!=F){int x=fresh(ev(ca(s,t,a))&&ev(cu(s,t,b)));add({-x,ca(s,t,a)});add({-x,cu(s,t,b)});c.push_back(x);}add(c);}
  add({occ[0]});for(int s=0;s<L;s++){int q=0;for(int a:st[s])q+=a;if(q==1&&N>=2)add({occ[s]});}
  tag="growth"; // (T5)
  auto fo=[&](int x,int y,int z){return fe(x,y)&&fe(y,z)&&fe(x,z);};
  for(int x=0;x<S;x++)for(int y=x+1;y<S;y++)for(int z=y+1;z<S;z++){int p[3]={x,y,z};bool any=false;do any|=fo(p[0],p[1],p[2]);while(next_permutation(p,p+3));int l=0;if(any){bool v=false;if(own[x]>=0&&own[y]>=0&&own[z]>=0){int o[3]={own[x],own[y],own[z]};sort(o,o+3);v=sg[o[0]][o[1]][o[2]];}l=fresh(v);}
    g[x][y][z]=g[x][z][y]=g[y][x][z]=g[y][z][x]=g[z][x][y]=g[z][y][x]=l;}
  vector<array<int,3>> tr;
  for(int x=0;x<S;x++)for(int y=0;y<S;y++)if(x!=y&&fe(x,y))for(int z=0;z<S;z++)if(z!=x&&z!=y&&fo(x,y,z)){tr.push_back({x,y,z});int q=g[x][y][z];
    for(int k=1;k<=RM;k++)if(cu(x,y,k)!=F)add({-q,-cu(x,y,k),-P[y][z],cu(y,z,k+1)});for(int k=1;k<=RM;k++)if(ca(x,y,k)!=F)add({q,-ca(x,y,k),-P[y][z],ca(y,z,k+1)});
    if(sig){for(int k=2;k<=RM;k++){add({-q,-cu(x,y,k),-P[y][z],cu(x,z,k)});add({q,-cu(x,z,k),-P[x][y],-P[y][z],cu(x,y,k)});}for(int k=2;k<=RM;k++){add({q,-ca(x,y,k),-P[y][z],ca(x,z,k)});add({-q,-ca(x,z,k),-P[x][y],-P[y][z],ca(x,y,k)});}}}
  tag="polygon"; // (T7): a cap of a points and a cup of b points with common ends, a+b=G+2. Such a cup makes pol true and such a cap makes it false
  vector<pair<int,int>> pr;for(int a=3;a<=RM+1;a++){int b=G+2-a;if(b>=3&&b<=RM+1)pr.push_back({a,b});}
  int top[2]={0,0};for(auto&q:pr){top[0]=max(top[0],q.second);top[1]=max(top[1],q.first);}
  auto rk=[&](int c,int y,int z,int k){return c?ca(y,z,k):cu(y,z,k);};
  for(int c=0;c<2;c++)for(int m=4;m<=top[c];m++)for(auto&q:tr){int x=q[0],y=q[1],z=q[2];if(rk(c,y,z,m-1)==F)continue;bool v=own[x]>=0&&own[y]>=0&&own[z]>=0&&own[x]<own[y]&&own[y]<own[z]&&chain(c,m,own[x],own[y],own[z]);ch[c][m][x][y][z]=fresh(v);}
  auto CH=[&](int c,int m,int x,int y,int z){int l=ch[c][m][x][y][z];return l?l:F;};
  for(size_t i=0;i<pr.size();i++)for(int s=0;s<S;s++)for(int t=0;t<S;t++)if(s!=t&&fe(s,t)){bool v=false;if(plant&&own[s]>=0&&own[t]>=0)for(int y=own[s]+1;y<own[t];y++)v|=chain(0,pr[i].second,own[s],y,own[t]);pol[i][s][t]=fresh(v);}
  for(auto&q:tr){int x=q[0],y=q[1],z=q[2],e=g[x][y][z];for(int c=0;c<2;c++){int o=c?e:-e;for(int m=4;m<=top[c];m++)if(CH(c,m,x,y,z)!=F)add({-CH(c,m,x,y,z),rk(c,y,z,m-1)});
      for(size_t i=0;i<pr.size();i++){int m=c?pr[i].first:pr[i].second,p=c?-pol[i][x][z]:pol[i][x][z];if(m==3)add({-P[x][y],-P[y][z],o,p});else if(CH(c,m,x,y,z)!=F)add({-CH(c,m,x,y,z),p});}
      for(int w=0;w<S;w++)if(w!=x&&w!=y&&w!=z&&fe(z,w)&&fe(y,w)&&fe(x,w)){int o2=c?g[y][z][w]:-g[y][z][w];if(top[c]>=4&&rk(c,z,w,3)!=F)add({-P[x][y],-P[y][z],-P[z][w],o,o2,CH(c,4,x,z,w)});
        for(int m=4;m<top[c];m++)if(CH(c,m,x,y,z)!=F&&rk(c,z,w,m)!=F)add({-CH(c,m,x,y,z),-P[z][w],o2,CH(c,m+1,x,z,w)});}}}
  if(sig){tag="fourpoint"; /* (T6) */ for(auto&q:tr){int x=q[0],y=q[1],z=q[2];for(int w=0;w<S;w++)if(w!=x&&w!=y&&w!=z&&fe(z,w)&&fe(y,w)&&fe(x,w)){if(sig==1&&(fe(y,x)||fe(z,x)||fe(z,y)||fe(w,x)||fe(w,y)||fe(w,z)))continue;
      int a[4]={g[x][y][z],g[x][y][w],g[x][z][w],g[y][z][w]};for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=j+1;k<4;k++){add({-P[x][y],-P[y][z],-P[z][w],-a[i],a[j],-a[k]});add({-P[x][y],-P[y][z],-P[z][w],a[i],-a[j],a[k]});}}}}
  tag="tail"; /* (T8) */ {int q=L;auto lit=[&](int l){return COL?-l:l;};add({lit(g[q][q+1][q+2])});add({lit(g[q+1][q+2][q+3])});
    for(int s=0;s<L;s++){V c={-occ[s],lit(g[s][q][q+1])};for(int t=0;t<L;t++)if(t!=s&&fe(s,t))c.push_back(P[s][t]);add(c);}}
  V hole,all,A,B,C,E;for(int s=0;s<L;s++){hole.push_back(-occ[s]);all.push_back(occ[s]);(st[s][0]<CB?A:E).push_back(occ[s]);(st[s][CA-1]?B:C).push_back(occ[s]);}
  if(yk)for(int s=0;s<L;s++)if((yk==1)!=(st[s][0]<CB&&!st[s][CA-1])){V c={-occ[s]};for(int t=0;t<L;t++)if(t!=s&&fe(s,t))c.push_back(P[s][t]);add(c);}
  {V w,u,nu;for(int s=0;s<L;s++){bool a=st[s][0]<CB,c=!st[s][CA-1];if(a)w.push_back(-occ[s]);if(c)w.push_back(-occ[s]);if(a&&c){u.push_back(occ[s]);nu.push_back(-occ[s]);}}
    if(ww)atmost(w,(int)w.size()-ww);if(rc<99)atmost(C,rc);if(ra<99)atmost(A,ra);if(uhi<99)atmost(u,uhi);if(ulo)atmost(nu,(int)nu.size()-ulo);}
  atmost(hole,L-N);if(rows.size()){atmost(A,rows[0]);atmost(B,rows[1]);atmost(C,rows[2]);atmost(E,rows[3]);atmost(all,N);}
  printf("states %d N %d vars %d clauses %ld |",S,N,nv,nc);for(auto&t:tally)printf(" %s:%ld",t.first.c_str(),t.second);if(plant){printf(" | VIOLATED %ld",bad);for(auto&t:badt)printf(" %s:%ld",t.first.c_str(),t.second);}puts("");
  if(!plant){fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12ld\n",nv,nc);fclose(out);
    string mf=string(av[5])+".map";FILE*q=fopen(mf.c_str(),"w");for(int s=0;s<L;s++){fprintf(q,"occ %d %d",occ[s],s);for(int a:st[s])fprintf(q," %d",a);fputs("\n",q);}
    for(int s=0;s<L;s++)for(int t=0;t<L;t++)if(s!=t&&fe(s,t))fprintf(q,"P %d %d %d\n",P[s][t],s,t);for(int x=0;x<S;x++)for(int y=x+1;y<S;y++)for(int z=y+1;z<S;z++)if(g[x][y][z])fprintf(q,"g %d %d %d %d\n",g[x][y][z],x,y,z);fclose(q);}}
