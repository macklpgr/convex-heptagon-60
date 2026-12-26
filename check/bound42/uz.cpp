// The first family: U points that end no five-chain, and Z other points that begin none. No six-cup, six-cap or convex heptagon.
//
//   uz 17 17 OUTPUT.cnf SIG0 TOT 34 EXACT
//
// The names 0 to 19 are for the first side, by the diagram of the point, and 20 to 39 for the second side, by its diagram in the
// reversed order. A diagram is written with three digits here. The paper adds a fourth digit 0.
// TOT n: at least n points in all. EXACT: exactly U and Z points, otherwise at least.
// Ranks: rk[q][c][i][j][k] says that a longest cup (c=0) or cap (c=1) that ends (q=0) or begins (q=1) with the edge ij has at least
// k edges. The program also writes OUTPUT.cnf.map with the meaning of the variables.
//
// The clauses (U1) to (U5) are explained in Section "The first family: two sides" of the paper "Every 60 points contain a convex heptagon".
// SIG0: no four-sign rule, SIG2: always.
// PLANT FILE SIDES writes no formula. It reads a set of points, given by the signs of its triples, sets all variables as the paper says
// and counts the clauses that are false. This is a test of the program. No such file is in this folder.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <string>
#include <map>
#include <algorithm>
using namespace std; typedef vector<int> V; static const int T=1,F=-1,M=40,R=4;
int nv=1; long nc=0,bad=0; FILE*out; bool plant=false; vector<char> val(2,1); map<string,long> tally,badt; string tag;
bool ev(int l){return l>0?val[l]:!val[-l];}
int fresh(bool v){val.push_back(v);return ++nv;}
void add(const V&c){int b[256],m=0;for(int x:c){if(x==T)return;if(x!=F)b[m++]=x;}nc++;tally[tag]++;
  if(plant){for(int i=0;i<m;i++)if(ev(b[i]))return;bad++;badt[tag]++;return;}
  char s[4000];char*p=s;for(int i=0;i<m;i++)p+=sprintf(p,"%d ",b[i]);strcpy(p,"0\n");fputs(s,out);}
void atleast(const V&L,int k){int n=L.size();if(k<=0)return;if(k>n){add({});return;}V d(k+1,F);d[0]=T;int cnt=0;
  for(int i=1;i<=n;i++){cnt+=ev(L[i-1]);V e(k+1,F);e[0]=T;for(int j=max(1,k-(n-i));j<=min(i,k);j++){e[j]=fresh(cnt>=j);add({-e[j],d[j],L[i-1]});add({-e[j],d[j],d[j-1]});}d=e;}add({d[k]});}
vector<V> st; int occ[M],P[M][M],g[M][M][M],rk[2][2][M][M][R+2],ch[2][6][M][M][M],pol[2][M][M]; // rk[side 0 left 1 right][0 cup 1 cap]
bool feU(int s,int t){int cs=0;for(int x:st[s])cs+=x>0;for(int a=1;a<=min(3,cs+1);a++)for(int b=1;b<=min(3,st[s][0]+1);b++)if(b<=st[t][a-1]&&b>st[s][a-1])return true;return false;}
int main(int ac,char**av){int U=atoi(av[1]),Z=atoi(av[2]),sig=0,tot=0;bool ex=false;const char*pf=0;int own[M];fill(own,own+M,-1);int n=0;vector<vector<V>> sg;V split;
  for(int i=4;i<ac;i++){string s=av[i];if(s=="SIG0")sig=0;else if(s=="SIG2")sig=2;else if(s=="EXACT")ex=true;else if(s=="TOT")tot=atoi(av[++i]);else if(s=="PLANT"){plant=true;pf=av[++i];for(const char*c=av[++i];*c;c++)split.push_back(*c=='Z');}else return 2;}
  if(!plant){out=fopen(av[3],"w");static char big[1<<24];setvbuf(out,big,_IOFBF,1<<24);fprintf(out,"p cnf %12d %12ld\n1 0\n",0,0L);nc=1;}
  for(int a=0;a<=3;a++)for(int b=0;b<=a;b++)for(int c=0;c<=b;c++)st.push_back({a,b,c});sort(st.begin(),st.end(),[](const V&a,const V&b){int x=a[0]+a[1]+a[2],y=b[0]+b[1]+b[2];return x!=y?x<y:a<b;});
  vector<vector<V>> r[2];for(int q=0;q<2;q++)r[q].assign(2,vector<V>());
  if(plant){FILE*q=fopen(pf,"r");static char s[40000];if(!q||fscanf(q,"%d %39999s",&n,s)!=2)return 3;sg.assign(n,vector<V>(n,V(n,0)));int t=0;for(int k=0;k<n;k++)for(int j=0;j<k;j++)for(int i=0;i<j;i++)sg[i][j][k]=s[t++]=='+';
    for(int q2=0;q2<2;q2++)for(int c=0;c<2;c++)r[q2][c].assign(n,V(n,1));
    for(int y=0;y<n;y++)for(int x=0;x<y;x++)for(int w=0;w<x;w++){int c=sg[w][x][y]?0:1;r[0][c][x][y]=max(r[0][c][x][y],r[0][c][w][x]+1);}
    for(int x=n-1;x>=0;x--)for(int y=n-1;y>x;y--)for(int z=y+1;z<n;z++){int c=sg[x][y][z]?0:1;r[1][c][x][y]=max(r[1][c][x][y],r[1][c][y][z]+1);}
    for(int p=0;p<n;p++){V h(3,0);int q2=split[p];for(int o=0;o<n;o++)if(o!=p&&(q2?o>p:o<p)){int i=q2?p:o,j=q2?o:p,a=r[q2][1][i][j],b=r[q2][0][i][j];if(a>3||b>3){fprintf(stderr,"point %d not in its class\n",p);return 4;}for(int x=0;x<a;x++)h[x]=max(h[x],b);}
      int l=find(st.begin(),st.end(),h)-st.begin()+20*q2;if(own[l]>=0){fprintf(stderr,"label clash\n");return 5;}own[l]=p;}}
  auto O=[&](int i){return own[i]>=0;};auto lab=[&](int i)->V&{return st[i%20];};
  for(int i=0;i<M;i++)occ[i]=fresh(O(i));
  tag="order"; // (U1)
  for(int i=0;i<M;i++)for(int j=0;j<M;j++){P[i][j]=F;if(i==j)continue;bool ok=true;if(i<20&&j<20)ok=feU(i,j);if(i>=20&&j>=20)ok=feU(j-20,i-20);if(j<20&&j==0)ok=false;if(i==20)ok=false; // the empty diagram: first point, or last point on the second side
    if(ok)P[i][j]=fresh(O(i)&&O(j)&&own[i]<own[j]);}
  for(int i=0;i<M;i++)for(int j=0;j<M;j++)if(i!=j){if(P[i][j]!=F){add({-P[i][j],occ[i]});add({-P[i][j],occ[j]});}if(i<j){add({-P[i][j],-P[j][i]});add({-occ[i],-occ[j],P[i][j],P[j][i]});}
    if(P[i][j]!=F)for(int k=0;k<M;k++)if(k!=i&&k!=j&&P[j][k]!=F)add({-P[i][j],-P[j][k],P[i][k]});}
  tag="ranks";
  for(int q=0;q<2;q++)for(int c=0;c<2;c++)for(int i=0;i<M;i++)for(int j=0;j<M;j++){int*x=rk[q][c][i][j];for(int k=0;k<R+2;k++)x[k]=F;if(P[i][j]==F)continue;x[1]=P[i][j];int e=q?i:j;int top=R;if(q==0&&j<20)top=3;if(q==1&&i>=20)top=3;(void)e;
      for(int k=2;k<=top;k++){x[k]=fresh(O(i)&&O(j)&&own[i]<own[j]&&r[q][c][own[i]][own[j]]>=k);add({-x[k],x[k-1]});}}
  for(int q=0;q<2;q++)for(int l=20*q;l<20*q+20;l++){V&s=lab(l); // l has its name on side q
    for(int o=0;o<M;o++)if(o!=l){ // (U2): the pair of an edge of l on side q lies in the diagram
      int i=q?l:o,j=q?o:l;if(P[i][j]!=F)for(int a=1;a<=3;a++)add({-rk[q][1][i][j][a],-rk[q][0][i][j][s[a-1]+1]});
      int i2=q?o:l,j2=q?l:o;if(P[i2][j2]!=F)for(int a=1;a<=3;a++)if(s[a-1])add({-P[i2][j2],rk[q][1][i2][j2][a+1],rk[q][0][i2][j2][s[a-1]+1]});} // an edge on the other side extends every cell
    tag="corner";for(int a=1;a<=3;a++){int b=s[a-1];if(!b||(a<3&&s[a]==b))continue;V c={-occ[l]};for(int o=0;o<M;o++)if(o!=l){int i=q?l:o,j=q?o:l;int p1=rk[q][1][i][j][a],p2=rk[q][0][i][j][b];if(p1==F||p2==F)continue;int x=fresh(ev(p1)&&ev(p2));add({-x,p1});add({-x,p2});c.push_back(x);}add(c);}tag="ranks";}
  tag="growth"; /* (U3) */ vector<array<int,3>> tr;
  for(int x=0;x<M;x++)for(int y=x+1;y<M;y++)for(int z=y+1;z<M;z++){bool v=false;if(O(x)&&O(y)&&O(z)){int o[3]={own[x],own[y],own[z]};sort(o,o+3);v=sg[o[0]][o[1]][o[2]];}g[x][y][z]=g[x][z][y]=g[y][x][z]=g[y][z][x]=g[z][x][y]=g[z][y][x]=fresh(v);}
  for(int x=0;x<M;x++)for(int y=0;y<M;y++)if(x!=y&&P[x][y]!=F)for(int z=0;z<M;z++)if(z!=x&&z!=y&&P[y][z]!=F&&P[x][z]!=F){tr.push_back({x,y,z});
    for(int c=0;c<2;c++){int o=c?g[x][y][z]:-g[x][y][z];for(int k=1;k<=R;k++){if(rk[0][c][x][y][k]!=F)add({o,-rk[0][c][x][y][k],-P[y][z],rk[0][c][y][z][k+1]});if(rk[1][c][y][z][k]!=F)add({o,-rk[1][c][y][z][k],-P[x][y],rk[1][c][x][y][k+1]});
        if(rk[0][c][x][y][k]!=F&&rk[1][c][y][z][5-k]!=F)add({o,-rk[0][c][x][y][k],-rk[1][c][y][z][5-k]});}
      if(sig)for(int k=2;k<=R;k++){ // only with the four-sign rule
        add({o,-rk[0][c][x][y][k],-P[y][z],rk[0][c][x][z][k]});add({o,-rk[1][c][y][z][k],-P[x][y],rk[1][c][x][z][k]});
        add({-o,-rk[0][c][x][z][k],-P[x][y],-P[y][z],rk[0][c][x][y][k]});add({-o,-rk[1][c][x][z][k],-P[x][y],-P[y][z],rk[1][c][y][z][k]});}}}
  tag="polygon"; // (U4): no five-cup and four-cap, and no four-cup and five-cap, with common ends. pol[0][s][t] is true if there is such a five-cup and false if there is
                 // such a four-cap. pol[1][s][t] is true if there is such a four-cup and false if there is such a five-cap
  auto chain=[&](int c,int m,int x,int y,int z){auto self=[&](auto&f,int m2,int y2,int z2)->bool{if(m2==3)return sg[x][y2][z2]==!c;for(int w=x+1;w<y2;w++)if(sg[w][y2][z2]==!c&&f(f,m2-1,w,y2))return true;return false;};return self(self,m,y,z);};
  for(auto&q:tr)for(int c=0;c<2;c++){int x=q[0],y=q[1],z=q[2];bool on=O(x)&&O(y)&&O(z)&&own[x]<own[y]&&own[y]<own[z];ch[c][4][x][y][z]=rk[0][c][y][z][3]==F||rk[1][c][x][y][1]==F?F:fresh(on&&chain(c,4,own[x],own[y],own[z]));}
  for(int i=0;i<2;i++)for(int s=0;s<M;s++)for(int t=0;t<M;t++){pol[i][s][t]=F;if(s!=t&&P[s][t]!=F){bool v=false;if(O(s)&&O(t))for(int y=own[s]+1;y<own[t];y++)v|=chain(0,i?4:5,own[s],y,own[t]);pol[i][s][t]=fresh(v);}}
  for(auto&q:tr){int x=q[0],y=q[1],z=q[2];for(int c=0;c<2;c++){int o=c?g[x][y][z]:-g[x][y][z],h=ch[c][4][x][y][z];if(h!=F){add({-h,rk[0][c][y][z][3]});add({-h,c?-pol[0][x][z]:pol[1][x][z]});}
      for(int w=0;w<M;w++)if(w!=x&&w!=y&&w!=z&&P[z][w]!=F&&P[y][w]!=F&&P[x][w]!=F){int o2=c?g[y][z][w]:-g[y][z][w];if(ch[c][4][x][z][w]!=F||rk[0][c][z][w][3]==F)add({-P[x][y],-P[y][z],-P[z][w],o,o2,ch[c][4][x][z][w]});
        if(h!=F)add({-h,-P[z][w],o2,rk[0][c][z][w][4]==F?F:(c?-pol[1][x][w]:pol[0][x][w])});}}}
  if(sig){tag="fourpoint";for(auto&q:tr){int x=q[0],y=q[1],z=q[2];for(int w=0;w<M;w++)if(w!=x&&w!=y&&w!=z&&P[z][w]!=F&&P[y][w]!=F&&P[x][w]!=F){int a[4]={g[x][y][z],g[x][y][w],g[x][z][w],g[y][z][w]};
      for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=j+1;k<4;k++){add({-P[x][y],-P[y][z],-P[z][w],-a[i],a[j],-a[k]});add({-P[x][y],-P[y][z],-P[z][w],a[i],-a[j],a[k]});}}}}
  tag="count"; /* (U5) */ V u,z,all;for(int i=0;i<M;i++){(i<20?u:z).push_back(occ[i]);all.push_back(occ[i]);}atleast(u,U);atleast(z,Z);atleast(all,tot);if(ex){V a,b;for(int x:u)a.push_back(-x);for(int x:z)b.push_back(-x);atleast(a,20-U);atleast(b,20-Z);}
  printf("U %d Z %d TOT %d vars %d clauses %ld |",U,Z,tot,nv,nc);for(auto&t:tally)printf(" %s:%ld",t.first.c_str(),t.second);if(plant){printf(" | VIOLATED %ld",bad);for(auto&t:badt)printf(" %s:%ld",t.first.c_str(),t.second);}puts("");
  if(!plant){fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12ld\n",nv,nc);fclose(out);string mf=string(av[3])+".map";FILE*q=fopen(mf.c_str(),"w");for(int i=0;i<M;i++)fprintf(q,"occ %d %d %d%d%d\n",occ[i],i,lab(i)[0],lab(i)[1],lab(i)[2]);
    for(int i=0;i<M;i++)for(int j=0;j<M;j++)if(P[i][j]!=F)fprintf(q,"P %d %d %d\n",P[i][j],i,j);for(int x=0;x<M;x++)for(int y=x+1;y<M;y++)for(int w=y+1;w<M;w++)fprintf(q,"g %d %d %d %d\n",g[x][y][w],x,y,w);fclose(q);}}
