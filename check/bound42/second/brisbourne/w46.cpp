// Second family for the bound 42, own encoding. One slot per end label (down-set f1>=f2>=f3>=f4 in a 4x4 box, f_a>=b iff some edge into the point has cap rank>=a and cup rank>=b), plus a tail of four.
// usage: w43 out MISSING(comma list) W RC RA flags ULO UHI ; labels of U before the last missing one (order: sum, then text) are used, later ones free unless ULO=UHI   flags: 1 outgoing ranks 2 plant mode (no counts, u labels free)
#include <bits/stdc++.h>
using namespace std;typedef vector<int> V;const int T=1,F=-1,M=56;int nv=1;long nc=0;FILE*out;string B;
int fr(){return ++nv;}
void cl(const V&c){for(int l:c)if(l==T)return;for(int l:c)if(l!=F){B+=to_string(l);B+=' ';}B+="0\n";nc++;if(B.size()>1<<24){fwrite(B.data(),1,B.size(),out);B.clear();}}
int n,L,occ[M],lt[M][M],r[2][M][M][6],o[2][M][M][6],s3[M][M][M];vector<array<int,4>>S; // r[0]=cup, r[1]=cap
int R(int c,int i,int j,int k){return lt[i][j]==F||k>4?F:k<=1?lt[i][j]:r[c][i][j][k];}int O(int c,int i,int j,int k){return lt[i][j]==F||k>4?F:k<=1?lt[i][j]:o[c][i][j][k];}
int main(int ac,char**av){out=fopen(av[1],"w");set<string> miss;{stringstream q(av[2]);string t;while(getline(q,t,','))miss.insert(t);}int ulo=atoi(av[7]),uhi=atoi(av[8]);auto key=[](const string&t){int z=0;for(char c:t)z+=c-'0';return make_pair(z,t);};pair<int,string> last{-1,""};for(auto&t:miss)last=max(last,key(t));int W=atoi(av[3]),RC=atoi(av[4]),RA=atoi(av[5]),fl=atoi(av[6]);fprintf(out,"p cnf %12d %12ld\n",0,0L);cl({2,-2});B="1 0\n";nc=1;
 for(int a=0;a<5;a++)for(int b=0;b<=a;b++)for(int c=0;c<=b;c++)for(int d=0;d<=c;d++){if(a==4&&d>0)continue;string q;for(int x:{a,b,c,d})q+=char('0'+x);if(!miss.count(q))S.push_back({a,b,c,d});}
 L=S.size();n=L+4;auto inU=[&](int i){return i<L&&S[i][0]<4&&S[i][3]==0;};auto cell=[&](int i,int a,int b){return i<L?S[i][a-1]>=b:false;}; // cap rank a, cup rank b
 for(int i=0;i<L;i++){string nm;for(int x:S[i])nm+=char('0'+x);occ[i]=(!(fl&2)&&inU(i)&&((ulo==uhi&&!miss.count("-"))||key(nm)<last))||S[i][1]==0&&S[i][0]<2?T:fr();}for(int i=L;i<n;i++)occ[i]=T;
 auto caps=[&](int i){int z=0;for(int x:S[i])z+=x>0;return z;};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){lt[i][j]=F;if(i==j||(i>=L&&i>j))continue;if(j>=L){lt[i][j]=occ[i];continue;}if(i>=L)continue;bool p=false;for(int a=1;a<5;a++)for(int b=1;b<5;b++)p|=cell(j,a,b)&&!cell(i,a,b)&&b<=S[i][0]+1&&a<=caps(i)+1;if(p)lt[i][j]=0;}
 for(int i=0;i<L;i++)for(int j=0;j<L;j++)if(lt[i][j]==0)lt[i][j]=(lt[j][i]==F&&occ[i]==T&&occ[j]==T)?T:fr();
 auto ok=[&](int i,int j){return lt[i][j]!=F;};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){if(ok(i,j)){cl({-lt[i][j],occ[i]});cl({-lt[i][j],occ[j]});if(ok(j,i))cl({-lt[i][j],-lt[j][i]});for(int k=0;k<n;k++)if(k!=i&&k!=j&&ok(j,k))cl({-lt[i][j],-lt[j][k],lt[i][k]});}if(i<j)cl({-occ[i],-occ[j],lt[i][j],lt[j][i]});}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int v=fr();s3[i][j][k]=s3[i][k][j]=s3[j][i][k]=s3[j][k][i]=s3[k][i][j]=s3[k][j][i]=v;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j)){int lo[2]={1,1},hi[2]={4,4};if(i<L){lo[0]=lo[1]=9;hi[0]=hi[1]=0;for(int a=1;a<5;a++)for(int b=1;b<5;b++)if((j>=L||cell(j,a,b))&&!cell(i,a,b)&&b<=S[i][0]+1&&a<=caps(i)+1){lo[0]=min(lo[0],b);hi[0]=max(hi[0],b);lo[1]=min(lo[1],a);hi[1]=max(hi[1],a);}}
   // true pair (cap rank a, cup rank b) of the edge i,j: in the label of j, not in that of i, at most one more than the best of i
   for(int c=0;c<2;c++)for(int k=2;k<5;k++){r[c][i][j][k]=k>hi[c]?F:k<=lo[c]?lt[i][j]:fr();o[c][i][j][k]=fl&1?fr():F;}
   for(int c=0;c<2;c++)for(int k=2;k<5;k++){cl({-R(c,i,j,k),R(c,i,j,k-1)});if(fl&1){cl({-O(c,i,j,k),O(c,i,j,k-1)});cl({-R(c,i,j,k),-O(c,i,j,6-k)});}}
   if(j<L)for(int a=1;a<5;a++)cl({-R(1,i,j,a),-R(0,i,j,S[j][a-1]+1)}); // the pair lies in the label of j
   if(i<L)for(int a=1;a<5;a++)if(S[i][a-1])cl({-lt[i][j],R(1,i,j,a+1),R(0,i,j,S[i][a-1]+1)});} // and not in that of i
 for(int j=0;j<L;j++)for(int a=1;a<5;a++){int b=S[j][a-1];if(!b||(a<4&&S[j][a]==b))continue;V z{-occ[j]};for(int i=0;i<L;i++)if(R(1,i,j,a)!=F&&R(0,i,j,b)!=F){int t=fr();cl({-t,R(1,i,j,a)});cl({-t,R(0,i,j,b)});z.push_back(t);}cl(z);}
 auto ok3=[&](int i,int j,int k){return i!=k&&i!=j&&j!=k&&ok(i,j)&&ok(j,k)&&ok(i,k);};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(ok3(i,j,k))for(int c=0;c<2;c++){int t=c?-s3[i][j][k]:s3[i][j][k];for(int q=1;q<5;q++){cl({-t,-R(c,i,j,q),-lt[j][k],R(c,j,k,q+1)});if(q>1){cl({-t,-R(c,i,j,q),-lt[j][k],R(c,i,k,q)});cl({t,-lt[i][j],-lt[j][k],-R(c,i,k,q),R(c,i,j,q)});}
   if(fl&1){cl({-t,-O(c,j,k,q),-lt[i][j],O(c,i,j,q+1)});if(q>1){cl({-t,-O(c,j,k,q),-lt[i][j],O(c,i,k,q)});cl({t,-lt[i][j],-lt[j][k],-O(c,i,k,q),O(c,j,k,q)});}}}}
 static int c4[2][M][M][M],sp[2][M][M]; // four-chain i..j,k ; sp[c][i][k]: a five-chain of colour c spans i,k  (then no four-chain of the other colour does)
 for(int i=0;i<n;i++)for(int k=0;k<n;k++)if(ok(i,k))for(int c=0;c<2;c++)sp[c][i][k]=fr();
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(ok3(i,j,k))for(int c=0;c<2;c++)if(R(c,j,k,3)!=F){int a=c4[c][i][j][k]=fr();cl({-a,R(c,j,k,3)});cl({-a,-sp[1-c][i][k]});}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(ok3(i,j,k))for(int l=0;l<n;l++)if(l!=i&&l!=j&&ok(k,l)&&ok3(i,k,l)&&ok(j,l)){
   int q[4]={s3[i][j][k],s3[i][j][l],s3[i][k][l],s3[j][k][l]};for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)for(int e=b+1;e<4;e++)for(int u:{1,-1})cl({-lt[i][j],-lt[j][k],-lt[k][l],-u*q[a],u*q[b],-u*q[e]});
   for(int c=0;c<2;c++){int u=c?-1:1;if(R(c,k,l,3)!=F)cl({-lt[i][j],-lt[j][k],-lt[k][l],-u*s3[i][j][k],-u*s3[j][k][l],c4[c][i][k][l]});if(c4[c][i][j][k])cl({-c4[c][i][j][k],-lt[k][l],-u*s3[j][k][l],sp[c][i][l]});}}
 cl({s3[L][L+1][L+2]});cl({s3[L+1][L+2][L+3]});for(int i=0;i<L;i++){V z{-occ[i],s3[i][L][L+1]};for(int j=0;j<L;j++)if(ok(i,j))z.push_back(lt[i][j]);cl(z);}
 auto cnt=[&](const V&x,int mx){vector<V> t(x.size()+1,V(mx+2,F));for(auto&y:t)y[0]=T;for(size_t i=0;i<x.size();i++)for(int k=1;k<=mx+1;k++){int v=t[i+1][k]=(k>(int)i+1)?F:fr();if(v==F)continue;cl({-t[i][k],v});cl({-x[i],-t[i][k-1],v});cl({-v,t[i][k],x[i]});cl({-v,t[i][k-1]});}return t.back();};
 if(!(fl&2)){V U,c,a;for(int i=0;i<L;i++)(inU(i)?U:S[i][3]?a:c).push_back(occ[i]);int nu=U.size(),nc_=c.size(),na=a.size();
  // two sided counters: x[k] true exactly when at least k are used
  V u=cnt(U,nu),x=cnt(c,min(nc_,RC)),y=cnt(a,min(na,RA));auto g=[](const V&z,int k){return k<=0?T:k<(int)z.size()?z[k]:F;};
  cl({g(u,ulo)});cl({-g(u,uhi+1)});for(int i=0;i<=nu;i++){cl({-g(u,i),-g(x,RC+1-i)});cl({-g(u,i),-g(y,RA+1-i)});}
  for(int i=ulo;i<=uhi;i++)for(int j=0;j<=nc_;j++)cl({g(u,i+1),g(x,j+1),g(y,W-2*i-j)}); // u<=i and c<=j give a>=W-2i-j
  printf("U slots %d ",nu);}
 fwrite(B.data(),1,B.size(),out);rewind(out);fprintf(out,"p cnf %12d %12ld\n",nv,nc);fclose(out);printf("labels %d vars %d clauses %ld\n",L,nv,nc);
 string mf=string(av[1])+".map";FILE*q=fopen(mf.c_str(),"w");for(int i=0;i<L;i++)fprintf(q,"occ %d %d%d%d%d\n",occ[i],S[i][0],S[i][1],S[i][2],S[i][3]);for(int i=0;i<L;i++)for(int j=0;j<L;j++)if(ok(i,j))fprintf(q,"lt %d %d %d\n",lt[i][j],i,j);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)fprintf(q,"s %d %d %d %d\n",s3[i][j][k],i,j,k);fclose(q);}
