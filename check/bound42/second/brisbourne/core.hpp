// Own encoding of the facts used for the pairs of lists of labels. Slots with an order that allows ties.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; const int T=1,F=-1,MX=64;
struct Enc{int n,nv=1;long nc=0;string B;FILE*out;int lt[MX][MX],s3[MX][MX][MX],I[2][MX][MX][7],O[2][MX][MX][7],pn[2][MX][7][6];int cap_[2]={5,4};
 int fr(){return ++nv;}
 void cl(V c){for(int l:c)if(l==T)return;for(int l:c)if(l!=F){B+=to_string(l);B+=' ';}B+="0\n";nc++;if(B.size()>1<<24){fwrite(B.data(),1,B.size(),out);B.clear();}}
 Enc(int N,const char*f):n(N){out=fopen(f,"w");fprintf(out,"p cnf %12d %12ld\n",0,0L);B="1 0\n";nc=1;for(auto&r:lt)for(int&x:r)x=0;}
 void before(int i,int j){lt[i][j]=T;}
 bool ok(int i,int j){return lt[i][j]!=F;} int sg(int i,int j,int k){return s3[i][j][k];}
 bool tie(int i,int j){return lt[i][j]!=T&&lt[j][i]!=T;}
 int rk(int d,int c,int i,int j,int k){if(!ok(i,j)||k>cap_[c])return F;if(k<=1)return lt[i][j];return (d?O:I)[c][i][j][k];}
 int up(int c,int i,int j,int k){return rk(0,c,i,j,k);} int dn(int c,int i,int j,int k){return rk(1,c,i,j,k);}
 void differ(int i,int j){cl({lt[i][j],lt[j][i]});}
 void build(){for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(lt[i][k]==T&&lt[k][j]==T)lt[i][j]=T;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){if(i==j)lt[i][j]=F;else if(lt[i][j]!=T)lt[i][j]=lt[j][i]==T?F:fr();}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){if(i<j)cl({-lt[i][j],-lt[j][i]});if(ok(i,j))for(int k=0;k<n;k++)if(k!=i&&k!=j)cl({-lt[i][j],lt[i][k],lt[k][j]});}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int v=fr();s3[i][j][k]=s3[i][k][j]=s3[j][i][k]=s3[j][k][i]=s3[k][i][j]=s3[k][j][i]=v;}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j))for(int c=0;c<2;c++)for(int d=0;d<2;d++){for(int k=2;k<=cap_[c];k++)(d?O:I)[c][i][j][k]=fr();for(int k=2;k<=cap_[c];k++)cl({-rk(d,c,i,j,k),rk(d,c,i,j,k-1)});}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j)){for(int c=0;c<2;c++)for(int k=2;k<=cap_[c];k++)cl({-up(c,i,j,k),-dn(c,i,j,cap_[c]+2-k)});
   for(int k=0;k<n;k++)if(k!=i&&ok(j,k)&&ok(i,k))for(int c=0;c<2;c++){int t=c?-sg(i,j,k):sg(i,j,k);for(int r=1;r<=cap_[c];r++){cl({-t,-up(c,i,j,r),-lt[j][k],up(c,j,k,r+1)});cl({-t,-dn(c,j,k,r),-lt[i][j],dn(c,i,j,r+1)});if(r>1){cl({-t,-up(c,i,j,r),-lt[j][k],up(c,i,k,r)});cl({-t,-dn(c,j,k,r),-lt[i][j],dn(c,i,k,r)});cl({t,-lt[i][j],-lt[j][k],-up(c,i,k,r),up(c,i,j,r)});cl({t,-lt[i][j],-lt[j][k],-dn(c,i,k,r),dn(c,j,k,r)});}}}}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j))for(int k=0;k<n;k++)if(k!=i&&ok(j,k)&&ok(i,k))for(int l=0;l<n;l++)if(l!=i&&l!=j&&ok(k,l)&&ok(j,l)&&ok(i,l)){int q[4]={sg(i,j,k),sg(i,j,l),sg(i,k,l),sg(j,k,l)};for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)for(int e=b+1;e<4;e++)for(int u:{1,-1})if(b-a==1||e-b==1)cl({-lt[i][j],-lt[j][k],-lt[k][l],-u*q[a],u*q[b],-u*q[e]});}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(tie(i,j))for(int k=0;k<n;k++)if(k!=i&&k!=j){for(int l=k+1;l<n;l++)if(l!=i&&l!=j){cl({lt[i][j],lt[j][i],-sg(i,k,l),sg(j,k,l)});cl({lt[i][j],lt[j][i],sg(i,k,l),-sg(j,k,l)});}
    for(int c=0;c<2;c++)for(int d=0;d<2;d++)for(int r=2;r<=cap_[c];r++)for(int w=0;w<2;w++){int a=w?rk(d,c,i,k,r):rk(d,c,k,i,r),b=w?rk(d,c,j,k,r):rk(d,c,k,j,r);cl({lt[i][j],lt[j][i],-a,b});cl({lt[i][j],lt[j][i],a,-b});}}}
 int S6[MX][MX]={};
 void chains(bool keep=false){ // opposite four and five chains with the same span; three-caps against six-cups
  vector<V> d;static int c4[2][MX][MX][MX],c5[2][MX][MX][MX],sp[2][MX][MX],s6[MX][MX];
  for(int i=0;i<n;i++)for(int k=0;k<n;k++)if(ok(i,k)){sp[0][i][k]=fr();sp[1][i][k]=fr();s6[i][k]=S6[i][k]=fr();}
  auto ok3=[&](int i,int j,int k){return i!=k&&ok(i,j)&&ok(j,k)&&ok(i,k);};
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(ok3(i,j,k)){cl({-s6[i][k],-lt[i][j],-lt[j][k],sg(i,j,k)});for(int c=0;c<2;c++){int a=c4[c][i][j][k]=fr(),b=c5[c][i][j][k]=fr();cl({-a,sp[c][i][k]});cl({-b,-sp[1-c][i][k]});cl({-a,up(c,j,k,3)});cl({-b,up(c,j,k,4)});cl({-b,a});}}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(ok3(i,j,k))for(int l=0;l<n;l++)if(l!=i&&l!=j&&ok(k,l)&&ok3(i,k,l)&&ok(j,l))for(int c=0;c<2;c++){int u=c?-1:1;cl({-lt[i][j],-lt[j][k],-lt[k][l],-u*sg(i,j,k),-u*sg(j,k,l),c4[c][i][k][l]});cl({-c4[c][i][j][k],-lt[k][l],-u*sg(j,k,l),c5[c][i][k][l]});if(!c)cl({-c5[0][i][j][k],-lt[k][l],-sg(j,k,l),s6[i][l]});}}
 void pins(const V&st,const V&en){for(int d=0;d<2;d++)for(int i=0;i<n;i++)for(int r=1;r<6;r++)for(int e=1;e<5;e++)pn[d][i][r][e]=fr();
  auto P=[&](int d,int i,int r,int e){return r>5||e>4?F:pn[d][i][r][e];};
  for(int d=0;d<2;d++)for(int i=0;i<n;i++)for(int r=1;r<6;r++)for(int e=1;e<5;e++){if(r>1)cl({-P(d,i,r,e),P(d,i,r-1,e)});if(e>1)cl({-P(d,i,r,e),P(d,i,r,e-1)});if(!d)cl({-P(0,i,r,e),-P(1,i,6-r,5-e)});
   for(int j=0;j<n;j++)if(j!=i){int b=d?lt[j][i]:lt[i][j];if(b!=F){auto R=[&](int c,int k){return d?dn(c,j,i,k):up(c,i,j,k);};cl({-R(0,r),-R(1,e),P(d,j,r,e)});cl({-b,-P(d,i,r,e),R(0,r+1),R(1,e+1)});if(e==1)cl({-R(0,r+1),P(d,i,r,1)});if(r==1)cl({-R(1,e+1),P(d,i,1,e)});}
     if(tie(i,j))cl({lt[i][j],lt[j][i],-P(d,i,r,e),P(d,j,r,e)});}}
  for(int s:st)cl({-P(0,s,1,4)});for(int e:en)cl({-P(1,e,1,4)});}
 void dump(const char*f){FILE*q=fopen(f,"w");fprintf(q,"%d\n",n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)fprintf(q,"L %d %d %d\n",i,j,lt[i][j]);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)fprintf(q,"S %d %d %d %d\n",i,j,k,s3[i][j][k]);fclose(q);}
 void done(){if(getenv("DUMP"))dump(getenv("DUMP"));fwrite(B.data(),1,B.size(),out);rewind(out);fprintf(out,"p cnf %12d %12ld\n",nv,nc);fclose(out);printf("slots %d vars %d clauses %ld\n",n,nv,nc);}
};
