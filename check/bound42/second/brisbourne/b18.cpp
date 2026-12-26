// b+18, rows 15-107 (TEN) and 112-197 (SHIFT) of the 197, one unsplit formula per key, from the list of conditions and the text of the paper. No program of another author's system was used.
// usage: b18 T|S LEFT RIGHT out flags   lists of labels or -   flags: 1 chains 2 protected 4 (control) no quota 8 (control) no same-label rule 16 (SHIFT) the thirty signs of G11   env NR rows, SEP
#include "core.hpp"
int main(int c,char**v){bool SH=v[1][0]=='S';v++;c--;auto parse=[&](string s){V r;if(s=="-")return r;if(s[0]=='?'){r.assign(atoi(s.c_str()+1),0);return r;}stringstream q(s);string t;while(getline(q,t,','))r.push_back(stoi(t));return r;};
 V A[2]={parse(v[1]),parse(v[2])};int fl=atoi(v[4]);string sp=c>5?v[5]:"";const int U[6]={11,21,22,31,32,33};int k0=A[0].size(),k1=A[1].size(),NR=getenv("NR")?atoi(getenv("NR")):6,wl=SH?5:k0?2:0,wr=SH?3:k1?2:0,n=wl+wr+6*NR+k0+k1;bool both=k0&&k1;Enc E(n,v[3]);
 V C[2],w[2];if(wl==2)w[0]={0,1};for(int i=0;i<k0;i++)C[0].push_back(wl+i);int b0=wl+k0;vector<V>R;for(int i=0;i<NR;i++){V q;for(int k=0;k<6;k++)q.push_back(b0+6*i+k);R.push_back(q);}int e0=b0+6*NR;for(int i=0;i<k1;i++)C[1].push_back(e0+k1-1-i);if(wr==2)w[1]={n-1,n-2};const int B=0,b_=1,w_=2,p=3,H=4,a=n-1,u=n-2,P_=n-3; // C[1] in order of payment, decreasing
 for(int i=0;i+1<b0;i++)if(!(SH&&i==H))E.before(i,i+1);if(SH&&k0)E.before(p,C[0][0]);for(int i=e0;i+1<n;i++)E.before(i,i+1);for(auto&q:R){if(b0>0)E.before(SH&&!k0?(&q==&R[0]?w_:p):b0-1,q[0]);if(SH)E.before(H,q[5]);if(e0<n)E.before(q[5],e0);for(int k=0;k<5;k++)E.before(q[k],q[k+1]);}for(int i=0;i+1<NR;i++)E.before(R[i][0],R[i+1][0]);
 E.build();if(SH){if(k0)E.cl({-E.lt[C[0][0]][H]});else for(auto&q:R)E.cl({-E.lt[q[0]][&q==&R[0]?p:H]});}V st=C[0],en=C[1];for(auto&q:R){st.push_back(q[0]);en.push_back(q[5]);for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)E.cl({E.sg(q[i],q[j],q[k])});}
 {V s2=st,e2=en;if(SH){s2.push_back(B);s2.push_back(b_);for(int x:{a,u,P_})e2.push_back(x);}E.pins(s2,e2);}auto P=[&](int d,int i,int r,int e){return e>4?F:E.pn[d][i][r][e];};for(int s:st){E.cl({E.pn[1][s][5][1]});E.cl({P(0,s,2,1)});}for(int e:en){E.cl({E.pn[0][e][5][1]});E.cl({P(1,e,2,1)});}
 auto lt=[&](int d,int i,int j){return d?E.lt[j][i]:E.lt[i][j];};auto in=[&](int d,int cc,int i,int j,int k){return d?E.dn(cc,j,i,k):E.up(cc,i,j,k);};
 auto no=[&](int d,int i,int L,V z){int h=L/10,a=L%10;for(int l:{-P(d,i,1,h),P(d,i,1,h+1),-P(d,i,2,a),P(d,i,2,a+1)})z.push_back(l);return z;}; // clause: label of i is not L, or z
 static int tg[2][MX][6];auto le=[](int a,int b){return a/10<=b/10&&a%10<=b%10;};
 for(int d=0;d<2;d++){auto&S=d?en:st;for(int s:S){V one;for(int l=0;l<6;l++){int t=tg[d][s][l]=E.fr();one.push_back(t);E.cl(no(d,s,U[l],{t}));int h=U[l]/10,a=U[l]%10;for(int x:{P(d,s,1,h),-P(d,s,1,h+1),P(d,s,2,a),-P(d,s,2,a+1)})E.cl({-t,x});}E.cl(one);}
  int K=C[d].size();for(int i=0;i<K;i++){if(A[d][i])for(int l=0;l<6;l++)if(U[l]==A[d][i])E.cl({tg[d][C[d][i]][l]});for(size_t j=i+1;j<S.size();j++)for(int l=0;l<6;l++)for(int m=0;m<6;m++)if(le(U[m],U[l]))E.cl({-tg[d][C[d][i]][l],-tg[d][S[j]][m]});}
  if(!SH&&K)E.cl({d?E.sg(C[1][0],n-2,n-1):E.sg(0,1,C[0][0])});
  if(!SH&&K&&A[d][0]==11){E.cl({-P(d,w[d][0],1,1)});E.cl({-P(d,w[d][1],1,2)});E.cl({-P(d,w[d][1],2,1)});}
  for(auto&q:R)for(int x:C[d])E.cl({d?E.sg(q[0],q[1],x):E.sg(x,q[4],q[5])});
  if(fl&2)for(int x:C[d])for(int y=0;y<n;y++)if(y!=x&&lt(d,x,y)!=F)E.cl({-lt(d,x,y),P(d,y,2,2),-in(d,0,x,y,2)});
  // equal or smaller label later: three edges
  for(int s:S)for(int t:S)if(s!=t&&lt(d,s,t)!=F)for(int l=0;l<6;l++)for(int m=0;m<6;m++)if(le(U[m],U[l]))E.cl({-lt(d,s,t),-tg[d][s][l],-tg[d][t][m],in(d,0,s,t,3)});
  if(!(fl&8)&&both)for(int x:C[d])for(auto&q:R){int b=q[d?4:1],z=q[d?3:2];for(int i=0;i<n;i++)if(i!=b&&i!=z&&lt(d,x,i)!=F&&lt(d,i,b)!=F)for(int l=0;l<6;l++)E.cl(no(d,i,U[l],{-tg[d][x][l],-lt(d,x,i),-lt(d,i,b),-E.sg(i,b,z)}));}}
 // quota: at most two of the twelve labels are missing among payments and rows, with MISS=1 at most one. In the moved order the end label 11 cannot occur and counts as present
 int ap[2][6];for(int d=0;d<2;d++)for(int l=0;l<6;l++){if(SH&&d&&!l){ap[d][l]=T;for(int s:en)E.cl({-tg[1][s][0]});continue;}int a=ap[d][l]=E.fr();V z{-a};for(int s:d?en:st)z.push_back(tg[d][s][l]);E.cl(z);}
 int MISS=getenv("MISS")?atoi(getenv("MISS")):2;if(!(fl&4)&&MISS==1)for(int x=0;x<12;x++)for(int y=x+1;y<12;y++)E.cl({ap[x/6][x%6],ap[y/6][y%6]});
 if(!(fl&4)&&MISS==2)for(int x=0;x<12;x++)for(int y=x+1;y<12;y++)for(int z=y+1;z<12;z++)E.cl({ap[x/6][x%6],ap[y/6][y%6],ap[z/6][z%6]});
 // SEP=1: some selected end strictly before the latest selected start; SEP=2: at or before it; SEP=0: no assumption
 int SEP=getenv("SEP")?atoi(getenv("SEP")):0,ls=R[NR-1][0];if(SEP){V z;for(int i=0;i<NR;i++){int e=R[i][5];if(SEP==1)z.push_back(E.lt[e][ls]);else{int t=E.fr();E.cl({-t,-E.lt[ls][e]});z.push_back(t);}}E.cl(z);}
 if(getenv("LAB")){string q=getenv("LAB");int f=find(U,U+6,stoi(q))-U;E.cl({tg[0][ls][f]});}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(E.ok(i,j)){for(int s:st)if(E.ok(j,s))E.cl({-E.lt[j][s],-E.up(0,i,j,4),E.dn(1,i,j,3)});for(int e:en)if(E.ok(e,i))E.cl({-E.lt[e][i],-E.dn(0,i,j,4),E.up(1,i,j,3)});}
 for(int i=0;i<NR;i++)for(int j=i+1;j<NR;j++){V&q=R[i],&u=R[j];E.differ(q[5],u[5]);for(int k=1;k<5;k++)E.cl({E.lt[q[k]][u[k]],E.lt[u[k]][q[k]],-E.sg(q[k-1],q[k],u[k+1]),-E.sg(u[k-1],u[k],q[k+1])});
  E.cl({-E.up(1,q[0],q[1],4),-E.up(1,u[0],u[1],4),E.lt[q[1]][u[1]]});
  E.cl({-E.up(1,q[0],q[1],4),-E.lt[q[1]][u[1]],-E.sg(q[1],u[1],u[2])}); // second points b<b', height 3 first
  for(int z=0;z<2;z++){V&g=z?u:q,&h=z?q:u;E.cl({-E.dn(1,g[4],g[5],4),-E.dn(1,h[4],h[5],4),-E.lt[g[5]][h[5]],E.lt[g[4]][h[4]]});}
  for(int a=1;a<=5;a++){int o=5-a;if(o>=1&&o<=5)E.cl({-E.up(0,q[0],u[0],a),-E.lt[u[0]][q[5]],-E.dn(0,q[5],u[5],o)});o=6-a;if(o>=1&&o<=5)E.cl({-E.up(0,q[0],u[0],a),-E.dn(0,u[5],q[5],o)});}}
 if(sp.size()){int L=stoi(sp.substr(1)),l=find(U,U+6,L)-U;if(sp[0]=='m')E.cl({-ap[0][l]});if(sp[0]=='m')for(int s:st)E.cl({-tg[0][s][l]});if(sp[0]=='a'){for(int x=0;x<12;x++)E.cl({ap[x/6][x%6]});E.cl({tg[0][R[0][0]][l]});for(auto&q:R){V z;for(auto&u:R)if(&u!=&q)z.push_back(E.lt[q[5]][u[5]]);for(int m=0;m<l;m++){V y=z;y.push_back(-tg[1][q[5]][m]);E.cl(y);}}}}
 if(SH){auto lab=[&](int d,int i,int h,int g){auto Q=[&](int r,int e){return e==0?T:P(d,i,r,e);};E.cl({Q(1,h)});E.cl({-Q(1,h+1)});E.cl({Q(2,g)});E.cl({-Q(2,g+1)});};
  lab(0,B,0,0);lab(0,b_,1,0);lab(0,w_,2,0);E.cl({-E.sg(B,b_,w_)});lab(1,a,0,0);lab(1,u,1,0);lab(1,P_,2,0);E.cl({-E.sg(P_,u,a)});lab(0,p,1,1);lab(0,H,1,1); // G2 G4
  for(int x:{B,b_})E.cl({P(1,x,5,1)});for(int x:{a,u,P_})E.cl({P(0,x,5,1)}); // G3
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){E.cl({E.sg(i,j,H)});if(j<3)E.cl({E.sg(i,j,p)});}
  V g;for(int i=wl;i<e0+k1;i++){int k=i-b0;if(!k0&&k>0&&k<5)continue;g.push_back(i);} // G7
  for(int i:g){int h=E.lt[H][i];E.cl({-h,P(0,i,2,2),E.up(0,p,i,3)});E.cl({-h,P(0,i,2,2),P(0,i,4,1)});E.cl({-h,P(1,i,1,2)}); // G8 G9
   for(int l:{-E.sg(i,u,a),E.sg(i,P_,a),E.sg(i,P_,u)})E.cl(no(1,i,21,{-h,l}));} // G10
  if(fl&16)for(auto&q:R){for(int x:{B,b_})E.cl({E.sg(x,q[4],q[5])});for(int y:{a,u,P_})E.cl({E.sg(q[0],q[1],y)});}}
 if(fl&1){E.chains(true);}
 if((fl&1)&&!(fl&8)&&both){int l=C[0].back(),r=C[1].back();for(int i=0;i<n;i++)for(int e=0;e<n;e++)if(E.S6[i][e]){for(int x:C[0])if(E.ok(x,i)&&E.ok(e,r))for(int m=0;m<6;m++)E.cl(no(0,i,U[m],{-E.S6[i][e],-tg[0][x][m],-E.lt[x][i],-E.lt[e][r],-P(1,e,2,1)}));for(int x:C[1])if(E.ok(e,x)&&E.ok(l,i))for(int m=0;m<6;m++)E.cl(no(1,e,U[m],{-E.S6[i][e],-tg[1][x][m],-E.lt[e][x],-E.lt[l][i],-P(0,i,2,1)}));}}
 E.done();}
