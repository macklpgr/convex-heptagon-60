// Clauses (R17) and (R18). The bit 1 of the flags is not used in the paper.
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
void narrow(int flags){
 auto a=[&](int i){return path0[i][0];};
 auto b=[&](int i){return path0[i][5];};
 auto tally=[](vector<int> yes){
    array<int,8> ct={T,F,F,F,F,F,F,F};
    for(int z:yes)for(int j=7;j>=1;j--)ct[j]=any({ct[j],both(z,ct[j-1])});
    return ct;
 };
 int good[2][6][N]={};
 array<int,8> lim[2][N];
 vector<int> names;
 for(int i=0;i<K;i++)for(int t:path0[i])names.push_back(t);
 for(int d:{0,1}){
    auto lt=[&](int i,int j){return d?L[j][i]:L[i][j];};
    auto ii=[&](int x,int y){return d?O(y,x,0,3):I(x,y,0,3);};
    vector<int> rem;
    for(int h:types){
       bool ok=true;
       for(int g:charge[d])if(h/10<=g/10&&h%10<=g%10)ok=false;
       if(ok)rem.push_back(h);
    }
    for(int t:names){
       vector<int> free;
       for(int h:rem)free.push_back(any({pin(d,t,1,h/10+1),pin(d,t,2,h%10+1)}));
       lim[d][t]=tally(free);
       vector<int> use;
       for(int i=0;i<K;i++){
          int x=path0[i][5*d];
          vector<int> fail={lt(t,x)};
          for(int y:names)if(lt(x,y)!=F)
             fail.push_back(both(ii(x,y),-lt(t,y)));
          int take=good[d][i][t]=-any(fail);
          use.push_back(both(take,lt(x,t)));
          for(int h:rem)
              add({-lt(x,t),-take,-tag(x,d,h),pin(d,t,1,h/10+1),pin(d,t,2,h%10+1)});
       }
       auto q=tally(use);
       for(int j=1;j<=K;j++)add({-q[j],lim[d][t][j]});
    }
 }
 for(int t:names){
   for(int i=0;i<K;i++){
      add({L[t][a(i)],L[b(i)][t],good[0][i][t],good[1][i][t]});
      for(int j=i+1;j<K;j++)if(ok(a(j),b(i))&&ok(b(i),b(j)))
        add({-L[a(j)][b(i)],-L[b(i)][b(j)],L[t][a(i)],L[b(j)][t],good[0][i][t],good[1][j][t]});
   }
 }
 // (R18) for the start s0 and the last point e. lo and hi are delta and epsilon.
 auto test=[&](int s0,int e){
    vector<int> cross,lmargin,rmargin;
    for(int i=0;i<K;i++){
       int hit=both(-L[s0][a(i)],-L[b(i)][e]);
       cross.push_back(hit);
       lmargin.push_back(both(hit,eq[a(i)][s0]));
       rmargin.push_back(both(hit,eq[b(i)][e]));
    }
    int lo=any(lmargin),hi=any(rmargin),either=any({lo,hi});
    auto q=tally(cross);
    for(int l=0;l<=K;l++)for(int r=0;l+r<K;r++){
       add({L[e][s0],lim[0][s0][l+1],lim[1][e][r+1],-q[l+r+1],either});
       if(l+r+2<=K){
          add({L[e][s0],lim[0][s0][l+1],lim[1][e][r+1],-q[l+r+2],eq[s0][e]});
          add({L[e][s0],lim[0][s0][l+1],lim[1][e][r+1],-q[l+r+2],lo});
          add({L[e][s0],lim[0][s0][l+1],lim[1][e][r+1],-q[l+r+2],hi});
       }
       if(l+r+3<=K)add({L[e][s0],lim[0][s0][l+1],lim[1][e][r+1],-q[l+r+3]});
    }
 };
 for(int i=0;i<K;i++)for(int j=0;j<K;j++)test(a(i),b(j));
 if(flags&1){
   for(int t:names)test(t,t);
   for(int i=0;i<K;i++)for(int t:names){
      if(ok(a(i),t))test(a(i),t);
      if(ok(t,b(i)))test(t,b(i));
   }
 }
}
