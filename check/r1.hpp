// Clauses (R1), bit 1 of the flags, and (R2), bit 2. The bit 16 says in (R1) that the two maxima f and f' are attained.
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
void tighten(int flags){
 int occurs[2][34]={};
 vector<int> presence;
 for(int d:{0,1})for(int h:types){
   vector<int> tags;
   for(int i=0;i<K;i++)tags.push_back(tag(path0[i][5*d],d,h));
   int a=any(tags);presence.push_back(a);occurs[d][h]=a;
 }
 int sum[8]={T,F,F,F,F,F,F,F};
 for(int p:presence)for(int j=6;j>0;j--)sum[j]=any({sum[j],both(sum[j-1],p)});
 for(int d:{0,1}){
  auto less=[&](int a,int b){return d?L[b][a]:L[a][b];};
  auto rnk=[&](int a,int b,int c,int r){return d?O(b,a,c,r):I(a,b,c,r);};
  auto p=[&](int i,int j){return path0[i][d?5-j:j];};
  int used[N]={},missing[N]={};
  for(int t=0;t<n;t++){
    vector<int> b,g;
    for(int i=0;i<K;i++)b.push_back(eq[t][p(i,0)]);
    used[t]=any(b);
    for(int h:types)g.push_back(both(tag(t,d,h),-occurs[d][h]));
    missing[t]=any(g);
  }
  for(int i=0;i<K;i++){
    int a=p(i,0),b=p(i,1),c=p(i,2);
    vector<int> repeat={(flags&16)?F:sum[6]};
    for(int j=0;j<K;j++)if(i!=j)
      for(int h:types)repeat.push_back(both(tag(a,d,h),tag(p(j,0),d,h)));
    int again=any(repeat);
    // If t replaces the start a, with which other rows does the new row conflict at b?
    auto blocked=[&](int t){
      vector<int> collisions;
      for(int j=0;j<K;j++)if(j!=i&&eq[b][p(j,1)]!=F){
         int x=p(j,0),z=p(j,2);
         if(t==z)continue; // impossible if t<b and b equals the other second
         collisions.push_back(both(eq[b][p(j,1)],both(s[x][b][c],s[t][b][z])));
      }
      return any(collisions);
    };
    if(flags&1)for(int t=0;t<n;t++)if(less(a,t)!=F&&less(t,b)!=F&&t!=c){
      vector<int> ok={again,missing[t]};
      for(int h:types)ok.push_back(both(tag(t,d,h),tag(a,d,h)));
      int success=any(ok),bad=blocked(t);
      add({-less(a,t),-less(t,b),-pin(d,t,2,1),-s[t][b][c],used[t],-success,bad});
      add({-rnk(a,t,0,2),-less(t,b),used[t],-success,bad});
      add({-less(a,t),-less(t,b),used[t],-again,-pin(d,a,1,3),-rnk(a,t,0,2)});
    }
    if(flags&2)for(int j=0;j<K;j++)if(i!=j){
       int t=p(j,0),u=p(j,1),v=p(j,2);
       if(less(a,t)==F||less(u,b)==F)continue;
       add({-less(a,t),-less(u,b),-s[t][b][c],-s[a][u][v],blocked(t)});
    }
  }
 }
}
