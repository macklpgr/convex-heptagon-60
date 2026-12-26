// Clauses (R9), nestedcuts(), and (R11), outerfronts(). The arguments are not used.
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
void nestedcuts(int flags) {
 auto a=[&](int i){return path0[i][0];};
 auto b=[&](int i){return path0[i][5];};
 for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)
  for(int k=0;k<K;k++)for(int l=0;l<K;l++)if(k!=l){
    int x=a(i),y=a(j),z=b(k),p=b(l);
    if(!ok(x,z,y)||!ok(z,y,p))continue;
    int mixed=both(both(I(x,y,0,3),O(z,p,0,3)),both(L[z][y],both(L[x][z],L[y][p])));
    int cc=both(mixed,both(s[x][y][p],s[x][z][p]));
    add({-cc,s[x][z][y]});add({-cc,s[z][y][p]});
    add({-cc,pin(0,y,2,2)});add({-cc,pin(1,z,2,2)});
    for(int r=1;r<=4;r++){
      add({-cc,-I(x,z,0,r),-O(y,p,0,5-r)});
      add({-cc,-I(x,z,0,r),-O(z,y,0,6-r)});
      add({-cc,-O(y,p,0,r),-I(z,y,0,6-r)});
    }
    // All four ranks of z,y are at least 2.
    add({-cc,I(z,y,0,2)});add({-cc,O(z,y,0,2)});
    add({-cc,I(z,y,1,2)});add({-cc,O(z,y,1,2)});
    // The last sentence of (R9).
    for(int h=2;h<=3;h++){
       add({-cc,pin(0,z,1,h+1),-pin(0,x,2,h),I(z,y,0,4)});
       add({-cc,pin(1,y,1,h+1),-pin(1,p,2,h),O(z,y,0,4)});
    }
  }
}
void outerfronts(int flags) {
 auto a=[&](int i){return path0[i][0];};
 auto b=[&](int i){return path0[i][5];};
 int LP[6][6]={},RP[6][6]={};
 for(int i=0;i<K;i++)for(int j=0;j<K;j++){
    vector<int> loss[2];
    for(int t=0;t<n;t++){
      if(ok(a(i),t))loss[0].push_back(both(I(a(i),t,0,3),-L[a(j)][t]));
      if(ok(t,b(i)))loss[1].push_back(both(O(t,b(i),0,3),-L[t][b(j)]));
    }
    LP[i][j]=-any(loss[0]);RP[i][j]=-any(loss[1]);
 }
 for(int w=1;w<1<<K;w++){
   vector<int> set;
   for(int i=0;i<K;i++)if((w>>i)&1)set.push_back(i);
   if(set.size()<3)continue;
   int j=set.back();
   vector<int> bad,dd;
   int lt[6]={},rt[6]={},double0[6]={},early[6]={};
   for(int i:set)bad.push_back(-L[a(j)][b(i)]);
   int meet=-any(bad);
   for(int i:set){
      vector<int> fail,fst;
      for(int k:set){fail.push_back(-RP[i][k]);fst.push_back(L[b(k)][b(i)]);}
      early[i]=-any(fst);
      lt[i]=LP[i][j];rt[i]=-any(fail);
      add({-meet,lt[i],rt[i]});
      double0[i]=both(lt[i],rt[i]);
      dd.push_back(double0[i]);
      add({-meet,-lt[i],-tag(a(i),0,33),i==j?T:F});
      add({-meet,-rt[i],-tag(b(i),1,33),early[i]});

   }
   add({-meet,any(dd)});
   for(int i:set)if(i!=j)add({-meet,-early[i],lt[i],rt[j]});
   for(int i:set)for(int k:set)if(i<k)
      add({-meet,lt[i],rt[k],L[b(k)][b(i)]});
   if(set.size()!=6)continue;
   for(int i:set)for(int k:set)if(k>i)for(int r:set)if(r>k)
        add({-meet,-double0[i],-double0[k],-double0[r]});
   vector<int> first33;
   for(int i:set)first33.push_back(both(early[i],tag(b(i),1,33)));
   // All six rows: L(s)=33 or R(e)=33.
   add({-meet,tag(a(j),0,33),any(first33)});
   for(int t=0;t<n;t++){
      vector<int> before;
      for(int k:set)before.push_back(L[b(k)][t]);
      int le=-any(before);
      for(int i:set){
         if(ok(a(i),t))add({-meet,rt[i],-le,-I(a(i),t,0,3)});
         if(ok(t,b(i)))add({-meet,lt[i],L[t][a(j)],-O(t,b(i),0,3)});
      }
   }
 }
}
