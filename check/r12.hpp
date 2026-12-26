// Clause (R12): names between a payment with label 21 and a later point with label 31. hh says that the height is at
// least 3. A name with hh false is negative in the sense of the paper.
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
void split31() {
 for(int d=0;d<2;d++){
   auto lt=[&](int i,int j){return d?L[j][i]:L[i][j];};
   auto ii=[&](int i,int j,int c,int k){return d?O(j,i,c,k):I(i,j,c,k);};
   auto oo=[&](int i,int j,int c,int k){return d?I(j,i,c,k):O(i,j,c,k);};
   vector<int> tip;
   int a=-1;
   for(int j=0;j<charge[d].size();j++){
      if(charge[d][j]==21)a=point[d][j];
      if(a>=0&&charge[d][j]==31)tip.push_back(point[d][j]);
   }
   if(a<0)continue;
   for(int j=0;j<K;j++)tip.push_back(path0[j][5*d]);
   int pre[N]={},hh[N]={};
   for(int i=0;i<n;i++)hh[i]=pin(d,i,1,3);
   vector<int> mid; for(int u=0;u<n;u++)if(lt(a,u)!=F){
      mid.push_back(u);
      vector<int> after;
      for(int y:tip)if(lt(u,y)!=F){
         int witness=both(lt(u,y),tag(y,d,31));after.push_back(witness);
         add({-witness,-lt(a,u),hh[u],-ii(u,y,0,2)});
         add({-witness,-lt(a,u),hh[u],ii(u,y,1,3)});
         add({-witness,-hh[u],-ii(u,y,1,2)});
         add({-witness,-hh[u],ii(u,y,0,2)});
         if(d?st[u]:en[u])add({-witness,-lt(a,u),-hh[u]});
      }
      pre[u]=any(after);
      if(lt(a,u)!=F){
        add({-lt(a,u),-pre[u],hh[u],tag(u,d,22)});
        add({-lt(a,u),-pre[u],hh[u],ii(a,u,0,2)});
        add({-lt(a,u),-pre[u],-hh[u],-ii(a,u,0,2)});
        add({-lt(a,u),-pre[u],-hh[u],ii(a,u,1,3)});
      }
   }
   for(int i:mid)for(int j:mid)if(lt(i,j)!=F){
      int base=both(lt(a,i),both(lt(i,j),pre[j]));
      // The three cases: height 2 before higher, higher before height 2, both of height 2.
      add({-base,hh[i],-hh[j],-ii(i,j,0,2)});
      add({-base,hh[i],-hh[j],ii(i,j,1,3)});
      add({-base,-hh[i],hh[j],-ii(i,j,1,2)});
      add({-base,-hh[i],hh[j],ii(i,j,0,2)});
      add({-base,-hh[i],hh[j],-pin(d,i,2,1),ii(i,j,0,3)});
      add({-base,hh[i],hh[j],ii(i,j,0,3)});
      for(int u=0;u<n;u++)if(u!=j&&lt(u,i)!=F){
         add({-base,-lt(u,i),hh[i],-hh[j],-s[u][i][j]});
         add({-base,-lt(u,i),-hh[i],hh[j],s[u][i][j]});
      }
      if(d?st[i]:en[i]){
        // The last claim of (R12): i,j,y,f is a cap.
        add({-base,hh[j],oo(i,j,1,3)});
        add({-base,hh[j],pin(!d,i,1,3)});
      }
   }
 }
}
