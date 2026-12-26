// Clause (R13): points after a payment with label 31. h says that the height is 4.
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
void bands(){
 vector<int> names;
 for(int i=0;i<K;i++)for(int t:path0[i])names.push_back(t);
 for(int d:{0,1}){
   auto it=find(charge[d].begin(),charge[d].end(),31);
   if(it==charge[d].end())continue;
   int f=point[d][it-charge[d].begin()];
   auto lt=[&](int i,int j){return d?L[j][i]:L[i][j];};
   auto ii=[&](int i,int j,int c,int r){return d?O(j,i,c,r):I(i,j,c,r);};
   int pre[N]={},h[N]={};
   for(int x:names)h[x]=pin(d,x,1,4);
   for(int x:names){
      vector<int> later;
      for(int t:names)if(lt(x,t)!=F){
         int w=both(lt(x,t),-pin(d,t,2,2));later.push_back(w);
         add({-w,h[t]});
         add({-w,h[x],-ii(x,t,0,2)});
         add({-w,-h[x],-ii(x,t,1,2)});
         if(d?st[x]:en[x])add({-w,-h[x]});
      }
      pre[x]=any(later);
      add({-pre[x],-h[x],ii(f,x,1,4)});
      add({-pre[x],-h[x],-ii(f,x,0,2)});
   }
   for(int i:names)for(int j:names)if(lt(i,j)!=F){
      int base=both(lt(i,j),pre[j]);
      add({-base,h[i],-h[j],-ii(i,j,0,2)});
      add({-base,-h[i],h[j],-ii(i,j,1,2)});
   }
   for(int i=0;i<K;i++){
      int x=path0[i][5*d],t=path0[i][5-5*d];
      int v=pin(d,t,2,2);
      for(int r=1;r<5;r++)add({v,h[path0[i][r]]});
      for(int j=0;j<K;j++)if(i!=j)for(int r:{0,5}){
         int u=path0[j][r];
         add({v,-lt(x,u),-lt(u,t)});
      }
   }
 }
}
