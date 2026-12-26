// Clauses (R19), (R20) and (R21).
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
void grids(){
 vector<int> left=point[0],right=point[1];
 for(int i=0;i<K;i++)left.push_back(path0[i][0]),right.push_back(path0[i][5]);
 for(int x:left)for(int y:left)if(ok(x,y))
   for(int p:right)if(ok(x,y,p))for(int q:right)if(ok(y,p,q)&&ok(x,q)){
      int f=s[x][y][p],g=s[y][p][q],u=s[x][y][q],v=s[x][p][q];
      for(int d:{0,1}){
         int delta=d?-1:1;
         for(int r=1;r<cap[d];r++){
            add({-I(x,y,d,r),-O(p,q,d,cap[d]-r),-L[y][p],-delta*u,-delta*v});
            if(cap[d]-r>=2)
               add({-I(x,y,d,r),-O(p,q,d,cap[d]-1-r),-L[y][p],-delta*f,-delta*g});
         }
      }
      if(own[x]>=0&&own[y]>=0&&own[p]>=0&&own[q]>=0){
         int good=both(L[y][p],both(f,g));
         // (R20) is written for points of paths only.
         good=both(good,both(L[x][y],L[p][q]));
         add({-good,-I(x,y,0,3),tag(q,1,22)});
         add({-good,-I(x,y,0,3),pin(1,p,1,3)});
         add({-good,-O(p,q,0,3),tag(x,0,22)});
         add({-good,-O(p,q,0,3),pin(0,y,1,3)});
         for(int h:types)for(int j:types)if(h/10>=j/10&&h%10>=j%10){
            add({-good,-tag(x,0,h),-tag(y,0,j),tag(q,1,22)});
            add({-good,-tag(q,1,h),-tag(p,1,j),tag(x,0,22)});
         }
      }
   }
 // (R21)
 for(int d:{0,1}){
   vector<int> names;for(int i=0;i<K;i++)for(int u:path0[i])names.push_back(u);
   auto lt=[&](int i,int j){return d?L[j][i]:L[i][j];};
   auto ii=[&](int i,int j,int c,int r){return d?O(j,i,c,r):I(i,j,c,r);};
   int seen[N]={};
   for(int u:names){
      vector<int> ties;
      for(int i=0;i<K;i++)ties.push_back(eq[u][path0[i][5*d]]);
      seen[u]=any(ties);
   }
   for(int i=0;i<K;i++){
      int x=path0[i][5*d],b=path0[i][1+3*d];
      vector<int> same;
      for(int j=0;j<K;j++)if(i!=j)for(int h:{31,32,33})
        same.push_back(both(tag(x,d,h),tag(path0[j][5*d],d,h)));
      int repeated=any(same);
      for(int u:names)if(lt(x,u)!=F&&lt(u,b)!=F){
         add({-repeated,-lt(x,u),-lt(u,b),-pin(d,u,2,1),pin(d,u,1,4),seen[u]});
         for(int h:{31,32,33})
            add({-lt(x,u),-lt(u,b),-tag(x,d,h),-tag(u,d,h),seen[u]});
      }
   }
 }
}
