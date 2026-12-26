// Clauses (R3), bit 4 of the flags, and (R4), bit 8.
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
void insider(int flags){
 for(int d:{0,1}){
   auto less=[&](int a,int b){return d?L[b][a]:L[a][b];};
   vector<Row> rows(path0,path0+K);
   if(d)for(auto &f:rows)reverse(f.begin(),f.end());
   auto conflict=[&](const Row& f,int k,int skip1,int skip2){
     vector<int> hits;
     if(k>0&&k<5){
       int a=f[k-1],b=f[k],c=f[k+1];
       for(int j=0;j<K;j++)if(j!=skip1&&j!=skip2){
         const Row& g=rows[j]; int x=g[k-1],y=g[k],z=g[k+1];
         if(eq[b][y]==F||a==z||b==z||b==x||c==x)continue;
         hits.push_back(both(eq[b][y],both(s[a][b][z],s[x][b][c])));
       }
     }
     return any(hits);
   };
   auto turn=[&](const Row& f,int k){
     return (k>0&&k<5)?s[f[k-1]][f[k]][f[k+1]]:T;
   };
   for(int i=0;i<K;i++)for(int k:{1,2}){
     const Row& f=rows[i];
     if(flags&4)for(int t=0;t<n;t++)if(less(f[k],t)!=F&&less(t,f[k+1])!=F){
        if(find(f.begin(),f.end(),t)!=f.end())continue;
        Row a=f;a[k]=t;
        vector<int> clause={-less(f[k],t),-less(t,f[k+1])};
        for(int h=k-1;h<=k+1;h++){
           clause.push_back(-turn(a,h));
           clause.push_back(conflict(a,h,i,-1));
        }
        row(clause);
     }
     if((flags&8)&&!(k==2&&d))for(int j=0;j<K;j++)if(i!=j){
        const Row& g=rows[j];
        int p=less(f[k],g[k]),q=less(g[k+1],f[k+1]);
        if(p==F||q==F)continue;
        Row a=f,b=g;
        for(int h=k+1;h<6;h++)swap(a[h],b[h]);
        vector<int> clause={-p,-q};
        for(int h=k;h<=k+1;h++){
          clause.push_back(-turn(a,h));
          clause.push_back(-turn(b,h));
          clause.push_back(conflict(a,h,i,j));
          clause.push_back(conflict(b,h,i,j));
        }
        row(clause);
     }
   }
 }
}
