// Clauses (R7), chords from a start to a last point, and (R8).
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
void connectcuts(int flags){
  if(!(flags&64))return;
  int ch[14][14];
  auto a=[&](int i){return path0[i][0];};
  auto b=[&](int i){return path0[i][5];};
  for(int i=0;i<K;i++)for(int j=0;j<K;j++){
      int x=a(i),p=b(j),c=ch[i][j]=fresh();
      if(i==j)add({c});add({-c,L[x][p]});
      for(int z=0;z<n;z++)if(z!=x&&z!=p&&ok(x,z,p))add({-c,-L[x][z],-L[z][p],s[x][z][p]});
  }
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)
   for(int k=i+1;k<K;k++)for(int l=0;l<K;l++)if(l!=j){
      int x=a(i),v=b(j),u=a(k),p=b(l);
      add({-ch[i][j],-ch[k][l],-L[u][v],-L[v][p],ch[i][l]});
      add({-ch[i][j],-ch[k][l],-eq[u][v],-s[x][u][p],ch[i][l]});
   }
  for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)
   for(int k=0;k<K;k++)for(int l=0;l<K;l++)if(k!=l){
      int x=a(i),y=a(j),z=b(k),p=b(l);
      if(!ok(y,p)||!ok(x,z)||!ok(z,p))continue;
      for(int r=1;r<=5;r++){
         int c=both(I(x,y,0,r),O(z,p,0,6-r));
         add({-c,-L[y][p],-L[x][z],-ch[i][l],L[z][y]});
         add({-c,-L[y][p],-L[x][z],-s[x][y][p],-s[x][z][p],L[z][y]});
         add({-c,-L[z][y],-L[y][p],-L[x][z],-s[x][z][p],s[x][z][y]});
         add({-c,-L[z][y],-L[y][p],-L[x][z],-s[x][y][p],s[z][y][p]});
         add({-c,-L[z][y],-L[y][p],-L[x][z],-ch[i][l],pin(0,y,2,2)});
         add({-c,-L[z][y],-L[y][p],-L[x][z],-ch[i][l],pin(1,z,2,2)});
      }
   }
}
