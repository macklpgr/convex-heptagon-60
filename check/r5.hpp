// Clauses (R5), bit 16 of the flags, and (R6), bit 32.
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
void circuit(int flags){
 if(!(flags&16))return;
 for(int d:{0,1}){
    auto lt=[&](int i,int j){return d?L[j][i]:L[i][j];};
    vector<Row> rows(path0,path0+K);
    if(d)for(auto &f:rows)reverse(f.begin(),f.end());
    int present[34]={},singleton[14]={},missing[N]={};
    vector<int> occurs;
    for(int i=0;i<K;i++)for(int j=0;j<6;j++)occurs.push_back(rows[i][j]);
    for(int h:types){
       vector<int> labels;
       for(auto &f:rows)labels.push_back(tag(f[0],d,h));
       present[h]=any(labels);
    }
    vector<int> fixed;
    for(int i=0;i<K;i++){
       vector<int> similar;
       for(int j=0;j<K;j++)if(j!=i)
         for(int h:types)similar.push_back(both(tag(rows[i][0],d,h),tag(rows[j][0],d,h)));
       fixed.push_back(singleton[i]=-any(similar));
    }
    int obstruction=any(fixed);
    for(int t:occurs){
       vector<int> free;
       for(int h:types)free.push_back(both(tag(t,d,h),-present[h]));
       missing[t]=any(free);
       for(int u:occurs)if(lt(t,u)!=F)
         add({-missing[t],-pin(1-d,u,2,1),-(d?V[u][t]:V[t][u]),obstruction});
    }
    // (R5), second part: t replaces the start of a row that is not single. The conflict is at b.
    for(int i=0;i<K;i++){
       int b=rows[i][1],c=rows[i][2];
       for(int t:occurs)if(lt(t,b)!=F&&t!=c){
         vector<int> ban={singleton[i],-missing[t],-lt(t,b),-s[t][b][c]};
         for(int j=0;j<K;j++)if(i!=j&&eq[b][rows[j][1]]!=F&&t!=rows[j][2]){
             ban.push_back(both(singleton[j],both(eq[b][rows[j][1]],
               both(s[rows[j][0]][b][c],s[t][b][rows[j][2]]))));
         }
         row(ban);
       }
    }
    if(!(flags&32))continue;
    // (R6): cups that avoid the points of the single rows at the same position.
    int use[6][N]={},reach[6][N][N]={};
    for(int l=1;l<=5;l++)for(int b:occurs){
       vector<int> busy;
       for(int i=0;i<K;i++)busy.push_back(both(singleton[i],eq[b][rows[i][l]]));
       use[l][b]=any(busy);
       for(int a:occurs)if(lt(a,b)!=F){
          reach[l][a][b]=(l==1?both(missing[a],lt(a,b)):fresh());
          if(l==5)add({-reach[l][a][b],use[l][b],-pin(!d,b,2,1)});
       }
    }
    for(int l=1;l<=4;l++)for(int a:occurs)for(int b:occurs)if(lt(a,b)!=F)
      for(int c:occurs)if(lt(b,c)!=F&&lt(a,c)!=F)
        add({-reach[l][a][b],use[l][b],-lt(b,c),-s[a][b][c],reach[l+1][b][c]});
 }
}
