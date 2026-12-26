// Clauses (R14), (R15) and (R16), in matrix(), and the cases with e < s, in splitcount(). The first digit of the branch
// describes the number of starts after some last point, the second one the number of last points before some start.
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
// Digits 1 to 5: this number. 6: at least 2. 7: at least 3. The digits 0, 8 and 9 are not used in the paper.
int cards[2][8];
void splitcount(int branch) {
 for(int d:{0,1}){
    auto lt=[&](int i,int j){return d?L[j][i]:L[i][j];};
    int &zero=cards[d][0]; zero=T;
    for(int j=1;j<=K;j++)cards[d][j]=F;
    for(int i=0;i<K;i++){
       vector<int> lasts;
       for(int k=0;k<K;k++)lasts.push_back(lt(path0[k][5-5*d],path0[i][5*d]));
       int beyond=any(lasts);
       for(int j=K;j>=1;j--)
          cards[d][j]=any({cards[d][j],both(cards[d][j-1],beyond)});
    }
    add({cards[d][1]});add({-cards[d][6]});
    int digit=(d==0?branch/10:branch%10);
    assert(digit<=9);
    if(digit>0&&digit<=5){add({cards[d][digit]});add({-cards[d][digit+1]});}
    if(digit==6||digit==7)add({cards[d][digit-4]});
    if(digit==8||digit==9)add({-cards[d][digit-5]});
 }
}
// e is a last point and y a start of rows, with e < y.
void matrix() {
 auto a=[&](int i){return path0[i][0];};
 auto b=[&](int i){return path0[i][5];};
 for(int i=0;i<K;i++)for(int j=1;j<K;j++)if(ok(b(i),a(j))){
   int e=b(i),y=a(j),c=L[e][y];
   int up=I(e,y,0,2),down=O(e,y,0,2);
   add({-c,up,down});
   add({-c,up,tag(e,0,22)});add({-c,down,tag(y,1,22)});
   add({-c,up,I(e,y,1,3)});add({-c,down,O(e,y,1,3)});
   add({-c,up,pin(0,y,1,3)});add({-c,down,pin(1,e,1,3)});
   add({-c,-tag(e,1,31),-tag(y,0,31)});
   add({-c,-tag(y,0,31),-up});add({-c,-tag(e,1,31),-down});
   add({-c,-tag(y,0,31),tag(e,0,22)});
   add({-c,-tag(e,1,31),tag(y,1,22)});
   int sides[2][6]={},earlier[2][6]={};
   for(int d:{0,1}){
      auto lt=[&](int t,int u){return d?L[u][t]:L[t][u];};
      auto ii=[&](int t,int u,int k,int r){return d?O(u,t,k,r):I(t,u,k,r);};
      int x=d?y:e,s0=d?e:y;
      for(int k=0;k<K;k++){
         int w=d?b(k):a(k);
         if(lt(s0,w)==F)continue;
         int arc=s[x][s0][w],g=both(c,lt(s0,w));
         sides[d][k]=arc;earlier[d][k]=g;
         // D(x,s0)>=3 forces the next turn positive.
         add({-g,-ii(x,s0,1,3),arc});
         // Conversely a negative turn forces height three at w,
         // then no further start can turn negatively.
         add({-g,arc,pin(d,w,1,3)});
         add({-g,arc,ii(s0,w,1,3)});
         add({-g,arc,-pin(d,x,2,2),ii(x,s0,0,3)});
         for(int t=0;t<K;t++){
            int v=d?b(t):a(t);
            if(v==s0||lt(w,v)==F)continue;
            add({-g,arc,-lt(w,v),s[s0][w][v]});
            add({-g,arc,-lt(w,v),-ii(s0,w,0,2),ii(w,v,0,3)});
         }
      }
   }
   for(int k=0;k<K;k++)if(earlier[0][k])
    for(int l=0;l<K;l++)if(earlier[1][l]){
      int w=a(k),v=b(l);
      int g=both(earlier[0][k],earlier[1][l]);
      int c1=sides[1][l],c2=sides[0][k];
      add({-g,c1,c2});
      for(int d=1;d<=4;d++){
         add({-g,-I(e,y,0,d),-O(e,y,0,d),O(v,e,0,d+1),I(y,w,0,d+1)});
         add({-g,-I(v,e,0,d),-O(y,w,0,d),I(e,y,0,d+1),O(e,y,0,d+1)});
      }
      for(int h=1;h<=4;h++)add({-g,-c1,-c2,-I(v,e,0,h),-O(y,w,0,5-h)});
    }
 }
}
