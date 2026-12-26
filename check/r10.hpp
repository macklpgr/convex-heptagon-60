// Clause (R10) and the position of the last start s and the first last point e:
// which = 0 for s < e, 1 for s = e, 2 for e < s.
// The last two arguments are the numbers of labels that are left on the two sides, after the payments. For a set
// of k rows with k+1 = leftCount+rightCount, (iii) and (iv) of the lemma are written too.
// Section "The formulas", "Further clauses for six pairs of lists", of the paper "Every 60 points contain a convex heptagon".
void fronts(int which,int leftCount,int rightCount) {
 auto a=[&](int i){return path0[i][0];};
 auto b=[&](int i){return path0[i][5];};
 vector<int> touch,apart;
 for(int j=0;j<K;j++)if(j+1<K){
    touch.push_back(eq[b(j)][a(K-1)]);apart.push_back(L[b(j)][a(K-1)]);
 }
 int equal=any(touch),separate=any(apart);
 if(which==0){add({-equal});add({-separate});}
 if(which==1){add({equal});add({-separate});}
 if(which==2)add({separate});
 if(which==3)add({equal,separate});
 for(int w=1;w<1<<K;w++){
    vector<int> set;
    for(int i=0;i<K;i++)if((w>>i)&1)set.push_back(i);
    if(set.size()<2)continue;
    vector<int> bad;
    int j=set.back();
    for(int i:set)if(i!=j)bad.push_back(-L[a(j)][b(i)]);
    int meet=-any(bad);
    int left[14]={},right[14]={};
    vector<int> dbls;
    for(int i:set){
       vector<int> loss[2];
       for(int k:set)if(k!=i){
          if(k>i)loss[0].push_back(I(a(i),a(k),0,3));
          loss[1].push_back(O(b(k),b(i),0,3));
       }
       left[i]=-any(loss[0]);right[i]=-any(loss[1]);
       add({-meet,left[i],right[i]});
       dbls.push_back(both(left[i],right[i]));
    }
    add({-meet,any(dbls)});
    for(int i:set)for(int k:set)if(i<k)add({-meet,left[i],right[k],L[b(k)][b(i)]});
    vector<int> presence;
    for(int d:{0,1})for(int h:types){
       vector<int> tags;
       for(int i:set)tags.push_back(tag(path0[i][5*d],d,h));
       presence.push_back(any(tags));
    }
    int score[9]={T,F,F,F,F,F,F,F,F};
    for(int h:presence)for(int u=(int)set.size()+1;u>0;u--)score[u]=any({score[u],both(score[u-1],h)});
    add({-meet,score[set.size()+1]});
    if(set.size()+1==leftCount+rightCount){
       for(int i:set)for(int k:set)if(i<k)add({-meet,-dbls[i],-dbls[k]});
       for(int t=0;t<n;t++){
          vector<int> afterAny,beforeAll;
          for(int l:set){
            afterAny.push_back(-L[t][b(l)]);beforeAll.push_back(L[b(l)][t]);
          }
          int ge=any(afterAny),le=-any(beforeAll);
          for(int i:set)if(t!=a(i)&&ok(a(i),t)){
            add({-meet,-left[i],L[a(j)][t],-I(a(i),t,0,3)});
            add({-meet,right[i],-le,-I(a(i),t,0,3)});
          }
          for(int i:set)if(t!=b(i)&&ok(t,b(i))){
            add({-meet,-right[i],-ge,-O(t,b(i),0,3)});
            add({-meet,left[i],L[t][a(j)],-O(t,b(i),0,3)});
          }
       }
       add({-meet,tag(a(j),0,33)});
       for(int i:set){
          vector<int> cl={-meet,tag(b(i),1,33)};
          for(int k:set)if(k!=i)cl.push_back(L[b(k)][b(i)]);
          row(cl);
       }
    }
 }
}
