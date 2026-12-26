// Formulas for the weight 45 with 27 points. Written by an AI system of Mack Grenfell (GPT-6 Codex). No person has checked it.
//
//   weight OUTPUT.cnf 27 3320,3330 3
//
// Arguments: number of points (without the four points of the cup after y), the unused small diagrams or "none", flags.
// Diagrams are written with the cup rank first. In the paper the cap rank comes first, so the two notations are transposes.
// Flags: 1 = no point ends five-chains of both signs, 2 = the bounds 23 and 25, 32 = print the variables for control.py.
// The flags 4, 8 and 16 are for other tests and are not used here. README.md explains the clauses.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <initializer_list>
#include <set>
#include <string>
#include <vector>
using namespace std;
constexpr int N=42, yes=1, no=-1;
int m,n,k,flags,vars=1,rows;
FILE *out;
int fresh(){return ++vars;}
void printlit(int x){
    unsigned z=x>0?x:-x;
    if(x<0)putc_unlocked('-',out);
    char a[12];int cnt=0;
    do{a[cnt++]=char('0'+z%10);z/=10;}while(z);
    while(cnt)putc_unlocked(a[--cnt],out);
    putc_unlocked(' ',out);
}
template<class T>void emit(const T&c){
    for(int x:c){assert(x);if(x==yes)return;}
    for(int x:c)if(x!=no)printlit(x);
    putc_unlocked('0',out);putc_unlocked(10,out);++rows;
}
void add(initializer_list<int> c){emit(c);}
int AND(int x,int y){
    if(x==no||y==no||x==-y)return no;
    if(x==yes||x==y)return y;
    if(y==yes)return x;
    int a=fresh();add({-a,x});add({-a,y});add({a,-x,-y});return a;
}
int OR(int x,int y){return -AND(-x,-y);}
int atleast(vector<int> seq,int need){
    if(need<=0)return yes;
    if(need>int(seq.size()))return no;
    vector<int> r(need+1,no);r[0]=yes;
    for(int a:seq)for(int j=need;j>=1;--j)r[j]=OR(r[j],AND(a,r[j-1]));
    return r[need];
}
using Part=array<int,4>;
vector<Part> small;
int decimal(Part p){return 1000*p[0]+100*p[1]+10*p[2]+p[3];}
bool le(Part x,Part y){for(int i=0;i<4;++i)if(x[i]>y[i])return false;return true;}
int cell[N][6][6],earlier[N][N],signs[N][N][N],finalX[N];
int rankbit[N][N][2][2][6],path4[N][N][2],leg[N][N][N][2];
int E(int i,int j){return earlier[i][j];}
int F(int i,int j,int c,int t){return rankbit[i][j][0][c][t];}
int G(int i,int j,int c,int t){return rankbit[i][j][1][c][t];}
int high(int i,int c){return c?cell[i][1][4]:cell[i][4][1];}
int h(int i,int c,int t){return c?cell[i][1][t]:cell[i][t][1];}
int turn(int i,int j,int z,int c=0){return c?-signs[i][j][z]:signs[i][j][z];}
void setup(string skip){
    set<int> omit;
    if(skip!="none"){
        size_t pos=0;
        while(pos<skip.size()){
            size_t q=skip.find(',',pos);
            int e=stoi(skip.substr(pos,q-pos));
            assert(e!=0&&e!=1000&&omit.insert(e).second);
            if(q==string::npos)break;
            pos=q+1;
        }
    }
    for(int a=0;a<=3;a++)for(int b=0;b<=a;b++)for(int c=0;c<=b;c++){
        Part p={a,b,c,0};
        if(!omit.count(decimal(p)))small.push_back(p);
    }
    sort(small.begin(),small.end(),[](Part a,Part b){
        int w=0;for(int j=0;j<4;j++)w+=a[j]-b[j];
        return w<0||(w==0&&a<b);
    });
    k=small.size();assert(k<=m&&n<=N&&k+omit.size()==20);
    for(int i=0;i<n;i++){
        earlier[i][i]=no;
        for(int j=i+1;j<n;j++){
            int a;
            if(i<2||j>=m||i>=k||(j<k&&le(small[i],small[j])))a=yes;
            else a=fresh();
            earlier[i][j]=a;earlier[j][i]=-a;
        }
        for(int r=1;r<=5;r++)for(int s=1;s<=5;s++)
            cell[i][r][s]=r==5||s==5?no:(i<k?(small[i][r-1]>=s?yes:no):fresh());
        for(int j=i+1;j<n;j++)for(int z=j+1;z<n;z++){
            int b=fresh();
            signs[i][j][z]=signs[i][z][j]=signs[j][i][z]=b;
            signs[j][z][i]=signs[z][i][j]=signs[z][j][i]=b;
        }
    }
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(E(i,j)!=no){
        for(int c:{0,1}){
            for(int d:{0,1})for(int t=1;t<=5;t++){
                bool allowed=t<=4&&(d||h(j,c,t)!=no);
                rankbit[i][j][d][c][t]=t==1?E(i,j):(allowed?fresh():no);
            }
            path4[i][j][c]=fresh();
        }
    }
}
void labels(){
    vector<int> last;
    for(int i=0;i<m;i++){
        finalX[i]=fresh();last.push_back(finalX[i]);
        for(int j=0;j<m;j++)if(i!=j)add({-finalX[i],E(j,i)});
        if(i>=k&&(flags&4))add({high(i,0),high(i,1)});
        if(flags&1)add({-high(i,0),-high(i,1)});
    }
    emit(last);
    for(int c:{0,1}){
        vector<int> tall;
        for(int i=k;i<m;i++)tall.push_back(high(i,c));
        if(flags&2)add({atleast(tall,m-(c?23:25))});
        if((flags&16)&&!c){
            int b=atleast(tall,m-22);
            for(int i=0;i<m;i++)add({-finalX[i],high(i,0),high(i,1),b});
        }
    }
    for(int i=0;i<n;i++){
        for(int r=1;r<=4;r++)for(int s=1;s<=4;s++){
            int t=cell[i][r][s];
            add({-cell[i][r+1][s],t});add({-cell[i][r][s+1],t});
            if(t==no)continue;
            vector<int> clause={-t,cell[i][r+1][s],cell[i][r][s+1]};
            for(int j=0;j<n;j++)if(E(j,i)!=no&&cell[j][r][s]!=yes){
                int a=AND(F(j,i,0,r),F(j,i,1,s));
                if(a!=no)clause.push_back(a);
            }
            emit(clause);
        }
        for(int j=0;j<n;j++)if(E(i,j)!=no){
            int e=E(i,j);vector<int> diff={-e};
            for(int r=1;r<=4;r++)for(int s=1;s<=4;s++){
                int a=F(i,j,0,r),b=F(i,j,1,s);
                add({-a,-b,cell[j][r][s]});
                add({-e,-cell[i][r][s],F(i,j,0,r+1),F(i,j,1,s+1)});
                int d=AND(cell[j][r][s],-cell[i][r][s]);
                if(d!=no)diff.push_back(d);
            }
            emit(diff);
            for(int c:{0,1}){
                if(flags&8 && j<m)add({-e,-high(j,c),G(i,j,1-c,2)});
                for(int t=2;t<=4;t++){
                    add({-F(i,j,c,t),F(i,j,c,t-1)});
                    add({-G(i,j,c,t),G(i,j,c,t-1)});
                    add({-F(i,j,c,t),-G(i,j,c,6-t)});
                    add({-F(i,j,c,t),h(i,c,t-1)});
                    add({-F(i,j,c,t),h(j,c,t)});
                    add({-e,-h(i,c,t-1),F(i,j,c,t),F(i,j,1-c,2)});
                }
            }
            for(int z=0;z<n;z++)if(z!=i&&E(j,z)!=no)add({-e,-E(j,z),E(i,z)});
        }
    }
}


// An edge gets an exact incoming rank from one of its predecessors.
void propagation(){
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(E(i,j)!=no){
        for(int c:{0,1})for(int r=2;r<=4;r++)if(F(i,j,c,r)!=no){
            vector<int> support={-F(i,j,c,r)};
            for(int u=0;u<n;u++)if(u!=j&&E(u,i)!=no&&E(u,j)!=no)
                support.push_back(AND(F(u,i,c,r-1),turn(u,i,j,c)));
            emit(support);
        }
        for(int z=0;z<n;z++)if(E(i,z)!=no&&E(j,z)!=no){
            int a=E(i,j),b=E(j,z);
            if(j>=m){
                add({-a,-b,-(i<m?finalX[i]:yes),turn(i,j,z)});
            }
            for(int c:{0,1}){
                int v=turn(i,j,z,c);
                leg[i][j][z][c]=fresh();
                for(int r=1;r<=4;r++){
                    add({-v,-b,-F(i,j,c,r),F(j,z,c,r+1)});
                    add({-v,-a,-G(j,z,c,r),G(i,j,c,r+1)});
                    if(r==1)continue;
                    add({-v,-b,-F(i,j,c,r),F(i,z,c,r)});
                    add({-v,-a,-G(j,z,c,r),G(i,z,c,r)});
                    add({v,-a,-b,-F(i,z,c,r),F(i,j,c,r)});
                    add({v,-a,-b,-G(i,z,c,r),G(j,z,c,r)});
                }
            }
        }
    }
    for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(E(i,j)!=no){
        add({-E(i,j),-finalX[j],-turn(i,j,m)});
    }
}
void packets(){
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(E(i,j)!=no)
     for(int a=0;a<n;a++)if(E(i,a)!=no&&E(j,a)!=no)
      for(int b=0;b<n;b++)if(E(i,b)!=no&&E(j,b)!=no&&E(a,b)!=no){
        int p=-E(i,j),q=-E(j,a),r=-E(a,b);
        int t=turn(i,j,a),u=turn(i,j,b),v=turn(i,a,b),w=turn(j,a,b);
        for(int f:{1,-1}){
            // If the first and last signs agree they force both inside.
            // Otherwise only the reverse switch in the middle needs excluding.
            add({p,q,r,-f*t,-f*w,f*u});add({p,q,r,-f*t,-f*w,f*v});
            add({p,q,r,-f*t,f*u,-f*v});
            add({p,q,r,-f*u,f*v,-f*w});
            int c=f<0;
            // Four chains share just endpoints. A fifth edge-extension
            // in that colour precludes a four-chain of the other colour.
            int h=leg[i][a][b][c];
            add({p,q,r,-f*t,-f*w,h});
            add({-leg[i][j][a][c],r,-f*w,-path4[i][b][1-c]});
        }
      }
    for(int i=0;i<n;i++)for(int a=0;a<n;a++)if(E(i,a)!=no)
     for(int b=0;b<n;b++)if(E(i,b)!=no&&E(a,b)!=no)
      for(int c:{0,1})add({-leg[i][a][b][c],path4[i][b][c]});
}
int main(int argc,char**argv){
    assert(argc==5);
    m=atoi(argv[2]);n=m+4;flags=atoi(argv[4]);assert(n<=N);
    out=fopen(argv[1],"wb");assert(out);
    fprintf(out,"p cnf %12d %12d\n1 0\n",0,0);rows=1;
    setup(argv[3]);labels();propagation();packets();
    if(flags&32){
        // Diagnostic variable map for direct control witnesses.
        for(int i=0;i<n;i++){
            for(int j=0;j<n;j++)if(E(i,j)!=no)fprintf(stderr,"o %d %d %d\n",i,j,E(i,j));
            for(int j=i+1;j<n;j++)for(int z=j+1;z<n;z++)fprintf(stderr,"t %d %d %d %d\n",i,j,z,turn(i,j,z));
        }
    }
    assert(!ferror(out));rewind(out);
    fprintf(out,"p cnf %12d %12d\n",vars,rows);
    int rc=fclose(out);assert(rc==0);
    fprintf(stderr,"x=%d named=%d columns=%d clauses=%d\n",m,k,vars,rows);
    return 0;
}
