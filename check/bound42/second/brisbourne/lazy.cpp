// lazy base.cnf poolfile tag maxsec : reads lines "name unit unit ..." on stdin. For each piece grows a subset of the clauses of base.cnf (never anything else)
// until subset + units is unsatisfiable, or the full formula is satisfied. Writes tag.<name>.ids (clause numbers) and a line of status.
#include <cadical.hpp>
#include <bits/stdc++.h>
#include <fcntl.h>
#include <unistd.h>
using namespace std;struct Tm:CaDiCaL::Terminator{double end;bool terminate()override{return clock()/(double)CLOCKS_PER_SEC>end;}};
int main(int c,char**v){FILE*f=fopen(v[1],"r");vector<int>L;vector<long>S;long V,M;if(fscanf(f,"p cnf %ld %ld",&V,&M)!=2)return 1;L.reserve(80000000);S.push_back(0);
 {string b(1<<26,0);long cur=0;int sg=1;bool in=false;size_t k;while((k=fread(&b[0],1,b.size(),f))>0)for(size_t i=0;i<k;i++){char ch=b[i];if(ch=='-')sg=-1;else if(ch>='0'&&ch<='9'){cur=cur*10+ch-'0';in=true;}else if(in){if(cur)L.push_back(sg*(int)cur);else S.push_back(L.size());cur=0;sg=1;in=false;}}}
 if((long)S.size()!=M+1){fprintf(stderr,"clause count\n");return 1;}double lim=atof(v[4]);string line;mt19937 g(1);
 while(getline(cin,line)){stringstream q(line);string nm;q>>nm;vector<int>U;int x;while(q>>x)U.push_back(x);if(!getenv("ONLY")){int fd=open(("claim/"+nm).c_str(),O_CREAT|O_EXCL|O_WRONLY,0644);if(fd<0)continue;close(fd);}double t0=clock()/(double)CLOCKS_PER_SEC;vector<char>in(M,0);{ifstream p(v[2]);long i;while(p>>i)if(i>=1&&i<=M)in[i-1]=1;}
  CaDiCaL::Solver s;s.set("quiet",1);s.set("seed",17);Tm tm;tm.end=t0+lim;s.connect_terminator(&tm);auto put=[&](long i){for(long k=S[i];k<S[i+1];k++)s.add(L[k]);s.add(0);};long n0=0,n=0;in[0]=1;for(long i=0;i<M;i++)if(in[i]){put(i);n0++;}n=n0;for(int u:U){s.add(u);s.add(0);}
  if(getenv("ONLY"))s.set("quiet",1);int r=0,it=0;vector<char>val(V+1);for(;;it++){r=s.solve();if(r!=10)break;for(int k=1;k<=V;k++)val[k]=k<=s.vars()?s.val(k)>0:0;vector<long>bad;for(long i=0;i<M;i++){bool ok=false;for(long k=S[i];k<S[i+1]&&!ok;k++){int l=L[k];ok=l>0?val[l]:!val[-l];}if(!ok)bad.push_back(i);}
    if(bad.empty())break;static size_t cap=getenv("CAP")?atoi(getenv("CAP")):15000;if(bad.size()>cap){shuffle(bad.begin(),bad.end(),g);bad.resize(cap);}for(long i:bad){in[i]=1;put(i);n++;}}
  double t=clock()/(double)CLOCKS_PER_SEC-t0;if(r==20){string idf=string(v[3])+"."+nm+".ids";{ofstream o(idf);for(long i=0;i<M;i++)if(in[i])o<<i+1<<"\n";}
   string us;for(int u:U)us+=to_string(u)+" ";string b=v[1];b=b.substr(0,b.size()-4);string cmd="./fin.sh "+b+" "+v[2]+" "+nm+" \""+us+"\" "+idf;if(!getenv("ONLY")&&system(cmd.c_str()))fprintf(stderr,"fin %s\n",nm.c_str());}
  printf("%s %s start %ld end %ld rounds %d time %.1f\n",nm.c_str(),r==20?"UNSAT":(r==10?"SAT-FULL":"none"),n0,n,it,t);fflush(stdout);s.disconnect_terminator();}
}
