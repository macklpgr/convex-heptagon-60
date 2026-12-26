// tac proof.lrat | used M > ids : numbers of the original clauses (1..M) that the refutation needs
#include <bits/stdc++.h>
using namespace std;int main(int c,char**v){long M=atol(v[1]);vector<bool>u(M+1);unordered_set<long>w;bool on=false;string l;while(getline(cin,l)){char*p=(char*)l.c_str();long id=strtol(p,&p,10);while(*p==' ')p++;if(*p=='d')continue;bool empty=(p[0]=='0'&&(p[1]==' '||!p[1]));if(!on){if(!empty)continue;on=true;}else{auto it=w.find(id);if(it==w.end())continue;w.erase(it);}
 for(;;){long x=strtol(p,&p,10);if(!x)break;}for(;;){long x=strtol(p,&p,10);if(!x)break;x=labs(x);if(x<=M)u[x]=true;else w.insert(x);}}
 long n=0;for(long i=1;i<=M;i++)if(u[i]){printf("%ld\n",i);n++;}fprintf(stderr,"used %ld of %ld, open %zu\n",n,M,w.size());return on&&w.empty()?0:1;}
