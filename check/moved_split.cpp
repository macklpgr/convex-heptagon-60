// Formulas 131 to 139: the pair 20 in the moved order M, as moved.cpp, with the clauses (R1) to (R21) and (12).
//
//   moved_split OUTPUT.cnf 20 WORD     WORD = 0: all starts before all last points of the paths. WORD = 1: the last start is
//                                      equal to the first last point. WORD = 11, 16, 61, 22, 27, 72 or 77:
//                                      two digits as in "Splitting the pairs 24, 43, 55 and 20"
//
// The clauses are explained in "Formulas 112 to 197", (R1) to (R21) in "Further clauses for six pairs of lists".
// "Section" refers to the paper "Every 60 points contain a convex heptagon".
#define main moved_main
#include "moved.cpp"
#undef main
#include "r1.hpp"
#include "r3.hpp"
#include "r5.hpp"
#include "r7.hpp"
#include "r10.hpp"
#include "r9.hpp"
#include "r12.hpp"
#include "r14.hpp"
#include "r17.hpp"
#include "r19.hpp"
#include "r13.hpp"
int main(int argc,char**argv){
 assert(argc==4);assert(atoi(argv[2])==20);mode=1422;
 setup(argv[2]);anchors();
 assert((charge[0]==vector<int>{11,21} && charge[1]==vector<int>{21,31}));
 out=fopen(argv[1],"w");assert(out);fprintf(out,"p cnf %12d %12d\n",0,0);
 bool shown=emit();assert(shown);fprintf(out,"1 0\n");
 order();ranks();edge();young();limits();protect();roots();
 tighten(63);insider(63);circuit(63);connectcuts(64);
 int k=atoi(argv[3]);assert(k==0||k==1||k>=10);
 fronts(k<2?k:2,4,3);outerfronts(0);nestedcuts(0);split31();
 if(k>=10)splitcount(k);
 matrix();narrow(0);grids();bands();
 // Clause (12)
 for(int j=0;j<K;j++){
    auto &p=path0[j];
    for(int i=0;i<2;i++)add({s[LL[i]][p[4]][p[5]]});
    for(int i=0;i<3;i++)add({s[p[0]][p[1]][RR[i]]});
 }
 paths();
 assert(!ferror(out));fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,wrote);
 int rc=fclose(out);assert(rc==0);
 fprintf(stderr,"%d %d vars %d cls\n",mode,nv,nc);return 0;
}
