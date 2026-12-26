// Formulas 73 to 80 and 92 to 99: the pairs 43 and 55, where six labels are left, with the clauses (R1) to (R21).
//
//   five_six OUTPUT.cnf KEY WORD       KEY = 43 or 55. WORD = 1: the last start is equal to the first last point.
//                                      WORD = 11, 16, 61, 22, 27, 72 or 77: two digits as in "Splitting the pairs 24, 43, 55 and 20"
//
// The clauses are explained in "Further clauses for six pairs of lists", (1) to (6) in "Formulas 15 to 107".
// "Section" refers to the paper "Every 60 points contain a convex heptagon".
#define main five_main
#include "five.cpp"
#undef main
#include "r1.hpp"
#include "r3.hpp"
#include "r5.hpp"
#include "r7.hpp"
#include "r10_six.hpp"
#include "r9.hpp"
#include "r12.hpp"
#include "r14.hpp"
#include "r17.hpp"
#include "r19.hpp"
#include "r13.hpp"
int main(int argc,char**argv){
 assert(argc==4);assert(atoi(argv[2])==43||atoi(argv[2])==55);mode=1438;
 setup(argv[2]);
 out=fopen(argv[1],"w");fprintf(out,"p cnf %12d %12d\n",0,0);bool shown=emit();assert(shown);fprintf(out,"1 0\n");
 order();ranks();edge();young();limits();protect();tighten(63);insider(63);circuit(63);connectcuts(64);int k=atoi(argv[3]);assert(k==1||k>=10);
 fronts(k==1?1:2,3,3);outerfronts(0);nestedcuts(0);split31();
 if(k!=1)splitcount(k);
 matrix();narrow(0);grids();bands();paths();
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,wrote);fclose(out);
 fprintf(stderr,"%d %d vars %d cls\n",mode,nv,nc);return 0;
}
