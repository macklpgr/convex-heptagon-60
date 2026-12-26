// Formulas 40 to 54: the pair 24, where the first last point comes before the last start, with the clauses (R1) to (R21).
//
//   five_apart OUTPUT.cnf 24 WORD      WORD = 11, 16, 61, 22, 27, 72, 33, 34, 35, 43, 44, 45, 53, 54 or 55:
//                                      two digits as in "Splitting the pairs 24, 43, 55 and 20"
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
#include "r10.hpp"
#include "r9.hpp"
#include "r12.hpp"
#include "r14.hpp"
#include "r17.hpp"
#include "r19.hpp"
#include "r13.hpp"
int main(int argc,char**argv){
 assert(argc==4);assert(atoi(argv[2])==24);mode=1438;
 setup(argv[2]);
 out=fopen(argv[1],"w");fprintf(out,"p cnf %12d %12d\n",0,0);bool shown=emit();assert(shown);fprintf(out,"1 0\n");
 order();ranks();edge();young();limits();protect();tighten(63);insider(63);circuit(63);connectcuts(64);fronts(2,4,3);outerfronts(0);nestedcuts(0);split31();splitcount(atoi(argv[3]));matrix();narrow(0);grids();bands();paths();
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,wrote);fclose(out);
 fprintf(stderr,"%d %d vars %d cls\n",mode,nv,nc);return 0;
}
