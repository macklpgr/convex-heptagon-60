// Formulas 19 and 37: as five.cpp, with the clauses (R1) to (R6).
//
//   five_basis OUTPUT.cnf KEY 63       KEY = 5 or 23, as in five.cpp. 63 is the sum of 1 for (R1), 2 for (R2), 4 for (R3),
//                                      8 for (R4), 16 for (R5) and for the two maxima in (R1), 32 for (R6)
//
// The clauses are explained in "Further clauses for six pairs of lists", (1) to (6) in "Formulas 15 to 107".
// "Section" refers to the paper "Every 60 points contain a convex heptagon".
#define main five_main
#include "five.cpp"
#undef main
#include "r1.hpp"
#include "r3.hpp"
#include "r5.hpp"
int main(int argc,char**argv){
 assert(argc==4);mode=1438;
 setup(argv[2]);
 out=fopen(argv[1],"w");fprintf(out,"p cnf %12d %12d\n",0,0);bool shown=emit();assert(shown);fprintf(out,"1 0\n");
 order();ranks();edge();young();limits();protect();tighten(atoi(argv[3]));insider(atoi(argv[3]));circuit(atoi(argv[3]));paths();
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,wrote);fclose(out);
 fprintf(stderr,"%d %d vars %d cls\n",mode,nv,nc);return 0;
}
