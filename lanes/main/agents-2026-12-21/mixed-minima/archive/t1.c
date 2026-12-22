#include "laver.h"
int main(int argc,char**argv){
  int n=atoi(argv[1]); build(n);
  fprintf(stderr,"N=%d pool=%llu avg period=%.2f\n",n,(unsigned long long)poolsz,(double)poolsz/M);
  // sanity: period of 1
  printf("period of 1: %u\n",per[1]);
  return 0;
}
