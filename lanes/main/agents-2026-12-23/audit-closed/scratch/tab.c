/* tab.c N: the Laver table A_N by its recursion (a*1 = a+1, a*(b+1) = (a*b)*(a+1)), full table. Names: k stands for 2^k; v = exponent of 2.
   For each a < 2^N: crit = v(a), image of name k = v(a * 2^k); the value N means "N or more". Prints the distinct maps. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int c,char**v){int N=atoi(v[1]);uint32_t M=1u<<N;uint16_t*T=malloc((size_t)(M+1)*(M+1)*2);
#define t(a,b) T[(size_t)(a)*(M+1)+(b)]
 for(uint32_t b=1;b<=M;b++)t(M,b)=b;
 for(uint32_t a=M-1;a>=1;a--){t(a,1)=a+1;for(uint32_t b=1;b<M;b++)t(a,b+1)=t(t(a,b),a+1);}
 for(uint32_t a=1;a<=M;a++){printf("%d",__builtin_ctz(a));for(int k=0;k<N;k++)printf(" %d",__builtin_ctz((unsigned)t(a,1u<<k)));puts("");}
 return 0;}
