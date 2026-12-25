/* Row 1 of the Laver table with N = 2^n elements. Rows are computed from a = N down to 1: a*1 = a+1, a*(k+1) = (a*k)*(a+1); each row increases up to N and is then periodic. */
#include <stdio.h>
#include <stdlib.h>
int main(int c, char **v){
  for(int n=1;n<=atoi(v[1]);n++){
    long N=1L<<n, cap=64L*N+1024, used=0; int *pool=malloc(cap*sizeof(int)); long *st=malloc((N+2)*sizeof(long)); int *p=malloc((N+2)*sizeof(int));
    /* row N is the identity */
    #define V(a,b) ((a)==N ? (b) : pool[st[a]+(((b)-1)%p[a])])
    for(long a=N-1;a>=1;a--){ st[a]=used; long x=a+1; p[a]=0;
      for(;;){ if(used>=cap){printf("cap\n");return 1;} pool[used++]=x; p[a]++; if(x==N)break; long y=V(x,a+1); x=y; } }
    printf("n=%d period of 1: %d ; 1*1=%d 1*2=%d\n",n,p[1],pool[st[1]],(int)V(1L,2L)); fflush(stdout);
    free(pool);free(st);free(p); }
}
