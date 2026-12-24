/* Laver tables: residues of u_0 = 1, u_{i+1} = 1*u_i in the table with N = 2^n elements. kappa_i >= n iff u_i = N. */
#include <stdio.h>
#include <stdlib.h>
int main(int c, char **v){
  for(int n=1;n<=atoi(v[1]);n++){
    long N=1L<<n, cap=64L*N+1024, used=0; int *pool=malloc(cap*sizeof(int)); long *st=malloc((N+2)*sizeof(long)); int *p=malloc((N+2)*sizeof(int));
    #define V(a,b) ((a)==N ? (b) : pool[st[a]+(((b)-1)%p[a])])
    for(long a=N-1;a>=1;a--){ st[a]=used; long x=a+1; p[a]=0;
      for(;;){ if(used>=cap){printf("cap\n");return 1;} pool[used++]=x; p[a]++; if(x==N)break; x=V(x,a+1); } }
    printf("n=%d N=%ld u:",n,N); long u=1; for(int i=0;i<=5;i++){ printf(" %ld%s",u,u==N?"(last)":""); u=V(1L,u);} printf("\n"); fflush(stdout);
    free(pool);free(st);free(p); }
}
