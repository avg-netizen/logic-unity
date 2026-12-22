#include "laver.h"
int main(int argc,char**argv){
  int n=atoi(argv[1]); build(n);
  u32 c=mul(14,14), w=mul(c,14);
  printf("N=%d 14*14=%u (2^16-16=%u) (14*14)*14=%u (2^16-2=%u) 14*15=%u\n",N,c,65520u,w,65534u,mul(14,15));
  // left powers of 14
  u32 x=14; printf("left powers of 14:"); for(int i=1;i<=8;i++){ printf(" %u",x); x=mul(x,14);} printf("\n");
  // rows: actions of some words
  u32 ws[]={14,c,w,65534u,12,13,7,8,11};
  for(int k=0;k<9;k++){ u32 a=ws[k]; if(a>M) continue; printf("%u: o=%d |",a,v2(per[a])); for(int xx=0;xx<N;xx++){int y=act(a,xx); if(y>=N){printf(" ..");break;} else printf(" %d",y);} printf("\n"); }
  // 12*c for small c ; 7*c
  printf("row 7:"); for(int i=1;i<=4;i++) printf(" %u",mul(7,i)); printf("\nrow 11:"); for(int i=1;i<=4;i++) printf(" %u",mul(11,i));
  printf("\nrow 12:"); for(int i=1;i<=16;i++) printf(" %u",mul(12,i));
  printf("\nrow 13:"); for(int i=1;i<=8;i++) printf(" %u",mul(13,i));
  printf("\nrow 14:"); for(int i=1;i<=20;i++) printf(" %u",mul(14,i)); printf("\n");
  return 0;
}
