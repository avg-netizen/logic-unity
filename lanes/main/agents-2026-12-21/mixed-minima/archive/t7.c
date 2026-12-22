#include "laver.h"
static u32 hq(u32 r){ u32 x=0; for(int i=0;i<8;i++) if(r>>i&1) x|=15u<<(4*i); return x; }
static void show(u32 a){ printf("%7u (0x%05x): o=%2d |",a,a,v2(per[a])); for(int xx=0;xx<N;xx++){int y=act(a,xx); if(y>=N){printf(" ..");break;} else printf(" %d",y);} printf("\n"); }
int main(int argc,char**argv){
  int n=atoi(argv[1]); build(n);
  printf("h(r) rows:\n"); for(u32 r=1;r<=15;r++) show(hq(r));
  printf("240+c:\n"); for(u32 c=1;c<=15;c++) show(240+c);
  printf("0xFFF0+c:\n"); for(u32 c=1;c<=15;c++) show(0xFFF0+c);
  printf("0xF00+c*16:\n"); for(u32 c=1;c<=15;c++) show(0xF00+16*c);
  printf("left powers 1..16:\n"); for(u32 c=1;c<=16;c++) show(c);
  return 0;
}
