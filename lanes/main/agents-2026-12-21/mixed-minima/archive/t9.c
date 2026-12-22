#include "laver.h"
static void show(u32 a){ printf("%7u (0x%05x): o=%2d |",a,a,v2(per[a])); for(int xx=0;xx<N;xx++){int y=act(a,xx); if(y>=N){printf(" ..");break;} else printf(" %d",y);} printf("\n"); }
int main(int argc,char**argv){
  int n=atoi(argv[1]); build(n);
  printf("15*16=%u 240*16=%u 240*15=%u 15*15=%u 254*241=%u 255*15=%u 3855*15=%u\n",mul(15,16),mul(240,16),mul(240,15),mul(15,15),mul(254,241),mul(255,15),mul(3855,15));
  show(256); show(16); show(mul(15,16)); show(254); show(255);
  printf("row 15: "); for(int i=1;i<=40;i++) printf("%u ",mul(15,i)); printf("\n");
  printf("row 240: "); for(int i=1;i<=20;i++) printf("%u ",mul(240,i)); printf("\n");
  printf("row 0xFFF0: "); for(int i=1;i<=20;i++) printf("%u ",mul(0xFFF0,i)); printf("\n");
  printf("row 0xF00: "); for(int i=1;i<=20;i++) printf("%u ",mul(0xF00,i)); printf("\n");
  return 0;
}
