#include "lav.hpp"
// N=3Q: q=per S_Q, r=per S_2Q, x=1*(q-1) in S_3Q, predicted period from the block of x
int main(){for(int m=3;m<=20;m++){int Q=1<<m;int q,r;{Table t(Q);q=t.per(1);}{Table t(2*Q);r=t.per(1);}Table t(3*Q);int x=t.T(1,q-1);int blk=(x+2)/Q;bool ok=(x+2)%Q==0;
 int pred= blk==3?q:blk==2?2*q:(m%2==0?q:q+r);printf("m=%d q=%d r=%d per=%d x=%dQ%+d land@q=%d pred=%d %s\n",m,q,r,t.per(1),blk,x-blk*Q,t.T(1,q)/Q,pred,ok&&pred==t.per(1)?"ok":"FAIL");}}
