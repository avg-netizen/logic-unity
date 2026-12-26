# NOTE 4.2: f = shift by 1/a, g = shift by 1/b conjugated by a hyperbolic translation of length d; f^a = g^b = shift by 1.
# Translation number of f g for several d.
import cmath,math
def h(x,s):                      # lift of the boundary map z -> (z+s)/(1+s z)
    n=math.floor(x+.5); z=cmath.exp(2j*math.pi*(x-n)); w=(z+s)/(1+s*z)
    return n+cmath.phase(w)/(2*math.pi)
for a,b in [(2,2),(2,3),(3,3),(2,5)]:
    row=[]
    for d in (0,.3,.6,.9,1.2,1.5,2,3,4):
        s=math.tanh(d/2); x=0.1; N=4000
        for _ in range(N): x=h(h(x,-s)+1/b,s)+1/a
        row.append(round((x-.1)/N,3))
    print(a,b,row)
