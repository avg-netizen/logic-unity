from reach import Z, ONE, add as plus, rho, show
def nat(n): return (Z,)*n
W = (ONE,); W2 = (nat(2),); WW = (W,)
def fund(y, i):                        # fundamental sequence of a limit y
    h, e = y[:-1], y[-1]
    if e[-1] == Z: return h + (e[:-1],)*(i+1)
    return h + (fund(e, i),)
