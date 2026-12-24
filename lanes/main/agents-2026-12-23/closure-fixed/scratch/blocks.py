# points w^2*a + w*b as pairs (a,b); difference: (a'-a, b') if a'>a, else (0,b'-b); lexicographic order = order of ordinals.
def pts(n1,n2,D): return [(0,k) for k in range(5)]+[(1,0),(1,n1),(1,n1+n2)]+[(2,4*k) for k in range(5)]+[(3,0),(3,D)]
def d(p,q): return (q[0]-p[0],q[1]) if q[0]>p[0] else (0,q[1]-p[1])
x=pts(6,11,11); y=pts(7,10,10); n=len(x)
P=[(i,j) for i in range(n) for j in range(i,n)]
print(n,'same type:',all((d(x[i],x[j])<=d(x[k],x[l]))==(d(y[i],y[j])<=d(y[k],y[l])) for i,j in P for k,l in P))
z=list(map(min,x,y)); print('min has the type:',all((d(x[i],x[j])<=d(x[k],x[l]))==(d(z[i],z[j])<=d(z[k],z[l])) for i,j in P for k,l in P))
print(d(z[5],z[7]),d(z[8],z[12]))
