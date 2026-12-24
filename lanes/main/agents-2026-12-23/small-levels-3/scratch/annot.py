# annotate nested quantifier relations with their types: arity counts up inside one proof step
import re,sys
p=sys.argv[1];s=open(p).read()
out=[];lev=None;ar=None
start={'dl_nd':('Lev V (Order.succ d)',2),'dl_gd':('Lev V (Order.succ d)',2),'dl_lt':('Lev V (Order.succ d)',2),'dl_rc':('Lev V (Order.succ d)',1),'dl_ev':('Lev V d',1),'exists_part':('Lev V d',1),'dl_code':('Lev V (Order.succ d)',1),'dl_sat':('Lev V (Order.succ d)',2),'truth_mem':('Lev V (Order.succ d)',1),'truth_not':('Lev V d',1)}
cur=None
for l in s.split('\n'):
    m=re.match(r'theorem (\S+)',l)
    if m: cur=start.get(m[1])
    if cur:
        def f(m):
            global ar
            r=f'Df.{m[1]} (Q := fun (v : Fin {ar} → {cur[0]}) ({m[2]} : {cur[0]}) =>'
            ar+=1; return r
        if re.search(r'\b(refine|exact|obtain)\b',l) and not re.match(r'\s*\(',l): ar=cur[1]
        l=re.sub(r'Df\.(ex|all) \(Q := fun v (\w+) =>',f,l)
    out.append(l)
open(p,'w').write('\n'.join(out))
