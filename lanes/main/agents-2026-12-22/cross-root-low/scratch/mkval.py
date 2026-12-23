import re
src=open('/home/other/.cache/logic-unity-src/PointerCoverExactCompare.lean').read().split('\n')
L=lambda a,b:'\n'.join(src[a-1:b])
def cut(start,stop):   # text from the line containing start up to the line before stop
    a=next(i for i,l in enumerate(src) if l.startswith(start)); b=next(i for i,l in enumerate(src) if i>a and l.startswith(stop)); return '\n'.join(src[a:b])
body1=L(55,64)+'\n\n'+cut('/-- Compare two CNF head','/-- Ordering for')+'\n'+cut('/-- Ordering for','/-! Fuelled')+'\n'+L(90,167)+'\n'+cut('/-- Compare two CNF exponents','/-- Compile a `Script`')
body2=cut('mutual\n'.strip(),'zzz') if False else ''
i=[k for k,l in enumerate(src) if 'Ordinal evaluation of a normalized `Expr`' in l][0]
j=[k for k,l in enumerate(src) if l.startswith('/-- Key section lemma')][0]
body3='\n'.join(src[i-1:j])
i=[k for k,l in enumerate(src) if l.startswith('/-- Unified correctness')][0]
j=[k for k,l in enumerate(src) if l.startswith('/-- Helper: for any `n : ℕ` and `0 < β`')][0]
body4='\n'.join(src[i:j])
i=[k for k,l in enumerate(src) if l.startswith('theorem cnfVal_le_mul_len')][0]
j=[k for k,l in enumerate(src) if l.startswith('theorem scriptToCnf_spec')][0]
body5='\n'.join(src[i:j])
b='\n'.join([body1,'noncomputable section\nset_option maxHeartbeats 1600000\nvariable {T S : ℕ → Pat} {F G : K → K}\n',body3,body4,body5])
b=re.sub(r'\bExpr\.(wt|val|WF|val_ge_coreBound|val_pos|val_eps|val_add_principal|move|seed)\b',r'Ex.\1',b)
b=re.sub(r'\bOption Expr\b','Option (Ex L)',b); b=re.sub(r'\bExpr\b','Ex L',b)
b=re.sub(r'\bCnf\b','Sm L',b)
for a,c in [('cmpExprFuel','cmpXF'),('cmpCnfExprFuel','cmpSXF'),('cmpCnfFuel','cmpSF'),('cmpExpr_spec','cmpX_spec'),('cmpExpr','cmpX'),('cmpOptExp','cmpDX'),('cnfAddOnto','smAddOnto'),('cnfAdd','smAdd'),('cnfMulPow','smMul'),('cnfWt','smWt'),('cnfVal','smVal'),('cnfChain','smChain'),('cnfAllWF','smAllWF'),('cnfSorted','smSorted'),('cnfIsNilOrd','smNil'),('cmpFuel_correct','cmpXF_correct'),('cmpHead','cmpHeadX'),('optExp','digExp'),('optWF','digWF')]:
    b=b.replace(a,c)
open('/tmp/claude-1002/s/862958720427/scratchpad/val_body.lean','w').write(b)
