"""Emit a five-row, five-separator rank certificate for binary zero squared."""
from pathlib import Path
import json,sys
from rank_paths import leanword
from mixed_flow import path_between,NAMES
from rewriting import RULES
root=Path(__file__).resolve().parent
dat=json.loads((root/'square-line-core-0.json').read_text())
print('import LogicUnity.Lanes.AstraC3.LineCuts\n\nnamespace LogicUnity.Lanes.AstraC3\nopen LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix\n')
print('set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n')
print('private def pre : Fin 5 → List Sym := !['+','.join(leanword('<'+s[:-2]) for s in dat['prefixes'][:5])+']')
print('private def p (i : Fin 5) := pre i ++ [.f,.f]\n')
allsteps=0;proofs=[]
for k,(u,v,pairs) in enumerate(dat['cuts']):
    a,b=[z[0] for z in pairs];c=pairs[0][1]
    assert c==pairs[1][1]
    print(f'private def u{k} : List Sym := '+leanword(u+'>'))
    print(f'private def v{k} : List Sym := '+leanword(v+'>'))
    strict={}
    for i,positive in [(a,True),(b,True),(c,False)]:
        lhs,rhs=(u,v) if positive else (v,u)
        left,right='<'+dat['prefixes'][i]+lhs+'>','<'+dat['prefixes'][i]+rhs+'>'
        rs=path_between(left,right);name=f'w{k}{i}'
        cur=left
        for r,j in rs:
            x,y=RULES[NAMES.index(r)];assert cur[j:j+len(x)]==x
            cur=cur[:j]+y+cur[j+len(x):]
        assert cur==right
        allsteps+=len(rs)
        print(f'private def {name} : List (Rule × ℕ) := [')
        print(',\n'.join('  '+','.join(f'(.{r},{j})' for r,j in rs[z:z+12]) for z in range(0,len(rs),12))+']')
        lo,hi=(f'u{k}',f'v{k}') if positive else (f'v{k}',f'u{k}')
        print(f'private theorem run{name} : runDerivation {name} (p {i} ++ {lo}) = some (p {i} ++ {hi}) := by decide')
        st=len({r for r,_ in rs})==11;strict[i]=st
        if st:
            print(f'private def pos{name} : Rule → ℕ')
            for r in NAMES:print('  | .'+r+' => '+str(next(j for t,j in rs if t==r)))
            print(f'private theorem mem{name} (r : Rule) : (r,pos{name} r) ∈ {name} := by cases r <;> decide')
        print(f'private theorem sign{name} (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {{r}} (hs : I.StrictlyOrients r) :')
        gap=f'normalGap I (p {i}) u{k} v{k}'
        print('    '+('0 '+('<' if st else '≤')+' '+gap if positive else (gap+(' <' if st else ' ≤')+' 0'))+' := by')
        op=('div_pos' if st else 'div_nonneg') if positive else ('div_neg_of_neg_of_pos' if st else 'div_nonpos_of_nonpos_of_nonneg')
        first=('sub_pos' if st else 'sub_nonneg') if positive else ('sub_neg' if st else 'sub_nonpos')
        lower='zero_lt_one.trans_le' if st else 'zero_le_one.trans'
        print(f'  unfold normalGap')
        print(f'  refine {op} ({first}.mpr ?_) ({lower} (I.eval_first h00 (p {i})))')
        if st:print(f'  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 {name} (p {i} ++ {lo}) (p {i} ++ {hi}) run{name} pos{name} mem{name} hn r hs')
        else:print(f'  exact I.rewrites_matGE hw (runDerivation_sound {name} (p {i} ++ {lo}) (p {i} ++ {hi}) run{name}) 0 4')
    def compare(i):
        trans='lt_trans' if strict[c] and strict[i] else ('lt_of_lt_of_le' if strict[c] else 'lt_of_le_of_lt')
        return f'{trans} (signw{k}{c} I hw h00 hs) (signw{k}{i} I hw h00 hs)'
    proofs.append(f'  · exact ⟨u{k},v{k},{compare(a)},{compare(b)}⟩')
print('''\ntheorem strict_square_f_rank (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    3 ≤ ((leading I .f)^2).rank := by
  have e : linearWord I [.f,.f] = (leading I .f)^2 := by
    change linearWord I ([Sym.f] ++ [Sym.f]) = _
    rw [linearWord_append]
    simp [linearWord,leading,MatrixInterp.eval,pow_two]
  rw [← e]
  apply rank_from_line_cuts I h00 pre [.f,.f]
  intro i j l h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩''')
print('\n'.join(proofs))
print('\nend LogicUnity.Lanes.AstraC3\n\n#print axioms LogicUnity.Lanes.AstraC3.strict_square_f_rank')
print('f² steps',allsteps,file=sys.stderr)
