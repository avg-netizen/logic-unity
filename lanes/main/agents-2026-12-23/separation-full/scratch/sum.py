import re,textwrap
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=R+'lean/LogicUnity/CrossRepo/'
D=R+'lanes/main/agents-2026-12-23/separation-full/scratch/'
t=open(C+'RoadWeakBaseRasSum.lean').read()
t=t[t.index('/-! ### The order by the first terms -/'):t.index('/-! ### Descending sequences -/')]
L=t.split('\n'); ch=[]; cur=[]
start=re.compile(r'(/--|theorem|noncomputable def|def|@\[simp\]|open Classical in|/-!|section|end|variable)')
prev=False
for l in L:
    if start.match(l) and not prev:
        ch.append(cur); cur=[]
    cur.append(l)
    prev=bool(re.match(r'(/--|open Classical in)',l))
ch.append(cur)
names=[]; out=[]
for c in ch:
    s='\n'.join(c)
    m=re.search(r"^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|def) ([\w'.₀]+)",s,re.M)
    if s.startswith('/-!'): out.append('\n'+s.strip()+'\n'); continue
    if not m:
        if re.match(r'(section|end|variable)',s): out.append(s.rstrip())
        continue
    n=m.group(1)
    if n in('Vn','sig_vn'): continue
    if re.search(r'\bVn\b',s[m.start():].split(' := ')[0]): out.append(s.rstrip())
    elif '.' not in n: names.append(n)
s='\n'.join(out)
def rp(a,b,k=1):
    global s
    assert s.count(a)==k,(a,s.count(a)); s=s.replace(a,b)
i=s.index('theorem vn_zero'); j=s.index('/-- A sum is 0 or `cons p r`.')
s=s[:i]+'''/-- **x is a height**: a sorted sum of atoms of M. -/
abbrev Vn (x : 𝔐.N) : Prop := Ms x
theorem sig_vn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Vn (v 0) := sig_ms
theorem vn_zero : Vn (0 : 𝔐.N) := ms_nil
theorem vn_iff : Vn (cons p r) ↔ Vn (cons p 0) ∧ Vn r ∧ Hle r p := by
  have e (r : 𝔐.N) : op (cons p r) = op (cons p 0) := (op_congr (by simp)).1
  have e' (r : 𝔐.N) : ato (cons p r) = ato (cons p 0) := by rw [ato, ato, e]
  have g (r : 𝔐.N) : cons p r = tm (op (cons p r)) 0 (tl (cons p r)) ↔ p = cons (op (cons p 0)) 0 := by rw [e r, tl_cons, tm, cons_inj]; simp
  have h : (r = 0 ∨ ST cE r (cons p r) ≠ .gt) ↔ Hle r p := by
    rw [Hle, cC_one, ST_congr (x := r) (x' := cons (hd r) 0) (y := cons p r) (y' := cons p 0) (by simp) (by simp)]
  rw [Vn, Vn, Vn, ms_iff (s := cons p r), ms_iff (s := cons p 0), g, g, tl_cons, tl_cons, e r, e' r, h]
  have z := ms_nil (𝔐 := 𝔐)
  simp only [cons_ne, false_or, true_or, true_and, z, and_true]; tauto
'''+s[j:]
rp('have e := h.2.eq x0','have e := ((ms_iff.mp h).resolve_left x0).2.1')
i=s.index('theorem vn_sg'); j=s.index('\n',i)
s=s[:i]+'theorem vn_sg {u : 𝔐.N} (h : Mo u) : Vn (sg u) := ms_sg.mpr h'+s[j:]
rp('vn_sg (hp_seed _)','vn_sg mo_seed')
rp('vn_sg (hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, vn_vS h⟩)','vn_sg (mo_mv.mpr ⟨.inl rfl, mo_seed, mo_seed, vn_vS h⟩)')
rp('vn_sg (hp_mv.mpr ⟨le_rfl, hp_seed _, hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, hs_nil _, go_nil⟩, vn_vS h⟩)','vn_sg (mo_mv.mpr ⟨.inl rfl, mo_seed, mo_mv.mpr ⟨.inl rfl, mo_seed, mo_seed, ms_nil⟩, vn_vS h⟩)')
rp('vn_sg (hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, hs_nil _, go_nil⟩)','vn_sg (mo_mv.mpr ⟨.inl rfl, mo_seed, mo_seed, ms_nil⟩)')
i=s.index('/-! ### The canonical codes in this order -/'); j=s.index('/-! ### The heights for transfinite induction -/')
s=s[:i]+s[j:]
s=s.replace('/-! ### The order by the first terms -/','').strip()
head='''import RoadWeakBaseSepFDrv
import RoadWeakBaseSepFMap

/-!
# WEAK BASE: the heights of the reduction in M, in every model of RCA₀

The functions of `RoadWeakBaseRasSum` on sums (`vs`, the natural sum; `vw`, `ve`, in place of ω^x and ε_x; `vS`, `vk`, `vom`, `tiJ`, `tiW`) with the heights **`Vn x`: x is a sorted sum of atoms of M** (`Ms`) in place of the sums over the canonical expressions.
The functions and the laws that do not speak of heights are those of that module; the laws with `Vn` are proved again, with the same names and proofs, since a height in M is not a height there: in M the stages may go down.
* `GG`: a height that is closed under `vs`, `vS`, `vw`, above `vom`. `KK`: above all images of canonical codes.
* **`pos n`**: the canonical code n as a height. **`pos_lt`**: Λ(m,n) gives `pos m` < `pos n`; `pos_KK`.
* `tU δ n m`: the height of the node Λ(m,n) → A(m); `tU_lt`: it is below that of the node ∀y(Λ(y,n) → A(y)).
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepF
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Swo (Mo Ms mo_mv ms_iff mo_seed ms_nil sig_mo sig_ms)
export LogicUnity.CrossRepo.WeakBase.Ras (EXP)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b c p q r s : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

'''
exp='\n  '.join(textwrap.wrap(' '.join(n for n in names if n not in('fn_cx','cx','cx_lt','vs_ex','vk_ex')),190))
tail='''

/-! ### Two bounds, and the canonical codes as heights -/

/-- A height above those of all derivations without the rule TI. -/
noncomputable def GG : 𝔐.N := ve 0
theorem vn_GG : Vn (GG : 𝔐.N) := vn_ve vn_zero
theorem pos_GG : vLt 0 (GG : 𝔐.N) := pos_ve _
theorem one_GG : vLt one' (GG : 𝔐.N) := one_sg _ _ _ _
theorem GG_vs (h : Vn a) (k : Vn b) (l : vLt a GG) (m : vLt b GG) : vLt (vs a b) GG := below_ve h k l m
theorem GG_vS (h : Vn a) (l : vLt a GG) : vLt (vS a) GG := GG_vs h vn_one l one_GG
theorem GG_vw (h : Vn a) (l : vLt a GG) : vLt (vw a) GG := vw_lt_ve h l
/-- A height above all images of canonical codes. -/
def KK : 𝔐.N := sg KM
theorem vn_KK : Vn (KK : 𝔐.N) := vn_sg mo_KM
/-- **The canonical code n as a height.** -/
noncomputable def pos (n : 𝔐.N) : 𝔐.N := sg (jj 0 (cp 0 (srcT n)))
theorem fn_pos : Fn fun v : Fin 1 → 𝔐.N => pos (v 0) := by unfold pos sg; simp only [tm]; rdd [fn_jj.app2, fn_cp.app2, fn_srcT.app1]
theorem hp_src (n : 𝔐.N) : HP 0 (cp 0 (srcT n)) := hp_cp (srcT_leg n) 0
theorem vn_pos (n : 𝔐.N) : Vn (pos n) := vn_sg (mo_jj (hp_src n))
/-- **The order of the codes is kept.** -/
theorem pos_lt {m n : 𝔐.N} (h : Lam m n) : vLt (pos m) (pos n) := by
  have := Ras.cx_lt.mpr h.2.2
  rw [vLt, Ras.cx, Ras.cx, cC_sg] at this
  rw [vLt, pos, pos, cC_sg, jj_cmp (hp_src m) (hp_src n)]; exact this
theorem pos_KK (n : 𝔐.N) : vLt (pos n) KK := by rw [vLt, pos, KK, cC_sg]; exact jj_top _ _ (hp_src n)
theorem sig_Lam : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Lam (v 0) (v 1) := by unfold Lam; rdd [sig_cod.ap1, sig_clt.ap2]
/-- The heights of the nodes for TI, where δ is the height of the premise: Γ, A(n); Γ, ∀y(Λ(y,n) → A(y)); Γ, Λ(m,n) → A(m). -/
noncomputable def tT (δ n : 𝔐.N) : 𝔐.N := tiJ (vs δ GG) (pos n)
noncomputable def tW (δ n : 𝔐.N) : 𝔐.N := tiW (vs δ GG) (pos n)
open Classical in
noncomputable def tU (δ n m : 𝔐.N) : 𝔐.N := if Lam m n then vS (tT δ m) else vS GG
/-- The height of the rule. -/
noncomputable def tD (δ : 𝔐.N) : 𝔐.N := tiJ (vs δ GG) KK
theorem fn_tT : Fn fun v : Fin 2 → 𝔐.N => tT (v 0) (v 1) := by unfold tT; exact fn_tiJ.app2 (fn_vs.app2 (.var 0) (.const _)) (fn_pos.app1 (.var 1))
theorem fn_tW : Fn fun v : Fin 2 → 𝔐.N => tW (v 0) (v 1) := by unfold tW; exact fn_tiW.app2 (fn_vs.app2 (.var 0) (.const _)) (fn_pos.app1 (.var 1))
theorem fn_tD : Fn fun v : Fin 1 → 𝔐.N => tD (v 0) := by unfold tD; exact fn_tiJ.app2 (fn_vs.app2 (.var 0) (.const _)) (.const _)
open Classical in
theorem fn_tU : Fn fun v : Fin 3 → 𝔐.N => tU (v 0) (v 1) (v 2) := by
  unfold tU; exact .ite (sig_Lam.ap2 (.var 2) (.var 1)) (fn_vS.app1 (fn_tT.app2 (.var 0) (.var 2))) (.const _)
section
variable {δ m n : 𝔐.N}
theorem vn_dG (h : Vn δ) : Vn (vs δ GG) := vn_vs h vn_GG
theorem vn_tT (h : Vn δ) (n : 𝔐.N) : Vn (tT δ n) ∧ vLt 0 (tT δ n) := ⟨vn_tiJ (vn_dG h) (vn_pos n), pos_vw _⟩
theorem vn_tW (h : Vn δ) (n : 𝔐.N) : Vn (tW δ n) ∧ vLt 0 (tW δ n) := ⟨vn_tiW (vn_dG h) (vn_pos n), pos_vw _⟩
theorem vn_tD (h : Vn δ) : Vn (tD δ) ∧ vLt 0 (tD δ) := ⟨vn_tiJ (vn_dG h) vn_KK, pos_vw _⟩
theorem vn_tU (h : Vn δ) (n m : 𝔐.N) : Vn (tU δ n m) ∧ vLt 0 (tU δ n m) := by
  unfold tU; split_ifs
  · exact ⟨vn_vS (vn_tT h m).1, pos_vS (vn_tT h m).1⟩
  · exact ⟨vn_vS vn_GG, pos_vS vn_GG⟩
/-- **The cut at n is below the node n.** -/
theorem tT_cut (h : Vn δ) (n : 𝔐.N) : vLt (vs (tW δ n) δ) (tT δ n) :=
  vLt_tr (vs_r h (vn_tW h n).1 (vn_dG h) (lt_pos' h vn_GG (pos_ve _))) (ti_cut (vn_dG h) (vn_pos n))
/-- **The premises of the inference at n are below it.** -/
theorem tU_lt (h : Vn δ) (n m : 𝔐.N) : vLt (tU δ n m) (tW δ n) := by
  unfold tU; split_ifs with c
  · exact tiJ_lt (vn_dG h) (vn_pos m) (vn_pos n) (pos_lt c)
  · have w := lt_vw_vs (vn_dG h) (vn_vw (vn_pos n))
    exact below_vw vn_GG vn_one (le_vLt (le_vs' h vn_GG) w.1) (one_vw (vn_vs (vn_dG h) (vn_vw (vn_pos n))))
/-- **The node n is below the rule.** -/
theorem tT_D (h : Vn δ) (n : 𝔐.N) : vLt (tT δ n) (tD δ) := tiJ_mono (vn_dG h) (vn_pos n) vn_KK (pos_KK n)
end
end LogicUnity.CrossRepo.WeakBase.Gts.SepF
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.tU_lt
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.tT_cut
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.tT_D
'''
open(D+'RoadWeakBaseSepFSum.lean','w').write(head.replace('EXP',exp)+s+tail)
