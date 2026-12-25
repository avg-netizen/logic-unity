import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=R+'lean/LogicUnity/CrossRepo/'
D=R+'lanes/main/agents-2026-12-23/separation-full/scratch/'
s=open(C+'RoadWeakBaseRasTre.lean').read()
s=s[s.index('/-! ### The notation and the bound of a derivation -/'):s.index('end LogicUnity.CrossRepo.WeakBase.Ras')]
def rp(a,b,k=1):
    global s
    assert s.count(a)==k,(a,s.count(a)); s=s.replace(a,b)
def cut(a,b):
    global s
    i=s.index(a); j=s.index(b,i); s=s[:i]+s[j:]
# no list V
s=re.sub(r'\b(Der|Gd|GUp|GLo|BU|BL) V\b',r'\1',s)
s=s.replace('{V : 𝔐.N} ','').replace(' (V := V)','').replace('{e : Bool} {V d ρ','{e : Bool} {d ρ').replace('{V T : 𝔐.N} ','{T : 𝔐.N} ').replace('(V x : 𝔐.N)','(x : 𝔐.N)').replace('(V T : 𝔐.N)','(T : 𝔐.N)').replace('{V : 𝔐.N} ','')
s=s.replace('dTi A a t N d','dTi A a t d').replace('A a t N d ρ n','A a t d ρ n').replace('{A a t N n','{A a t n')
# d
rp('hd x = L 0 ∨ hd x = L 13 then one\'','hd x = L 0 then one\'')
rp('tiJ (N (q4 x)) (q5 x)','tD (N (q4 x))')
rp('hd x = L 0 ∨ hd x = L 7 ∨ hd x = L 13 then 0','hd x = L 0 ∨ hd x = L 7 then 0')
rp('attribute [local irreducible] vw vs vS tiJ one\' vom in','attribute [local irreducible] vw vs vS tD one\' vom in')
rp('Fn.tv, fn_tiJ.app2])\n  refine ⟨F, hF, fun x x0 => ?_⟩\n  obtain ⟨s, h, val⟩ := e x\n  rw [h]; unfold dOT','Fn.tv, fn_tD.app1])\n  refine ⟨F, hF, fun x x0 => ?_⟩\n  obtain ⟨s, h, val⟩ := e x\n  rw [h]; unfold dOT')
i=s.index('@[simp] theorem dO_ti'); j=s.index('@[simp] theorem dh_ti')
s=s[:i]+'@[simp] theorem dO_ti : dO (dTi A a t d) = tD (dO d) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp\n'+s[j:]
rp('theorem dh_ti (N : 𝔐.N) :','theorem dh_ti :')
s='\n'.join(l for l in s.split('\n') if 'dh_vx' not in l and 'dO_vx' not in l)
rp('theorem vn_dO (d : 𝔐.N)','theorem vn_dO (d : 𝔐.N)')
s=s.replace('sig_der.ap2','sig_der.ap1')
rp('| ⟨A, a, t, N, e, rfl⟩ | ⟨G, rfl⟩ <;> simp only','| ⟨A, a, t, e, rfl⟩ <;> simp only')
rp('  · obtain ⟨-, -, hN, he, -⟩ := der_ti.mp h; rw [dO_ti]; exact ⟨vn_tiJ (i4 he).1 hN, pos_vw _⟩\n','  · rw [dO_ti]; exact vn_tD (i4 (der_ti.mp h).2.2.1).1\n')
# trees
i=s.index('/-- The rank of a formula: for upper trees'); j=s.index('noncomputable def tbT')
s=s[:i]+s[j:]
i=s.index('/-- 2·fr C, and 2·fr C + 1. -/'); j=s.index('noncomputable def tOT')
s=s[:i]+s[j:]
i=s.index('/-- **The three nodes for transfinite induction**'); j=s.index('abbrev sT')
s=s[:i]+'''/-- **The three nodes for transfinite induction**, for d = `dTi A a t e`, where Γ is its end sequent without A(t). `sT d ρ n`: Γ, A(n). `sW d ρ n`: Γ, ∀y(Λ(y,n) → A(y)). `sU d ρ n m`: Γ, Λ(m,n) → A(m). -/
'''+s[j:]
FORM='''/-- **The true formula ¬Λ(m,n)**, where m is not a canonical code before the canonical code n. -/
abbrev sN (ρ m n : 𝔐.N) : 𝔐.N := dn 9 ρ m n 0 0
'''
i=s.index('abbrev sU'); j=s.index('\n',i)+1
s=s[:j]+FORM+s[j:]
rp('∧ Der (q4 x) ∧ Vn (q1 x))','∧ Der (q4 x)) ∨\n  (x = sN (q1 x) (q2 x) (q3 x) ∧ ¬ Lam (q2 x) (q3 x))')
rp('dTi (q1 (q4 x)) (q2 (q4 x)) (q3 (q4 x)) (q5 (q4 x)) (q4 (q4 x))','dTi (q1 (q4 x)) (q2 (q4 x)) (q3 (q4 x)) (q4 (q4 x))')
rp('unfold BU; ddd [sig_vn.ap1, sig_der.ap1,','unfold BU; ddd [sig_Lam.ap2, sig_der.ap1,')
rp('else if hd x = L 7 then Bf (ev (q5 x) (q1 (q4 x))) (q1 x) else Of (ev (q5 x) (q1 (q4 x))) (q1 x) (q2 x)','else if hd x = L 7 then HF (q5 x) (q1 (q4 x)) (q1 x) else OF (q5 x) (q1 (q4 x)) (q1 x) (q2 x)')
rp('fn_Bf.app2, fn_Of.app3]','fn_HF.app3, fn_OF.app4]')
s=s.replace('tl (tl (need','tl (need'); s=re.sub(r'(tl \(need \((?:q4 x|dTi A a t d)\)\))\)',r'\1',s)
rp('∨ X = Pf x))\n','∨ X = Pf x)) ∨ (hd x = L 9 ∧ ¬ Fls X ∧ X = NL (q1 x) (q2 x) (q3 x))\n')
rp('fn_Sub.app2, fn_Pf.app1])','fn_Sub.app2, fn_Pf.app1, fn_NL.app3])')
i=s.index('else if hd x = L 6 then tiJ'); j=s.index('else vk (f2 (q1 x))')
s=s[:i]+'else if hd x = L 6 then tT (dO (q4 (q4 x))) (q1 x) else if hd x = L 7 then tW (dO (q4 (q4 x))) (q1 x) else if hd x = L 8 then tU (dO (q4 (q4 x))) (q1 x) (q2 x) else if hd x = L 9 then GG '+s[j:]
rp("f2 f3 vS tiJ tiW one' chi in","f2 f3 tT tW tU GG in")
rp('fn_dO.app1, fn_tiJ.app2, fn_tiW.app2, fn_vS.app1, fn_chi.app2]','fn_dO.app1, fn_tT.app2, fn_tW.app2, fn_tU.app3]')
s=s.replace('↔ Der (dTi A a t d) ∧ Vn n := by','↔ Der (dTi A a t d) := by')
i=s.index('/-- **`sE` takes an upper tree with bound 0.** -/')
s=s[:i]+'@[simp] theorem gd_N : Gd false (sN ρ m n) ↔ ¬ Lam m n := by rw [gu_iff]; simp [GdT, BU]\n'+s[i:]
# cases
i=s.index('theorem gu_cases'); j=s.index('theorem gl_cases')
s=s[:i]+'''theorem gu_cases (h : Gd false T) : (∃ d ρ, T = sL d ρ) ∨ (∃ C, T = sI C) ∨ (∃ C m, T = sJ C m) ∨ (∃ U, T = sR U) ∨ (∃ C U U', T = sK C U U') ∨
    (∃ A a t d ρ n, Der (dTi A a t d) ∧ (T = sT (dTi A a t d) ρ n ∨ T = sW (dTi A a t d) ρ n ∨ ∃ m, T = sU (dTi A a t d) ρ n m)) ∨ ∃ ρ m n, T = sN ρ m n ∧ ¬ Lam m n := by
  rcases gu_iff.mp h with (h | h | h | ⟨c, e, a⟩ | h) | h | h
  · exact .inl ⟨_, _, h.1⟩
  · exact .inr (.inl ⟨_, h.1⟩)
  · exact .inr (.inr (.inl ⟨_, _, h.1⟩))
  · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨q1 (q4 T), q2 (q4 T), q3 (q4 T), q4 (q4 T), q5 T, q1 T, e ▸ a, ?_⟩)))))
    rw [← e]; exact c.imp id fun c => c.imp id fun c => ⟨_, c⟩
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, h⟩)))))
  · exact .inr (.inr (.inr (.inl ⟨_, h.1⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩))))
'''+s[j:]
rp('↔ Mem X (need d) ∧ X ≠ ng (Pb A (fv a)) ∧','↔ Mem X (need d) ∧ X ≠ ng (hyp A (fv a)) ∧')
rp('X = Bf (ev ρ A) n)','X = HF ρ A n)'); rp('X = Of (ev ρ A) n m)','X = OF ρ A n m)')
i=s.index('@[simp] theorem tO_T'); j=s.index('@[simp] theorem tb_T')
s=s[:i]+'''theorem in_N : In (sN ρ m n) X ↔ ¬ Fls X ∧ X = NL ρ m n := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
@[simp] theorem tO_T : tO (sT (dTi A a t d) ρ n) = tT (dO d) n := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_W : tO (sW (dTi A a t d) ρ n) = tW (dO d) n := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_U : tO (sU (dTi A a t d) ρ n m) = tU (dO d) n m := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_N : tO (sN ρ m n) = GG := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tb_N : tb e (sN ρ m n) = 0 := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
'''+s[j:]
# induction
s=s.replace('Der (dTi A a t d) → Vn n →','Der (dTi A a t d) →')
rp('∀ m, R (sU (dTi A a t d) ρ n m) x y)\n','∀ m, R (sU (dTi A a t d) ρ n m) x y)\n    (nn : e = false → ∀ ρ m n, ¬ Lam m n → ∀ x y, R (sN ρ m n) x y)\n')
rp('∀ m, R (sU (dTi A a t d) ρ n m))\n','∀ m, R (sU (dTi A a t d) ρ n m)) (nn : e = false → ∀ ρ m n, ¬ Lam m n → R (sN ρ m n))\n')
rp("| ⟨A, a, t, N, d, ρ, n, c, c', e'⟩\n","| ⟨A, a, t, d, ρ, n, c, e'⟩ | ⟨ρ, m, n, rfl, c⟩\n")
rp("w rfl A a t d ρ n c c' x y","w rfl A a t d ρ n c x y")
rp("exacts [q1, q2, q3 m]\n","exacts [q1, q2, q3 m]\n    · exact nn rfl ρ m n c x y\n")
rp("(fun a b c d f g h i k l _ _ => w a b c d f g h i k l)","(fun a b c d f g h i _ _ => w a b c d f g h i) (fun a b c d f _ _ => nn a b c d f)")
# facts
cut("/-- The rank of a formula with an infinitary rule is not 0. -/","theorem vk_pos")
i=s.index("    · intro _ A a t d ρ n h hn\n"); j=s.index("    · intro U _ i; rw [tO_R]")
s=s[:i]+'''    · intro _ A a t d ρ n h
      have o := (vn_dO d (der_ti.mp h).2.2.1).1
      rw [tO_T, tO_W]; exact ⟨vn_tT o n, vn_tW o n, fun m => by rw [tO_U]; exact vn_tU o n m⟩
    · intro _ ρ m n _; rw [tO_N]; exact ⟨vn_GG, pos_GG⟩
'''+s[j:]
s=s.replace("sig_vLt.ap2]) ?_ ?_ ?_ ?_ E ?_ ?_","sig_vLt.ap2]) ?_ ?_ ?_ ?_ ?_ E ?_ ?_").replace("sig_fls]) ?_ ?_ ?_ ?_ E ?_ ?_","sig_fls]) ?_ ?_ ?_ ?_ ?_ E ?_ ?_")
i=s.index("    · intro _ A a t d ρ n _ _; exact"); j=s.index('\n',i)+1
s=s[:i]+s[i:j].replace('ρ n _ _; exact','ρ n _; exact')+"    · intro _ ρ m n _ k; exact (in_N.mp k).1\n"+s[j:]
head='''import RoadWeakBaseSepFSum
import LogicUnity.CrossRepo.RoadWeakBaseGtsTre
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetEmb

/-!
# WEAK BASE, the system S with transfinite induction along all canonical codes: closed trees, their end sequents and heights, in every model of RCA₀

`RoadWeakBaseGtsTre` for the system of `RoadWeakBaseSepFDrv`, with the same names, in the namespace `Gts.SepF`; the heights are those of `RoadWeakBaseSepFSum`. The parts of formulas, the ranks `fr` and the heights `sh` are those of that module.
* New nodes, all upper: `sT d ρ n` (Γ, A(n)), `sW d ρ n` (Γ, ∀y(Λ(y,n) → A(y))), `sU d ρ n m` (Γ, Λ(m,n) → A(m)), for d = `dTi A a t e`, and `sN ρ m n` (¬Λ(m,n), if this is true).
* `NL`, `HF`, `OF`: the values of the three formulas; `ev_hyp`, `sh_HF`.
* `dO d`, `tO T`: the heights; the rule TI has `tD δ`. `vn_dO`, `vn_tO`: a sorted sum in M, and not 0. `in_nfls`: no false closed literal is in the end sequent of a tree.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepF
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (cF bnd tm_bnd fm_cF)
variable {𝔐 : Model.{0}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The formula Λ as a code of S -/

/-- A formula of PAT has no quantifiers over sets. -/
theorem sh_fm {K A : 𝔐.N} (h : Gtz.Fm K A) : sh A = 0 := by
  refine Gtz.Hil.fm_ind (R := fun A _ _ => sh A = 0) (by gdd [fn_sh.app1]) ?_ ?_ ?_ ?_ ?_ ?_ h 0
  · intro s t K k _ _; simp
  · intro s t K k _ _; simp
  · intro A B K k _ _ h h'; simp [h, h', up]
  · intro A B K k _ _ h h'; simp [h, h', up]
  · intro F K k _ h; simp [h, up]
  · intro F K k _ h; simp [h, up]
theorem fm_LC : Gtz.Fm (L 2) (LC : 𝔐.N) ∧ Gtz.Fm (L 2) (Gtz.ng (LC : 𝔐.N)) := by
  rw [LC]; exact fm_cF lam fun i j l => Fin.cases (tm_bnd (by omega)) (fun i => Fin.cases (tm_bnd (by omega)) (fun i => i.elim0) i) i
theorem lc_s (t : 𝔐.N) : lc t = ins false t 1 LC := by rw [lc, ins_emb fm_LC.1]
/-- The values of ¬Λ(m,n), of ∀y(Λ(y,n) → A(y)) and of Λ(m,n) → A(m). -/
noncomputable def NL (ρ m n : 𝔐.N) : 𝔐.N := ng (rep false (cst m) 0 (rep false (cst n) 1 (ev ρ LC)))
noncomputable def HF (ρ A n : 𝔐.N) : 𝔐.N := Al (Or' (ng (rep false (cst n) 1 (ev ρ LC))) (ev ρ A))
noncomputable def OF (ρ A n m : 𝔐.N) : 𝔐.N := Or' (NL ρ m n) (rep false (cst m) 0 (ev ρ A))
theorem fn_NL : Fn fun v : Fin 3 → 𝔐.N => NL (v 0) (v 1) (v 2) := by unfold NL; gdd [fn_ng.app1, (fn_rep _).app3, fn_ev.app2]
theorem fn_HF : Fn fun v : Fin 3 → 𝔐.N => HF (v 0) (v 1) (v 2) := by unfold HF; gdd [fn_ng.app1, (fn_rep _).app3, fn_ev.app2]
theorem fn_OF : Fn fun v : Fin 4 → 𝔐.N => OF (v 0) (v 1) (v 2) (v 3) := by unfold OF; gdd [fn_NL.app3, (fn_rep _).app3, fn_ev.app2]
theorem ev_hyp {ρ A t n : 𝔐.N} (h : ev ρ t = cst n) : ev ρ (hyp A t) = HF ρ A n := by rw [hyp_eq, HF, ev_Al, ev_Or, ev_ng, lc_s, ev_ins h]
theorem sh_HF (ρ A n : 𝔐.N) : sh (HF ρ A n) = up (up (sh A)) := by
  rw [HF, sh_Al, sh_Or, ← rep_ng (ng_lab (hd_nd _ _ _) (by norm_num)), ← ev_ng, sh_rep (sh_cst _), sh_ev, sh_ev, ng_emb fm_LC.1, sh_fm fm_LC.2, max_eq_right zero_le]
theorem cj_HF (ρ A n : 𝔐.N) : Cj (HF ρ A n) := cj_Al
theorem dj_OF (ρ A n m : 𝔐.N) : Dj (OF ρ A n m) := dj_Or
/-- The parts. -/
theorem sub_HF (ρ A n m : 𝔐.N) : Sub (HF ρ A n) m = OF ρ A n m := by rw [HF, sub_Al, rep_Or, rep_ng (ng_lab (hd_nd _ _ _) (by norm_num)), OF, NL]
attribute [local irreducible] NL HF OF pos tT tW tU tD GG KK

'''
s=s.replace("vS tD one' vom in","vS one' vom in").replace("f2 f3 tT tW tU GG in","f2 f3 in").replace('def Gd (V : 𝔐.N) (e','def Gd (e')
s=re.sub(r'(?<![\w.])up\b(?=[ \]])','Gts.up',s); head=re.sub(r'(?<![\w.])up\b(?=[ \]])','Gts.up',head)
s=s.replace('unfold dhT up;','unfold dhT Gts.up;')
open(D+'RoadWeakBaseSepFTre.lean','w').write(head+s+"end LogicUnity.CrossRepo.WeakBase.Gts.SepF\n#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.vn_tO\n#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.in_nfls\n")
