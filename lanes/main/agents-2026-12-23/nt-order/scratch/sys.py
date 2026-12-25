"""RoadWeakBaseNtOrdSys from RoadWeakBaseCovLowSys{Def,Sen}: the bound Gamma in place of l; M_l in place of M in the comparison."""
import re
C='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
d=open(C+'RoadWeakBaseCovLowSysDef.lean').read(); s=open(C+'RoadWeakBaseCovLowSysSen.lean').read()
def cut(t,a,b,inc=True):
    i=t.index(a); j=t.index(b,i); return t[i:j]
def rep(t,a,b,n=1):
    assert t.count(a)==n,(t.count(a),a); return t.replace(a,b)
def ren(t):
    for a,b in [(r'\bMls\b','Mgs'),(r'\bMl\b','Mg'),(r'\bShl\b','Shg'),(r'\bsig_shl\b','sig_shg'),(r'\bell\b','gam'),(r'\bml_','mg_'),(r'\bmls_','mgs_'),(r'\bsig_mls\b','sig_mgs'),(r'\bsig_ml\b','sig_mg'),
                (r'\bLx\b','Gx'),(r'\bLStep\b','GStep'),(r'\bsig_lx\b','sig_gx'),(r'\blx_iff\b','gx_iff'),(r'\bdLx\b','dGx'),(r'\bdMlN\b','dMgN'),(r'\bdMlLt\b','dMgLt'),(r'\bdMl\b','dMg'),(r'\bmlSent\b','mgSent'),(r'\btru_mlSent\b','tru_mgSent'),(r'\bmlSent_nat\b','mgSent_nat'),(r'\bCml\b','Ntg'),('M_ℓ','M_Γ')]:
        t=re.sub(a,b,t)
    return t
sysd=ren(d[d.index('/-! ### The system M_ℓ -/'):d.index('end LogicUnity.CrossRepo.WeakBase.Cml')])
sysd=sysd.replace('at most ℓ','at most Γ')
mark=ren(s[s.index('/-! ### M_ℓ as one class'):s.index('end LogicUnity.CrossRepo.WeakBase.Cml')])
one=ren(s[s.index('theorem mls_one'):s.index('theorem ml_om ')])
uni=s[s.index('namespace LogicUnity.CrossRepo.WeakBase.Uni'):s.index('/-- In every model of RCA₀: if no sequence in M_ℓ descends, then none in M. -/')]
uni=rep(ren(uni),'Swo Ntg','Swo Ntg')
uni=rep(uni,'unfold GStep gam','unfold GStep gam')
nat=ren(s[s.index('/-! ### On ℕ -/'):s.index('#print axioms')])
head='''import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen

/-!
# WEAK BASE, the well-order for the terms behind all recognized tapes, part 1: the system M_Γ, in every model of RCA₀

Expressions ⟨n;p,q;s⟩ with the comparator `cE`, all exponents 0, as for M and M_ℓ (`Swo.Mo`, `Cml.Ml`), with a wider stage 2.
* `gam`: Γ = ⟨0; G([]), 0; []⟩ with G(s) = ⟨0;0,0;s⟩.
* **`Mg u`**: u is in M_Γ: the seed, or ⟨0;p,q;s⟩, ⟨1;0,q;s⟩, **⟨2;0,q;s⟩ with q ≤ Γ**, with p, q in M_Γ and s a sorted sum of atoms in M_Γ (`Mgs`).
* `gam_lt`: ⟨0;0,q;s⟩ is below Γ if q and the atoms of s are. `ell_gam`: ℓ < Γ.
* **`ml_mg`**: M_ℓ is a part of M_Γ. **`ml_top`**: each expression of M_ℓ is below each ⟨2;0,q;s⟩ with ℓ < q. **`ml_initial`**: M_ℓ is an initial part of M_Γ. `kap`: such an expression ⟨2;0,G([ℓ,0]);[]⟩ in M_Γ (`mg_kap`, `ml_kap`).
* **`mgSent`**: no sequence in M_Γ descends, as a sentence. `tru_mgSent`: what it says in a model of RCA₀. **`mg_ml_prv`**: RCA₀ derives `mgSent ⟹ mlSent`. **`mgSent_nat`**: it is true on ℕ.

Made by script from `RoadWeakBaseCovLowSysDef` and `RoadWeakBaseCovLowSysSen`, except the comparisons with Γ. No order type is stated here.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ntg
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k n p q r s t u v w x y z a b c : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Swo (seed_le cE_le lt_le)
open Cml (Ml Mls ml_iff mls_iff mls_go sig_ml sig_mls ell ml_seed mls_nil ml_mv ml_ell seed_lt)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The bound Γ -/

/-- **Γ = ⟨0; G([]), 0; []⟩**, with G([]) = ⟨0;0,0;[]⟩. -/
noncomputable def gam : 𝔐.N := mv 0 (mv 0 0 0 0) 0 0
theorem gam_ne : (gam : 𝔐.N) ≠ 0 := mv_ne _ _ _ _
theorem hd_gam : hd (gam : 𝔐.N) = 0 := hd_mv _ _ _ _
theorem t1_gam : t1 (gam : 𝔐.N) = mv 0 0 0 0 := t1_mv _ _ _ _
theorem t2_gam : t2 (gam : 𝔐.N) = 0 := t2_mv _ _ _ _
theorem t3_gam : t3 (gam : 𝔐.N) = 0 := t3_mv _ _ _ _
/-- **⟨0;0,q;s⟩ is below Γ**, if q and the first atom of s are. -/
theorem gam_lt (hq : cE q gam = .lt) (hs : cC s (tm (gam + 1) 0 0) = .lt) : cE (mv 0 0 q s) gam = .lt := by
  rw [cE_ne (mv_ne _ _ _ _) gam_ne, hd_mv, hd_gam, if_neg (lt_irrefl _), if_neg (lt_irrefl _), t1_mv, t1_gam, seed_lt (mv_ne _ _ _ _), sel_lt, s2, S2, t2_mv, hq, sel_lt]
  show s3 _ _ = .lt
  rw [s3_eq, t3_mv]; exact hs
theorem one_gam (h : cE x gam = .lt) : cC (tm (x + 1) 0 s) (tm (gam + 1) 0 0) = .lt := by
  rw [cC_ne (tm_ne _ _ _) (tm_ne _ _ _), ST_eq, cA_ne (by rw [op_tm]; exact succ_ne_zero _) (by rw [op_tm]; exact succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ, h]; rfl
theorem nil_gam : cC 0 (tm (gam + 1) 0 (0 : 𝔐.N)) = .lt := cC_zero (tm_ne _ _ _)
/-- **ℓ < Γ.** -/
theorem ell_gam : cE ell (gam : 𝔐.N) = .lt :=
  gam_lt (gam_lt (seed_lt gam_ne) (one_gam (gam_lt (seed_lt gam_ne) nil_gam))) nil_gam

'''
comp='''
/-! ### M_ℓ in M_Γ -/

'''+one+'''theorem mgs_cons (h : Mg x) (k : Mgs s) (g : s = 0 ∨ ST cE s (tm (x + 1) 0 s) ≠ .gt) : Mgs (tm (x + 1) 0 s) :=
  mgs_iff.mpr (.inr ⟨by rw [op_tm]; exact succ_ne_zero _, by rw [op_tm, tl_tm], by rw [tl_tm]; exact g, by rw [ato_tm, pd_succ]; exact h, by rw [tl_tm]; exact k⟩)
/-- **Γ is in M_Γ.** -/
theorem mg_gam : Mg (gam : 𝔐.N) := mg_mv.mpr ⟨.inl rfl, mg_mv.mpr ⟨.inl rfl, mg_seed, mg_seed, mgs_nil⟩, mg_seed, mgs_nil⟩
theorem ml_mg' (u : 𝔐.N) : (Ml u → Mg u) ∧ (Mls u → Mgs u) := by
  refine strong1 (R := fun u => (Ml u → Mg u) ∧ (Mls u → Mgs u)) (by rdd [sig_ml.ap1, sig_mls.ap1, sig_mg.ap1, sig_mgs.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact mg_seed
    obtain ⟨e, sh, a, b, c⟩ := (ml_iff.mp h).resolve_left u0
    refine mg_iff.mpr (.inr ⟨e, ?_, (ih _ (t1_lt u0)).1 a, (ih _ (t2_lt u0)).1 b, (ih _ (t3_lt u0)).2 c⟩)
    rcases sh with m | m | ⟨m, k, l⟩
    exacts [.inl m, .inr (.inl m), .inr (.inr ⟨m, k, cE_le l (lt_le ell_gam)⟩)]
  · by_cases u0 : u = 0
    · rw [u0]; exact mgs_nil
    obtain ⟨o, e, g, a, b⟩ := (mls_iff.mp h).resolve_left u0
    exact mgs_iff.mpr (.inr ⟨o, e, g, (ih _ (ato_lt u0)).1 a, (ih _ (tl_lt u0)).2 b⟩)
/-- **M_ℓ is a part of M_Γ.** -/
theorem ml_mg (h : Ml u) : Mg u := (ml_mg' u).1 h

theorem top_all (v0 : v ≠ 0) (hv : hd v = 1 + 1) (e1 : t1 v = 0) (e2 : cE ell (t2 v) = .lt) (u : 𝔐.N) : (Ml u → cE u v = .lt) ∧ (Mls u → cC u (tm (v + 1) 0 0) = .lt) := by
  refine strong1 (R := fun u => (Ml u → cE u v = .lt) ∧ (Mls u → cC u (tm (v + 1) 0 0) = .lt)) (by unfold tm; odd [ofn_cE.app2, ofn_cC.app2, sig_ml.ap1, sig_mls.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact seed_lt v0
    obtain ⟨e, sh, a, b, c⟩ := (ml_iff.mp h).resolve_left u0
    have a := (ih _ (t1_lt u0)).1 a; have b := (ih _ (t2_lt u0)).1 b; have c := (ih _ (t3_lt u0)).2 c
    have k3 : s3 u v = .lt := by rw [s3_eq]; exact c
    have k1 : s1 u v = .lt := by
      simp only [s1, S1, S2, a, b, sel_lt]; exact k3
    have low (l : hd u < hd v) : cE u v = .lt := by rw [cE_ne u0 v0, if_pos l, k1]
    rcases sh with m | ⟨m, -⟩ | ⟨m, d1, d2⟩
    · exact low (by rw [m, hv]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _))
    · exact low (by rw [m, hv]; exact lt_succ_self _)
    · rw [cE_ne u0 v0, m, hv, if_neg (lt_irrefl _), if_neg (lt_irrefl _), d1, e1, cE_refl, sel_eq, (cE_T3 _ ell _).2.2.1 d2 e2, sel_lt, k3]
  · by_cases u0 : u = 0
    · rw [u0]; exact cC_zero (tm_ne _ _ _)
    obtain ⟨o, -, -, a, -⟩ := (mls_iff.mp h).resolve_left u0
    rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA_ne o (by rw [op_tm]; exact succ_ne_zero _), ato_tm, pd_succ, (ih _ (ato_lt u0)).1 a]; rfl
/-- **Each expression of M_ℓ is below each ⟨2;0,q;s⟩ with ℓ < q.** -/
theorem ml_top (h : Ml u) (q0 : cE ell q = .lt) : cE u (mv (1 + 1) 0 q s) = .lt :=
  (top_all (mv_ne _ _ _ _) (hd_mv _ _ _ _) (t1_mv _ _ _ _) (by rw [t2_mv]; exact q0) u).1 h
/-- **M_ℓ is an initial part of M_Γ.** -/
theorem ml_initial (hu : Ml u) (hv : Mg v) (l : cE v u ≠ .gt) : Ml v := by
  refine (strong1 (R := fun v => (Mg v → cE v u ≠ .gt → Ml v) ∧ (Mgs v → (v ≠ 0 → cE (ato v) u ≠ .gt) → Mls v)) (by odd [ofn_cE.app2, sig_ml.ap1, sig_mls.ap1, sig_mg.ap1, sig_mgs.ap1, Fn.ato]) (fun v ih => ⟨fun h l => ?_, fun h l => ?_⟩) v).1 hv l
  · by_cases v0 : v = 0
    · rw [v0]; exact ml_seed
    obtain ⟨e, sh, a, b, c⟩ := (mg_iff.mp h).resolve_left v0
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    refine ml_iff.mpr (.inr ⟨e, ?_, (ih _ (t1_lt v0)).1 a (cE_le (lt_le p1) l), (ih _ (t2_lt v0)).1 b (cE_le p2 l), (ih _ (t3_lt v0)).2 c fun s0 => cE_le (ato_le_of s0 ((mgs_iff.mp c).resolve_left s0).1 p4) l⟩)
    rcases sh with m | m | ⟨m, k, -⟩
    · exact .inl m
    · exact .inr (.inl m)
    · refine .inr (.inr ⟨m, k, fun q0 => ?_⟩)
      exact l (by rw [cE_swap, (top_all v0 m k (by rw [cE_swap, q0]; rfl) u).1 hu]; rfl)
  · by_cases v0 : v = 0
    · rw [v0]; exact mls_nil
    obtain ⟨o, e, g, a, b⟩ := (mgs_iff.mp h).resolve_left v0
    refine mls_iff.mpr (.inr ⟨o, e, g, (ih _ (ato_lt v0)).1 a (l v0), (ih _ (tl_lt v0)).2 b fun c0 => ?_⟩)
    have := ST_atom (g.resolve_left c0)
    rw [cA_ne ((mgs_iff.mp b).resolve_left c0).1 o] at this
    exact cE_le this (l v0)

/-- G([ℓ, 0]) = ⟨0;0,0;[ℓ, seed]⟩. -/
noncomputable def ell1 : 𝔐.N := mv 0 0 0 (tm (ell + 1) 0 (tm (0 + 1) 0 0))
theorem mg_ell1 : Mg (ell1 : 𝔐.N) := by
  refine mg_mv.mpr ⟨.inl rfl, mg_seed, mg_seed, mgs_cons (ml_mg ml_ell) (mgs_one mg_seed) (.inr ?_)⟩
  rw [ST_eq, cA_ne (by rw [op_tm]; exact succ_ne_zero _) (by rw [op_tm]; exact succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ, seed_lt (show (ell : 𝔐.N) ≠ 0 from mv_ne _ _ _ _), sel_lt]; simp
theorem ell_ell1 : cE ell (ell1 : 𝔐.N) = .lt := by
  have p := (parts (mv_ne (𝔐 := 𝔐) 0 0 0 (tm (ell + 1) 0 (tm (0 + 1) 0 0)))).2.2.2
  rw [t3_mv, cC_ne (tm_ne _ _ _) (tm_ne _ _ _), ST_eq, cA_ne (by rw [op_tm]; exact succ_ne_zero _) (by rw [op_tm]; exact succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ, xp_tm, xp_tm, cN_refl, tl_tm, tl_tm] at p
  have n : cC (tm (0 + 1) 0 0) (0 : 𝔐.N) = .gt := by rw [cC_swap, cC_zero (tm_ne _ _ _)]; rfl
  rw [n] at p
  show cE ell (mv 0 0 0 (tm (ell + 1) 0 (tm (0 + 1) 0 0))) = .lt
  revert p; cases cE ell (mv 0 0 0 (tm (ell + 1) 0 (tm (0 + 1) 0 (0 : 𝔐.N)))) <;> simp
theorem ell1_gam : cE ell1 (gam : 𝔐.N) = .lt := gam_lt (seed_lt gam_ne) (one_gam ell_gam)
/-- **κ = ⟨2; 0, G([ℓ,0]); []⟩**, a member of M_Γ above all of M_ℓ. -/
noncomputable def kap : 𝔐.N := mv (1 + 1) 0 ell1 0
theorem mg_kap : Mg (kap : 𝔐.N) := mg_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, lt_le ell1_gam⟩), mg_seed, mg_ell1, mgs_nil⟩
theorem ml_kap (h : Ml u) : cE u kap = .lt := ml_top h ell_ell1

'''
uend='''/-- **RCA₀ derives: if no sequence in M_Γ descends, then none in M_ℓ.** -/
theorem mg_ml_prv : Prv RCA (mgSent ⟹ mlSent) := prv_imp dMgN dMlN fun 𝔐 _ w => fun ⟨F, f, a, b⟩ => w ⟨F, f, fun n => ml_mg (a n), b⟩
end
end LogicUnity.CrossRepo.WeakBase.Uni

'''
out=head+sysd+comp+mark+'end LogicUnity.CrossRepo.WeakBase.Ntg\n\n'+uni+uend+nat+'''#print axioms LogicUnity.CrossRepo.WeakBase.Ntg.ml_initial
#print axioms LogicUnity.CrossRepo.WeakBase.Ntg.ml_kap
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.mg_ml_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Std.mgSent_nat
'''
open(__file__.rsplit('/',1)[0]+'/RoadWeakBaseNtOrdSys.lean','w').write(out)
