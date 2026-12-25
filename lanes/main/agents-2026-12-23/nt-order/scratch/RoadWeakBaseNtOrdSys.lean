import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen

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

/-! ### The system M_Γ -/

/-- The stages 0, 1, 2; at 1 and 2 the first part is the seed, at 2 the second is at most Γ. -/
def Shg (u : 𝔐.N) : Prop := hd u = 0 ∨ (hd u = 1 ∧ t1 u = 0) ∨ (hd u = 1 + 1 ∧ t1 u = 0 ∧ cE (t2 u) gam ≠ .gt)
theorem sig_shg : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Shg (v 0) := by unfold Shg; odd [ofn_cE.app2]

open Classical in
theorem mg_ex : ∃ P Q : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => Q (v 0)) ∧
    (∀ u, P u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shg u ∧ P (t1 u) ∧ P (t2 u) ∧ Q (t3 u)) ∧
    ∀ s, Q s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ P (ato s) ∧ Q (tl s) := by
  let p (s u : 𝔐.N) : Prop := fst (ent s u) = 1
  let q (s u : 𝔐.N) : Prop := snd (ent s u) = 1
  let A (u s : 𝔐.N) : Prop := u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shg u ∧ p s (t1 u) ∧ p s (t2 u) ∧ q s (t3 u)
  let B (u s : 𝔐.N) : Prop := u = 0 ∨ ¬ op u = 0 ∧ u = tm (op u) 0 (tl u) ∧ (tl u = 0 ∨ ¬ ST cE (tl u) u = .gt) ∧ p s (ato u) ∧ q s (tl u)
  have sA : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => A (v 0) (v 1) := by simp only [A, p, q]; tdd [Fn.mv, sig_shg.ap1]
  have sB : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => B (v 0) (v 1) := by simp only [B, p, q, tm]; odd [Fn.op, Fn.ato, Fn.xp, OFn.sig, ofn_ST.app2, ofn_cN.app2, ofn_cE.app2]
  obtain ⟨F, hF, eq⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if A u s then 1 else 0) (if B u s then 1 else 0)) (.pair (.ite sA (.const _) (.const _)) (.ite sB (.const _) (.const _)))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  refine ⟨fun u => fst (F u) = 1, fun u => snd (F u) = 1, by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, fst_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, snd_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (ato_lt u0), val _ (tl_lt u0), ne_eq]
/-- **u is in M_Γ.** -/
def Mg (u : 𝔐.N) : Prop := mg_ex.choose u
/-- s is a sorted sum of atoms in M_Γ, with all exponents 0. -/
def Mgs (s : 𝔐.N) : Prop := mg_ex.choose_spec.choose s
theorem sig_mg : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mg (v 0) := mg_ex.choose_spec.choose_spec.1
theorem sig_mgs : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mgs (v 0) := mg_ex.choose_spec.choose_spec.2.1
theorem mg_iff : Mg u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shg u ∧ Mg (t1 u) ∧ Mg (t2 u) ∧ Mgs (t3 u) := mg_ex.choose_spec.choose_spec.2.2.1 u
theorem mgs_iff : Mgs s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ Mg (ato s) ∧ Mgs (tl s) := mg_ex.choose_spec.choose_spec.2.2.2 s
@[simp] theorem mg_seed : Mg (0 : 𝔐.N) := mg_iff.mpr (.inl rfl)
@[simp] theorem mgs_nil : Mgs (0 : 𝔐.N) := mgs_iff.mpr (.inl rfl)
theorem mg_mv : Mg (mv n p q s) ↔ (n = 0 ∨ (n = 1 ∧ p = 0) ∨ (n = 1 + 1 ∧ p = 0 ∧ cE q gam ≠ .gt)) ∧ Mg p ∧ Mg q ∧ Mgs s := by
  rw [mg_iff, Shg, hd_mv, t1_mv, t2_mv, t3_mv]; simp
theorem mgs_go (h : Mgs s) : Go s := by
  refine strong1 (R := fun s => Mgs s → Go s) (by rdd [sig_mgs.ap1, sig_go.ap1]) (fun s ih h => ?_) s h
  by_cases s0 : s = 0
  · rw [s0]; exact go_nil
  obtain ⟨-, e, a, -, b⟩ := (mgs_iff.mp h).resolve_left s0
  have x : xp s = 0 := by rw [e, xp_tm]
  exact go_iff.mpr (.inr ⟨by rw [x]; exact e, by rw [x]; exact nf_iff.mpr (.inl rfl), a, ih _ (tl_lt s0) b⟩)


/-! ### M_ℓ in M_Γ -/

theorem mgs_one (h : Mg x) : Mgs (tm (x + 1) 0 0) :=
  mgs_iff.mpr (.inr ⟨by rw [op_tm]; exact succ_ne_zero _, by rw [op_tm, tl_tm], .inl (tl_tm _ _ _), by rw [ato_tm, pd_succ]; exact h, by rw [tl_tm]; exact mgs_nil⟩)
theorem mgs_cons (h : Mg x) (k : Mgs s) (g : s = 0 ∨ ST cE s (tm (x + 1) 0 s) ≠ .gt) : Mgs (tm (x + 1) 0 s) :=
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

/-! ### M_Γ as one class with a mark for expressions and sums -/

/-- 0 for expressions, 1 for sums. -/
def Gx (k x : 𝔐.N) : Prop := (k = 0 ∧ Mg x) ∨ (k = 1 ∧ Mgs x)
theorem sig_gx : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Gx (v 0) (v 1) := by unfold Gx; rdd [sig_mg.ap1, sig_mgs.ap1]
/-- One step of the recursion. -/
def GStep (R : 𝔐.N → 𝔐.N → Prop) (k x : 𝔐.N) : Prop :=
  (k = 0 ∧ (x = 0 ∨ x = mv (hd x) (t1 x) (t2 x) (t3 x) ∧ (hd x = 0 ∨ (hd x = 1 ∧ t1 x = 0) ∨ (hd x = 1 + 1 ∧ t1 x = 0 ∧ ¬ cE (t2 x) gam = .gt)) ∧ R 0 (t1 x) ∧ R 0 (t2 x) ∧ R 1 (t3 x))) ∨
  (k = 1 ∧ (x = 0 ∨ ¬ op x = 0 ∧ x = tm (op x) 0 (tl x) ∧ (tl x = 0 ∨ ¬ ST cE (tl x) x = .gt) ∧ R 0 (ato x) ∧ R 1 (tl x)))
theorem gx_iff {k x : 𝔐.N} : Gx k x ↔ GStep Gx k x := by
  have a (y : 𝔐.N) : Gx 0 y ↔ Mg y := by simp [Gx, one_ne.symm]
  have b (y : 𝔐.N) : Gx 1 y ↔ Mgs y := by simp [Gx, one_ne]
  rw [GStep, a, a, a, b, b, show (hd x = 0 ∨ (hd x = 1 ∧ t1 x = 0) ∨ (hd x = 1 + 1 ∧ t1 x = 0 ∧ ¬ cE (t2 x) gam = .gt)) = Shg x from rfl]
  exact or_congr (and_congr_right fun _ => mg_iff) (and_congr_right fun _ => mgs_iff)
end LogicUnity.CrossRepo.WeakBase.Ntg

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn Ksw Swo Ntg

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open Classical in
def dGx : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Gx (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun 𝔐 _ R k x => GStep R k x) (by unfold GStep gam; dfr [DfF.mv, DfF.tm, DfF.op, DfF.ato, DfO.app2 dST, DfO.app2 dcE]) (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_gx) (fun _ _ _ _ => gx_iff) fun 𝔐 _ R R' k x h => by
    by_cases e : x = 0
    · simp [GStep, e]
    · rw [GStep, GStep, h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (ato_lt e), h _ _ (tl_lt e)]
def dMg : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Mg (v 0 : 𝔐.N) :=
  (Df.ap2 (P := fun 𝔐 _ k x => Gx k x) dGx .zero (.var 0)).cast fun 𝔐 _ v _ => by simp [Gx, one_ne.symm]
def dMgLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => cE (v 0 : 𝔐.N) (v 1) = .lt := by dfr [DfO.app2 dcE]
/-- No sequence in M_Γ descends. -/
def dMgN : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mg (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt :=
  .noDesc (P := fun _ _ u => Mg u) (E := fun _ _ u v => cE u v = .lt) dMg dMgLt
/-- **No sequence in the system M_Γ descends**, as a sentence. -/
def mgSent : Sentence := dMgN.φ
/-- **What `mgSent` says in a model of RCA₀.** -/
theorem tru_mgSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 mgSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mg (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := dMgN.tru_iff 𝔐
/-- **RCA₀ derives: if no sequence in M_Γ descends, then none in M_ℓ.** -/
theorem mg_ml_prv : Prv RCA (mgSent ⟹ mlSent) := prv_imp dMgN dMlN fun 𝔐 _ w => fun ⟨F, f, a, b⟩ => w ⟨F, f, fun n => ml_mg (a n), b⟩
end
end LogicUnity.CrossRepo.WeakBase.Uni

/-! ### On ℕ -/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above.Product RCA0 Ntg

set_option autoImplicit false

local notation "EE" => (fun x : Ordinal.{0} => Ordinal.epsilon x)

/-- **On ℕ each member of M_Γ is the code of an expression with sorted sums**, and the same for sums. -/
theorem mg_expr (x : ℕ) : (Mg (show standard.N from x) → ∃ u : Expr, ce u = x ∧ u.WF EE) ∧ (Mgs (show standard.N from x) → ∃ s : Cnf, cs s = x ∧ cnfSorted EE s) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases x0 : (show standard.N from x) = 0
      · exact ⟨.seed, x0.symm, trivial⟩
      · obtain ⟨e, -, a, b, c⟩ := (mg_iff.mp h).resolve_left x0
        obtain ⟨p, hp, wp⟩ := (ih _ (t1_lt x0)).1 a
        obtain ⟨q, hq, wq⟩ := (ih _ (t2_lt x0)).1 b
        obtain ⟨s, hs, ws⟩ := (ih _ (t3_lt x0)).2 c
        exact ⟨.move (hd (show standard.N from x)) p q s, by rw [ce, hp, hq, hs]; exact e.symm, wp, wq, ws.1, ws.2⟩
    · by_cases x0 : (show standard.N from x) = 0
      · exact ⟨[], x0.symm, trivial, trivial⟩
      · obtain ⟨o, e, g, a, b⟩ := (mgs_iff.mp h).resolve_left x0
        obtain ⟨u, hu, wu⟩ := (ih _ (ato_lt x0)).1 a
        obtain ⟨s, hs, ws⟩ := (ih _ (tl_lt x0)).2 b
        obtain ⟨f, hf⟩ := (nf_std _).mp (nf_iff.mpr (.inl rfl) : NF (0 : standard.N))
        have ex : cs ((some u, f) :: s) = x := by rw [cs, hu, hs, hf, ato, pd_add o]; exact e.symm
        refine ⟨(some u, f) :: s, ex, ⟨wu, ws.1⟩, ?_⟩
        cases s with
        | nil => trivial
        | cons y t =>
          obtain ⟨o', f'⟩ := y
          refine ⟨?_, ws.2⟩
          have g := g.resolve_left (by rw [← hs, cs_zero]; simp)
          rw [← hs, show (show standard.N from x) = cs ((some u, f) :: (o', f') :: t) from ex.symm, ST_std] at g
          have c := cmpOptExp_spec epsilon_jump (o₁ := o') (o₂ := some u) (e₁ := f') (e₂ := f) (cnfSorted_head_opt_wf ws) wu
          revert g c; cases cmpOptExp o' f' (some u) f
          · exact fun _ c => le_of_lt c
          · exact fun _ c => le_of_eq c
          · exact fun g => (g rfl).elim
/-- **`mgSent` is true on ℕ.** -/
theorem mgSent_nat : Tru standard Uni.mgSent := (Uni.tru_mgSent _).mpr fun ⟨F, f, p, r⟩ => by
  choose g e w using fun n : ℕ => (mg_expr _).1 (p n)
  obtain ⟨n, no⟩ := WellFounded.not_rel_apply_succ (r := fun a b : Ordinal.{0} => a < b) fun n => (g n).val EE
  refine no ?_
  have c := cmpExpr_spec epsilon_jump (w (n + 1)) (w n)
  rw [← cE_std, e, e, show cE (f.val (n + 1 : ℕ)) (f.val n) = .lt from r n] at c
  exact c
end LogicUnity.CrossRepo.WeakBase.Std
#print axioms LogicUnity.CrossRepo.WeakBase.Ntg.ml_initial
#print axioms LogicUnity.CrossRepo.WeakBase.Ntg.ml_kap
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.mg_ml_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Std.mgSent_nat
