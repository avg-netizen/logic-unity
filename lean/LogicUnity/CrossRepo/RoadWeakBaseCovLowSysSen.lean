import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysDef
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen
import LogicUnity.CrossRepo.RoadWeakBaseFinSourceStd
import LogicUnity.CrossRepo.RoadWeakBaseLoeStd

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, part 2: the laws of M_ℓ, and the sentence

* `ml_ell`, `ml_om`: ℓ and Ω are in M_ℓ. `cE_lin`: the comparator is a linear preorder on all expressions, so also on M_ℓ.
* **`mo_ml`**: M is a part of M_ℓ. **`mo_top`**: each expression of M is below each ⟨2;0,q;s⟩ with q ≠ 0. **`mo_initial`**: M is an initial part: what is in M_ℓ and at most an expression of M is in M.
* **`mlSent`**: no sequence in M_ℓ descends. `tru_mlSent`: what it says in a model of RCA₀.
* **`ml_mo_prv`, `ml_nd_prv`**: RCA₀ derives `mlSent ⟹ moSent` and `mlSent ⟹ ndSent`.
* `ml_expr`: on ℕ, each member of M_ℓ is the code of an expression with sorted sums; so it has an ordinal as value, and the order is that of the values. **`mlSent_nat`**: `mlSent` is true on ℕ.

Not here: the implication `covcSent ⟹ mlSent`; anything on the order type.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cml
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n p q s u v w x y : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK Swo

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Laws -/

/-- **The comparator is a linear preorder**, on all expressions. -/
theorem cE_lin : (∀ u : 𝔐.N, cE u u = .eq) ∧ (∀ u v : 𝔐.N, cE u v = (cE v u).swap) ∧ (∀ u v w : 𝔐.N, cE u v ≠ .gt → cE v w ≠ .gt → cE u w ≠ .gt) ∧ ∀ u v : 𝔐.N, cE u v ≠ .gt ∨ cE v u ≠ .gt :=
  ⟨cE_refl, cE_swap, fun _ _ _ => cE_le, cE_total⟩
theorem mls_one (h : Ml x) : Mls (tm (x + 1) 0 0) :=
  mls_iff.mpr (.inr ⟨by rw [op_tm]; exact succ_ne_zero _, by rw [op_tm, tl_tm], .inl (tl_tm _ _ _), by rw [ato_tm, pd_succ]; exact h, by rw [tl_tm]; exact mls_nil⟩)
theorem ml_om : Ml (Om : 𝔐.N) := ml_mv.mpr ⟨.inl rfl, ml_seed, ml_seed, mls_one (ml_mv.mpr ⟨.inl rfl, ml_seed, ml_seed, mls_nil⟩)⟩
/-- **ℓ is in M_ℓ.** -/
theorem ml_ell : Ml (ell : 𝔐.N) := ml_mv.mpr ⟨.inl rfl, ml_seed, ml_om, mls_nil⟩

theorem mo_ml' (u : 𝔐.N) : (Mo u → Ml u) ∧ (Ms u → Mls u) := by
  refine strong1 (R := fun u => (Mo u → Ml u) ∧ (Ms u → Mls u)) (by rdd [sig_mo.ap1, sig_ms.ap1, sig_ml.ap1, sig_mls.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact ml_seed
    obtain ⟨e, sh, a, b, c⟩ := (mo_iff.mp h).resolve_left u0
    refine ml_iff.mpr (.inr ⟨e, ?_, (ih _ (t1_lt u0)).1 a, (ih _ (t2_lt u0)).1 b, (ih _ (t3_lt u0)).2 c⟩)
    rcases sh with m | m | ⟨m, k, l⟩
    exacts [.inl m, .inr (.inl m), .inr (.inr ⟨m, k, by rw [l]; exact seed_le _⟩)]
  · by_cases u0 : u = 0
    · rw [u0]; exact mls_nil
    obtain ⟨o, e, g, a, b⟩ := (ms_iff.mp h).resolve_left u0
    exact mls_iff.mpr (.inr ⟨o, e, g, (ih _ (ato_lt u0)).1 a, (ih _ (tl_lt u0)).2 b⟩)
/-- **M is a part of M_ℓ.** -/
theorem mo_ml (h : Mo u) : Ml u := (mo_ml' u).1 h

theorem seed_lt (h : v ≠ 0) : cE 0 v = .lt := by rw [cE_def, SE, if_pos rfl, if_neg h]
theorem top_all (v0 : v ≠ 0) (hv : hd v = 1 + 1) (e1 : t1 v = 0) (e2 : t2 v ≠ 0) (u : 𝔐.N) : (Mo u → cE u v = .lt) ∧ (Ms u → cC u (tm (v + 1) 0 0) = .lt) := by
  refine strong1 (R := fun u => (Mo u → cE u v = .lt) ∧ (Ms u → cC u (tm (v + 1) 0 0) = .lt)) (by unfold tm; odd [ofn_cE.app2, ofn_cC.app2, sig_mo.ap1, sig_ms.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact seed_lt v0
    obtain ⟨e, sh, a, b, c⟩ := (mo_iff.mp h).resolve_left u0
    have a := (ih _ (t1_lt u0)).1 a; have b := (ih _ (t2_lt u0)).1 b; have c := (ih _ (t3_lt u0)).2 c
    have k3 : s3 u v = .lt := by rw [s3_eq]; exact c
    have k1 : s1 u v = .lt := by
      simp only [s1, S1, S2, a, b, sel_lt]; exact k3
    have low (l : hd u < hd v) : cE u v = .lt := by rw [cE_ne u0 v0, if_pos l, k1]
    rcases sh with m | ⟨m, -⟩ | ⟨m, d1, d2⟩
    · exact low (by rw [m, hv]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _))
    · exact low (by rw [m, hv]; exact lt_succ_self _)
    · rw [cE_ne u0 v0, m, hv, if_neg (lt_irrefl _), if_neg (lt_irrefl _), d1, e1, cE_refl, sel_eq, d2, seed_lt e2, sel_lt, k3]
  · by_cases u0 : u = 0
    · rw [u0]; exact cC_zero (tm_ne _ _ _)
    obtain ⟨o, -, -, a, -⟩ := (ms_iff.mp h).resolve_left u0
    rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA_ne o (by rw [op_tm]; exact succ_ne_zero _), ato_tm, pd_succ, (ih _ (ato_lt u0)).1 a]; rfl
/-- **Each expression of M is below each ⟨2;0,q;s⟩ with q ≠ 0.** -/
theorem mo_top (h : Mo u) (q0 : q ≠ 0) : cE u (mv (1 + 1) 0 q s) = .lt :=
  (top_all (mv_ne _ _ _ _) (hd_mv _ _ _ _) (t1_mv _ _ _ _) (by rw [t2_mv]; exact q0) u).1 h
/-- **M is an initial part of M_ℓ.** -/
theorem mo_initial (hu : Mo u) (hv : Ml v) (l : cE v u ≠ .gt) : Mo v := by
  refine (strong1 (R := fun v => (Ml v → cE v u ≠ .gt → Mo v) ∧ (Mls v → (v ≠ 0 → cE (ato v) u ≠ .gt) → Ms v)) (by odd [ofn_cE.app2, sig_mo.ap1, sig_ms.ap1, sig_ml.ap1, sig_mls.ap1, Fn.ato]) (fun v ih => ⟨fun h l => ?_, fun h l => ?_⟩) v).1 hv l
  · by_cases v0 : v = 0
    · rw [v0]; exact mo_seed
    obtain ⟨e, sh, a, b, c⟩ := (ml_iff.mp h).resolve_left v0
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    refine mo_iff.mpr (.inr ⟨e, ?_, (ih _ (t1_lt v0)).1 a (cE_le (lt_le p1) l), (ih _ (t2_lt v0)).1 b (cE_le p2 l), (ih _ (t3_lt v0)).2 c fun s0 => cE_le (ato_le_of s0 ((mls_iff.mp c).resolve_left s0).1 p4) l⟩)
    rcases sh with m | m | ⟨m, k, -⟩
    · exact .inl m
    · exact .inr (.inl m)
    · refine .inr (.inr ⟨m, k, ?_⟩)
      by_contra q0
      exact l (by rw [cE_swap, (top_all v0 m k q0 u).1 hu]; rfl)
  · by_cases v0 : v = 0
    · rw [v0]; exact ms_nil
    obtain ⟨o, e, g, a, b⟩ := (mls_iff.mp h).resolve_left v0
    refine ms_iff.mpr (.inr ⟨o, e, g, (ih _ (ato_lt v0)).1 a (l v0), (ih _ (tl_lt v0)).2 b fun c0 => ?_⟩)
    have := ST_atom (g.resolve_left c0)
    rw [cA_ne ((mls_iff.mp b).resolve_left c0).1 o] at this
    exact cE_le this (l v0)

/-! ### M_ℓ as one class with a mark for expressions and sums -/

/-- 0 for expressions, 1 for sums. -/
def Lx (k x : 𝔐.N) : Prop := (k = 0 ∧ Ml x) ∨ (k = 1 ∧ Mls x)
theorem sig_lx : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Lx (v 0) (v 1) := by unfold Lx; rdd [sig_ml.ap1, sig_mls.ap1]
/-- One step of the recursion. -/
def LStep (R : 𝔐.N → 𝔐.N → Prop) (k x : 𝔐.N) : Prop :=
  (k = 0 ∧ (x = 0 ∨ x = mv (hd x) (t1 x) (t2 x) (t3 x) ∧ (hd x = 0 ∨ (hd x = 1 ∧ t1 x = 0) ∨ (hd x = 1 + 1 ∧ t1 x = 0 ∧ ¬ cE (t2 x) ell = .gt)) ∧ R 0 (t1 x) ∧ R 0 (t2 x) ∧ R 1 (t3 x))) ∨
  (k = 1 ∧ (x = 0 ∨ ¬ op x = 0 ∧ x = tm (op x) 0 (tl x) ∧ (tl x = 0 ∨ ¬ ST cE (tl x) x = .gt) ∧ R 0 (ato x) ∧ R 1 (tl x)))
theorem lx_iff {k x : 𝔐.N} : Lx k x ↔ LStep Lx k x := by
  have a (y : 𝔐.N) : Lx 0 y ↔ Ml y := by simp [Lx, one_ne.symm]
  have b (y : 𝔐.N) : Lx 1 y ↔ Mls y := by simp [Lx, one_ne]
  rw [LStep, a, a, a, b, b, show (hd x = 0 ∨ (hd x = 1 ∧ t1 x = 0) ∨ (hd x = 1 + 1 ∧ t1 x = 0 ∧ ¬ cE (t2 x) ell = .gt)) = Shl x from rfl]
  exact or_congr (and_congr_right fun _ => ml_iff) (and_congr_right fun _ => mls_iff)
end LogicUnity.CrossRepo.WeakBase.Cml

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn Ksw Swo Cml

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open Classical in
def dLx : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Lx (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun 𝔐 _ R k x => LStep R k x) (by unfold LStep ell; dfr [DfF.mv, DfF.tm, DfF.op, DfF.ato, DfO.app2 dST, DfO.app2 dcE]) (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_lx) (fun _ _ _ _ => lx_iff) fun 𝔐 _ R R' k x h => by
    by_cases e : x = 0
    · simp [LStep, e]
    · rw [LStep, LStep, h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (ato_lt e), h _ _ (tl_lt e)]
def dMl : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Ml (v 0 : 𝔐.N) :=
  (Df.ap2 (P := fun 𝔐 _ k x => Lx k x) dLx .zero (.var 0)).cast fun 𝔐 _ v _ => by simp [Lx, one_ne.symm]
def dMlLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => cE (v 0 : 𝔐.N) (v 1) = .lt := by dfr [DfO.app2 dcE]
/-- No sequence in M_ℓ descends. -/
def dMlN : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ml (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt :=
  .noDesc (P := fun _ _ u => Ml u) (E := fun _ _ u v => cE u v = .lt) dMl dMlLt
/-- **No sequence in the system M_ℓ descends**, as a sentence. -/
def mlSent : Sentence := dMlN.φ
/-- **What `mlSent` says in a model of RCA₀.** -/
theorem tru_mlSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 mlSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ml (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := dMlN.tru_iff 𝔐
/-- In every model of RCA₀: if no sequence in M_ℓ descends, then none in M. -/
theorem ml_mo_model (𝔐 : Model.{0}) [RCA0 𝔐] (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ml (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mo (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := fun ⟨F, f, a, b⟩ => w ⟨F, f, fun n => mo_ml (a n), b⟩
/-- **RCA₀ derives: if no sequence in M_ℓ descends, then none in M.** -/
theorem ml_mo_prv : Prv RCA (mlSent ⟹ moSent) := prv_imp dMlN dMoN fun 𝔐 _ w => ml_mo_model 𝔐 w
/-- **RCA₀ derives: if no sequence in M_ℓ descends, then no sequence of canonical codes does.** -/
theorem ml_nd_prv : Prv RCA (mlSent ⟹ ndSent) := prv_imp dMlN dNd fun 𝔐 _ w => nd_of_gf (sw_gf ((mo_model 𝔐).2.mpr (ml_mo_model 𝔐 w)))
end
end LogicUnity.CrossRepo.WeakBase.Uni

/-! ### On ℕ -/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above.Product RCA0 Cml

set_option autoImplicit false

local notation "EE" => (fun x : Ordinal.{0} => Ordinal.epsilon x)

/-- **On ℕ each member of M_ℓ is the code of an expression with sorted sums**, and the same for sums. -/
theorem ml_expr (x : ℕ) : (Ml (show standard.N from x) → ∃ u : Expr, ce u = x ∧ u.WF EE) ∧ (Mls (show standard.N from x) → ∃ s : Cnf, cs s = x ∧ cnfSorted EE s) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases x0 : (show standard.N from x) = 0
      · exact ⟨.seed, x0.symm, trivial⟩
      · obtain ⟨e, -, a, b, c⟩ := (ml_iff.mp h).resolve_left x0
        obtain ⟨p, hp, wp⟩ := (ih _ (t1_lt x0)).1 a
        obtain ⟨q, hq, wq⟩ := (ih _ (t2_lt x0)).1 b
        obtain ⟨s, hs, ws⟩ := (ih _ (t3_lt x0)).2 c
        exact ⟨.move (hd (show standard.N from x)) p q s, by rw [ce, hp, hq, hs]; exact e.symm, wp, wq, ws.1, ws.2⟩
    · by_cases x0 : (show standard.N from x) = 0
      · exact ⟨[], x0.symm, trivial, trivial⟩
      · obtain ⟨o, e, g, a, b⟩ := (mls_iff.mp h).resolve_left x0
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
/-- **`mlSent` is true on ℕ.** -/
theorem mlSent_nat : Tru standard Uni.mlSent := (Uni.tru_mlSent _).mpr fun ⟨F, f, p, r⟩ => by
  choose g e w using fun n : ℕ => (ml_expr _).1 (p n)
  obtain ⟨n, no⟩ := WellFounded.not_rel_apply_succ (r := fun a b : Ordinal.{0} => a < b) fun n => (g n).val EE
  refine no ?_
  have c := cmpExpr_spec epsilon_jump (w (n + 1)) (w n)
  rw [← cE_std, e, e, show cE (f.val (n + 1 : ℕ)) (f.val n) = .lt from r n] at c
  exact c
end LogicUnity.CrossRepo.WeakBase.Std
#print axioms LogicUnity.CrossRepo.WeakBase.Cml.mo_initial
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.ml_nd_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Std.mlSent_nat
