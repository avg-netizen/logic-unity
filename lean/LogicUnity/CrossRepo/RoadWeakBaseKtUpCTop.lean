import LogicUnity.CrossRepo.RoadWeakBaseKtUpLow
import LogicUnity.CrossRepo.RoadWeakBaseKtOrdTop

/-!
# WEAK BASE, the systems K and K⁺ one above the other

* **`kk_w0`: each expression of K is below w₀ = ⟨4; seed, seed; []⟩** (`w0`), a member of K⁺ (`kp_w0`). `kp_mv_iff`: when ⟨n;p,q;s⟩ with n < 4 is in K⁺.
* `kpSent_nat`, `kkSent_nat`: no sequence in K⁺ descends, and none in K, on ℕ.

This is the height for the separation in `RoadWeakBaseKtUpCEnd`; after `RoadWeakBaseKtOrdTop`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ktp
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n p q s u v : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Cml (seed_lt)
open Kto (Kk Kks kk_iff kks_iff kk_seed kks_nil kks_one kks_cons sig_kk sig_kks Shk)

set_option autoImplicit false

theorem kp_mv_iff (h : n < sig4) : Kp (mv n p q s) ↔ Kp p ∧ Kp q ∧ Kps s := by
  refine ⟨fun k => ?_, fun ⟨a, b, c⟩ => kp_mv h a b c⟩
  rcases (kp_iff.mp k).resolve_left (mv_ne _ _ _ _) with w | ⟨-, -, a⟩
  · have e : hd (mv n p q s) = sig4 := by rcases w with w | w | w <;> rw [w] <;> exact hd_mv _ _ _ _
    rw [hd_mv] at e; exact absurd h (by rw [e]; exact lt_irrefl _)
  · rwa [t1_mv, t2_mv, t3_mv] at a
theorem kp_w0 : Kp (w0 : 𝔐.N) := kp_wm (.inl rfl)

/-! ### K below w₀ -/

theorem kk_top_all (v0 : v ≠ 0) (hv : hd v = sig4) (u : 𝔐.N) : (Kk u → cE u v = .lt) ∧ (Kks u → cC u (tm (v + 1) 0 0) = .lt) := by
  refine strong1 (R := fun u => (Kk u → cE u v = .lt) ∧ (Kks u → cC u (tm (v + 1) 0 0) = .lt)) (by unfold tm; odd [ofn_cE.app2, ofn_cC.app2, sig_kk.ap1, sig_kks.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact seed_lt v0
    obtain ⟨e, sh, a, b, c⟩ := (kk_iff.mp h).resolve_left u0
    have a := (ih _ (t1_lt u0)).1 a; have b := (ih _ (t2_lt u0)).1 b; have c := (ih _ (t3_lt u0)).2 c
    have k3 : s3 u v = .lt := by rw [s3_eq]; exact c
    have k1 : s1 u v = .lt := by
      simp only [s1, S1, S2, a, b, sel_lt]; exact k3
    rw [cE_ne u0 v0, if_pos (show hd u < hd v by rw [hv]; exact sh), k1]
  · by_cases u0 : u = 0
    · rw [u0]; exact cC_zero (tm_ne _ _ _)
    obtain ⟨o, -, -, a, -⟩ := (kks_iff.mp h).resolve_left u0
    rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA_ne o (by rw [op_tm]; exact succ_ne_zero _), ato_tm, pd_succ, (ih _ (ato_lt u0)).1 a]; rfl
/-- **Each expression of K is below w₀.** -/
theorem kk_w0 (h : Kk u) : cE u w0 = .lt := (kk_top_all (mv_ne _ _ _ _) (hd_mv _ _ _ _) u).1 h
/-- The parts of a member of K⁺ that is not the seed are in K⁺. -/
theorem kp_parts (h : Kp u) (u0 : u ≠ 0) : u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Kp (t1 u) ∧ Kp (t2 u) ∧ Kps (t3 u) := by
  rcases (kp_iff.mp h).resolve_left u0 with (rfl | rfl | rfl) | ⟨e, -, a⟩
  · simp only [w0, hd_mv, t1_mv, t2_mv, t3_mv]; exact ⟨trivial, kp_seed, kp_seed, kps_nil⟩
  · simp only [w1, hd_mv, t1_mv, t2_mv, t3_mv]; exact ⟨trivial, kp_seed, kp_seed, kps_one kp_seed⟩
  · simp only [w2, hd_mv, t1_mv, t2_mv, t3_mv]
    refine ⟨trivial, kp_seed, kp_seed, kps_cons kp_seed (kps_one kp_seed) (.inr ?_)⟩
    rw [ST_eq, cA_ne (by rw [op_tm]; exact succ_ne_zero _) (by rw [op_tm]; exact succ_ne_zero _), ato_tm, ato_tm, cE_refl, xp_tm, xp_tm, cN_refl]; simp
  · exact ⟨e, a⟩
end LogicUnity.CrossRepo.WeakBase.Ktp

/-! ### On ℕ -/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above.Product RCA0 Ktp

set_option autoImplicit false

local notation "EE" => (fun x : Ordinal.{0} => Ordinal.epsilon x)

/-- **On ℕ each member of K⁺ is the code of an expression with sorted sums**, and the same for sums. -/
theorem kp_expr (x : ℕ) : (Kp (show standard.N from x) → ∃ u : Expr, ce u = x ∧ u.WF EE) ∧ (Kps (show standard.N from x) → ∃ s : Cnf, cs s = x ∧ cnfSorted EE s) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases x0 : (show standard.N from x) = 0
      · exact ⟨.seed, x0.symm, trivial⟩
      · obtain ⟨e, a, b, c⟩ := kp_parts h x0
        obtain ⟨p, hp, wp⟩ := (ih _ (t1_lt x0)).1 a
        obtain ⟨q, hq, wq⟩ := (ih _ (t2_lt x0)).1 b
        obtain ⟨s, hs, ws⟩ := (ih _ (t3_lt x0)).2 c
        exact ⟨.move (hd (show standard.N from x)) p q s, by rw [ce, hp, hq, hs]; exact e.symm, wp, wq, ws.1, ws.2⟩
    · by_cases x0 : (show standard.N from x) = 0
      · exact ⟨[], x0.symm, trivial, trivial⟩
      · obtain ⟨o, e, g, a, b⟩ := (kps_iff.mp h).resolve_left x0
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
/-- **`kpSent` is true on ℕ.** -/
theorem kpSent_nat : Tru standard Uni.kpSent := (Uni.tru_kpSent _).mpr fun ⟨F, f, p, r⟩ => by
  choose g e w using fun n : ℕ => (kp_expr _).1 (p n)
  obtain ⟨n, no⟩ := WellFounded.not_rel_apply_succ (r := fun a b : Ordinal.{0} => a < b) fun n => (g n).val EE
  refine no ?_
  have c := cmpExpr_spec epsilon_jump (w (n + 1)) (w n)
  rw [← cE_std, e, e, show cE (f.val (n + 1 : ℕ)) (f.val n) = .lt from r n] at c
  exact c
/-- **`kkSent` is true on ℕ.** -/
theorem kkSent_nat : Tru standard Uni.kkSent := (Uni.tru_kkSent _).mpr fun ⟨F, f, a, b⟩ => (Uni.tru_kpSent _).mp kpSent_nat ⟨F, f, fun n => kk_kp (a n), b⟩
end LogicUnity.CrossRepo.WeakBase.Std
