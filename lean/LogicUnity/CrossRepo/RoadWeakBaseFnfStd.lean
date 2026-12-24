import LogicUnity.CrossRepo.RoadWeakBaseFnfSen
import LogicUnity.CrossRepo.RoadWeakBaseRstStd
import LogicUnity.CrossRepo.RoadWeakBaseRcoCov
import LogicUnity.CrossRepo.RoadWeakBaseKruStd
import LogicUnity.CrossRepo.RoadMixedDseCharts
import LogicUnity.CrossRepo.RoadMixedMinimaParser
import Mathlib.Combinatorics.Compactness

/-!
# WEAK BASE: the finite form of covering is true on ℕ

* `rcg_pat`: on ℕ a recognized list is the code of a valid tape. `rcg_finite`: there are finitely many with at most N rows.
* **`ffmB_nat`**: the finite form holds on ℕ with any function B(k, i) in place of 2^(k^(i+1)). The proof is by compactness from the good pairs of all infinite sequences (`cov_good` with KT(Σ) on ℕ); it gives no bound for n.
* **`ffm_nat`**, **`ffmSent_nat`**: `Ffm` and the sentence are true on ℕ. No hypothesis is left.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Std RCA0
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.WeakBase.Kru LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above.Product

set_option autoImplicit false

theorem base_eps (j : ℕ) (h : 4 < j) : TapeText.T 0 j = epsStep j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  simp [TapeText.T, TapeText.ren, TapeText.node, epsStep, nodeRow, BOGainMultiplication.stub]
  omega
/-- On ℕ a recognized list is the code of a valid tape. -/
theorem rcg_pat {U : standard.N} (l : Ls U) (h : Rcg U) : ∃ P : Pat, Valid P ∧ ct P = U := by
  obtain ⟨p, hp, e⟩ := leg_std.mp (srcT_leg U)
  refine ⟨p.tape epsStep, (Mixed.literal epsilon_jump p hp).1, ?_⟩
  have := (Rco.rcg_rows l h).1
  rw [← e, show (0 : standard.N) = nn 0 from rfl, RR_std, stm_std, ct_app, TapeText.rows_agree _ _ base_eps] at this
  exact this
/-- There are finitely many with at most N rows. -/
theorem rcg_finite (N : ℕ) : {U : standard.N | Ls U ∧ Rcg U ∧ leng U ≤ nn N}.Finite := by
  refine ((Set.finite_iUnion fun m : Fin (N + 1) => (MainBench.Dse.valid_finite m)).image ct).subset ?_
  rintro U ⟨l, h, b⟩
  obtain ⟨P, v, rfl⟩ := rcg_pat l h
  rw [ct_len, nn_le] at b
  exact ⟨P, Set.mem_iUnion.mpr ⟨⟨P.length, by omega⟩, v, rfl⟩, rfl⟩

/-- **The finite form with any bound B on ℕ.** -/
theorem ffmB_nat (B : ℕ → ℕ) : ∃ n : ℕ, ∀ f : ℕ → standard.N, (∀ i, i < n → Ls (f i) ∧ Rcg (f i) ∧ leng (f i) ≤ nn (B i)) → ∃ i j, i < j ∧ j < n ∧ Cov (f i) (f j) := by
  classical
  by_contra r
  push Not at r
  let A (i : ℕ) := {U : standard.N // Ls U ∧ Rcg U ∧ leng U ≤ nn (B i)}
  have fin (i : ℕ) : Finite (A i) := rcg_finite (B i)
  have d (i : ℕ) : A i := by
    choose f h _ using r (i + 1)
    exact ⟨f i, h i (Nat.lt_succ_self i)⟩
  have p (s : Finset ℕ) : ∃ f : (i : ℕ) → A i, ∀ i ∈ s, ∀ j ∈ s, i < j → ¬ Cov (f i).1 (f j).1 := by
    obtain ⟨f, l, a⟩ := r (s.sup id + 1)
    refine ⟨fun i => if h : i < s.sup id + 1 then ⟨f i, l i h⟩ else d i, fun i _ j hj ij => ?_⟩
    have b : j < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
    simp only [dif_pos (ij.trans b), dif_pos b]
    exact a i j ij b
  choose f u using p
  obtain ⟨g, a⟩ := Finset.rado_selection f
  obtain ⟨i, j, h, t⟩ := good_std.mp (cov_good Uni.kt_nat) (fun i => (g i).1) fun i => (g i).2.2.1
  obtain ⟨s, l, b⟩ := a {i, j}
  rw [b i (by simp), b j (by simp)] at t
  exact u s i (l (by simp)) j (l (by simp)) h t
/-- **The finite form of covering is true on ℕ.** -/
theorem ffm_nat : Ffm standard := fun k => by
  obtain ⟨n, h⟩ := ffmB_nat fun i => pw (𝔐 := standard) (1 + 1) (pw k (nn i + 1))
  exact ⟨nn n, fun s hs => h (fun i => ent s (nn i)) hs⟩
/-- **`ffmSent` is true on ℕ.** -/
theorem ffmSent_nat : Syn.Tru standard ffmSent := (tru_ffmSent _).mpr ffm_nat
end LogicUnity.CrossRepo.WeakBase.Fnf
