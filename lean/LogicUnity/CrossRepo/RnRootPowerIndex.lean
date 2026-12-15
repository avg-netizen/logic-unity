import LogicUnity.CrossRepo.RnRootPower

/-! Counting canonical maxima below the shared roots. -/
namespace LogicUnity.CrossRepo.RnRootPower
open Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh rows1_trans laws root root_min root_mem root_le)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open scoped Ordinal

variable {rows : Rows}

open RnCanonicalValueLimit Proofs.N61 RnIndexCalibration
open LogicUnity.TrackA (U)

local notation "Q" => (ε₀ : Ord) * ω ^ 2

/-- Before the first witness for B_w(k), a wall occurs within B_w(k)
of every point. Appending P adds ε₀ to its canonical index. -/
theorem block (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k)
    {u : Ord} (hu : u < rootMin rows k) (v : canonicalRange 2) (hv : u + Q ≤ v.val) :
    ∃ a : canonicalRange 2, u ≤ a.val ∧ valueIndex a + ε₀ < valueIndex v := by
  have hd : 0 < Bw k := by simpa [Bw] using Bw_strictMono hk
  have hr := root_le (laws hR) u
  obtain ⟨H,hH,e⟩ := endpoint (x := root (rows 1) u) hR hd
    (fun r => (hr.trans_lt hu).not_ge ((rootMin_isLeast hR hk).2 r))
  have w : HardWall rows H := RnKappaIndex.wall_of_isLh (laws hR) (root_min (laws hR) u) e
  have h : H+P < v.val := by
    apply lt_of_lt_of_le _ hv
    apply lt_of_le_of_lt (add_le_add (hH.le.trans (add_le_add hr le_rfl)) le_rfl)
    rw [add_assoc]
    exact (add_lt_add_iff_left _).2 (Bw_lt_top (k+1))
  have hl := h.trans (RnKappaIndex.canonical_lt_coreBound v)
  let a : canonicalRange 2 := ⟨H, (RnKappaIndex.mem_canonicalRange_iff hR).2
    ⟨le_self_add.trans_lt hl, w⟩⟩
  let b : canonicalRange 2 := ⟨H+P, (RnKappaIndex.mem_canonicalRange_iff hR).2
    ⟨hl, hardWall_add hR w (hardWall_P hR)⟩⟩
  refine ⟨a,e.2 (root_mem (laws hR) u),?_⟩
  rw [← valueIndex_P, ← valueIndex_add a Pv b rfl]
  exact (valueIndex_lt_iff b v).2 h

theorem count (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k)
    (β : Ord) (hb : Q * β ≤ rootMin rows k) (v : canonicalRange 2) (hv : Q * β ≤ v.val) :
    ε₀ * β ≤ valueIndex v := by
  induction β using WellFoundedLT.induction generalizing v with
  | ind β ih =>
    apply le_of_forall_lt
    intro α hα
    have ep := RnFirstPairWitness.eps_pos
    have qp : 0 < Q := mul_pos ep (pow_pos omega0_pos _)
    have hg := (lt_mul_iff_div_lt ep.ne').1 hα
    have lt := (mul_lt_mul_iff_of_pos_left qp).2 hg
    have le := mul_le_mul_of_nonneg_left (Order.add_one_le_of_lt hg) qp.le
    rw [mul_add_one] at le
    obtain ⟨a,ha,h⟩ := block hR hk (lt.trans_le hb) v (le.trans hv)
    have hi := ih _ hg (lt.le.trans hb) a ha
    have s := lt_mul_succ_div α ep.ne'
    rw [Order.succ_eq_add_one, mul_add_one] at s
    exact (s.trans_le (add_le_add hi le_rfl)).trans h

theorem scale {j : ℕ} (hj : 0 < j) :
    Q * (ε₀ : Ord) ^ (j : Ord) = (ε₀ : Ord) ^ ((j+1 : ℕ) : Ord) := by
  have p : IsPrincipal (· + ·) (ε₀ : Ord) := by
    simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow (ε₀ : Ord)
  have ht : (2 : Ord) < ε₀ :=
    (show (2:Ord) < ω by simpa using natCast_lt_omega0 2).trans (omega0_lt_epsilon 0)
  have h : (ω : Ord) ^ 2 * ε₀ = ε₀ := by
    calc
      _ = ω ^ (2 : Ord) * ω ^ (ε₀ : Ord) := by
        rw [omega0_opow_epsilon, show (2:Ord) = ↑(2:ℕ) by norm_cast, opow_natCast]
      _ = ε₀ := by rw [← opow_add, p.add_eq_right ht, omega0_opow_epsilon]
  rw [mul_assoc, RnSigmaOmegaOmega.natCast_succ_eq, opow_add, opow_one]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [RnSigmaOmegaOmega.natCast_succ_eq, opow_add, opow_one, ← mul_assoc (ω ^ 2 : Ord), h]


theorem index_zero (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    valueIndex (Wv k 0) = (ε₀ : Ord) ^ (k : Ord) := by
  apply le_antisymm ((RnRootK.valueIndex_W0_le_rootMin hR hk).trans (upper hR hk))
  have hw : rootMin rows k ≤ (Wv k 0).val := by
    change _ ≤ RnSharedRootCode.value k 0
    rw [RnRootK.value_zero hR hk]
    exact le_self_add
  match k with
  | 1 =>
    rw [Nat.cast_one, opow_one, ← valueIndex_P]
    apply le_of_not_gt
    intro h
    have h' : RnSharedRootCode.value 1 0 < P := (valueIndex_lt_iff _ _).1 h
    rw [RnRootK.value_zero hR hk, Bw_one] at h'
    exact h'.not_ge le_add_self
  | i+2 =>
    have hb := (scale (Nat.succ_pos i)).le.trans (exact_root hR hk).ge
    have hc := count hR hk _ hb _ (hb.trans hw)
    rw [show i+2 = (i+1)+1 from rfl, RnSigmaOmegaOmega.natCast_succ_eq, opow_add, opow_one]
    exact hc

theorem kappa (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    RnKappaIndex.IsKappaIndex (rows 1) (rootMin rows k) ((ε₀ : Ord) ^ (k : Ord)) :=
  (RnRootK.valueIndex_W0_iff hR hk _).1 (index_zero hR hk)

theorem index_W {k : ℕ} (hk : 0 < k) (n : ℕ) :
    valueIndex (Wv k n) = (ε₀ : Ord) ^ (k : Ord) + n := by
  rw [RnRootK.valueIndex_W hk, index_zero RnWilken313.presents_rows hk]

open RnSharedRootBoundary in
theorem rooted_index_eq_rank (k n : ℕ) :
    valueIndex (RnEncoderFamilies.familyValue (.rooted k n)) = rank (.rooted k n) := by
  rw [RnRootK.familyValue_rooted, RnRootK.rank_rooted, index_W (by omega)]

open RnSharedRootBoundary in
theorem encoder_extends_rooted (k n : ℕ) :
    ∃ h : U.t (source (.rooted k n)) < canonicalAnswer 2,
      RnEncoderUnitForest.encoder 2 (source (.rooted k n)) h =
        RnEncoderFamilies.familyValue (.rooted k n) := by
  have h : U.t (source (.rooted k n)) < canonicalAnswer 2 := by
    rw [source_value, ← rooted_index_eq_rank]
    exact valueIndex_lt_answer _
  exact ⟨h, (RnEncoderFamilies.encoder_extends_iff _ h).2 (rooted_index_eq_rank k n)⟩

#print axioms kappa
#print axioms index_W
#print axioms encoder_extends_rooted
end LogicUnity.CrossRepo.RnRootPower
