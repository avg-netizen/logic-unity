import LogicUnity.CrossRepo.RnSharedExactRoot
import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.RnIndexCalibrationEpsilon

/-!
# The least shared root `R_k`: κ-index, value index of `W(k,n)`, and the encoder

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-ROOTK-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.  `R_k = rootMin rows k`,
`T_k = Bw k = ε₀·(ω·k+1)`, `W(k,n) = RnSharedRootCode.value k n = R_k + T_k + n` (A-R1054).

* `rootMin_min1`: `R_k` is `≤₁`-minimal.
* `isLh_rootMin`: `lh(R_k) = R_k + T_k = W(k,0)` (the value is a hard wall).
* `root_value`: the root of `W(k,0)` is `R_k`.
* **`valueIndex_W0_iff`**: `ι(W(k,0)) = ξ ↔ R_k` is the `ξ`-th `≤₁`-minimal ordinal.
* **`valueIndex_W`**: `ι(W(k,n)) = ι(W(k,0)) + n`.
* **`encoder_extends_rooted_iff`**: the A-R1053 encoder keeps the shared-root value at the
  key `rooted k n` (rank `ε₀^(k+2) + n`) iff `R_(k+2)` is the `ε₀^(k+2)`-th
  `≤₁`-minimal ordinal.  The condition does not depend on `n`.
* `kappaIndex_le`: a κ-index is at most the ordinal; hence `ι(W(k,0)) ≤ R_k`
  (`valueIndex_W0_le_rootMin`) and the encoder condition forces `ε₀^k ≤ R_k`
  (`rootMin_ge_of_extends`).
* **`wall_mul_omega_le_rootMin`** (block law): every hard wall `H < R_k + T_k` has
  `H·ω ≤ R_k`.  Consequences: `rootMin_succ_ge` (`R_k·ω ≤ R_(k+1)`).
-/

namespace LogicUnity.CrossRepo.RnRootK

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall Bw)
open LogicUnity.CrossRepo.RnSharedExact
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnCanonicalValueLimit Proofs.N61 LogicUnity.TrackA
open LogicUnity.CrossRepo.RnAnFamily (rows1_between shift_down)
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. `R_k` is `≤₁`-minimal and `lh(R_k) = W(k,0)` -/

/-- `R_k` is `≤₁`-minimal: a lower point reaching it would reach `· + T_k` itself. -/
theorem rootMin_min1 (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    Min1 (rows 1) (rootMin rows k) := by
  intro u hu h
  have h2 := rows1_trans hR h (rootMin_isLeast hR hk).1
  have h3 : rows 1 u (u + Bw k) := rows1_between hR le_self_add (add_le_add hu.le le_rfl) h2
  exact absurd ((rootMin_isLeast hR hk).2 h3) (not_le.2 hu)

/-- Shared-root values are hard walls. -/
theorem value_hardWall (hR : presents (· ≤ 2) false rows) (k n : ℕ) :
    HardWall rows (RnSharedRootCode.value k n) :=
  canonical_hardWall hR (RnIndexCalibration.Wv k n)

theorem value_zero (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    RnSharedRootCode.value k 0 = rootMin rows k + Bw k := by
  rw [value_eq_rootMin hR hk 0]; simp

/-- **`lh(R_k) = R_k + T_k = W(k,0)`.** -/
theorem isLh_rootMin (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    IsLh (rows 1) (rootMin rows k) (rootMin rows k + Bw k) := by
  refine ⟨(rootMin_isLeast hR hk).1, fun y hy => not_lt.1 fun hlt => ?_⟩
  have hW := value_hardWall hR k 0
  rw [value_zero hR hk] at hW
  exact hW _ le_self_add y hlt hy

/-- The root of `W(k,0)` is `R_k`. -/
theorem root_value (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    root (rows 1) (RnSharedRootCode.value k 0) = rootMin rows k := by
  rw [value_zero hR hk]
  exact root_eq_of_isLh (laws hR) (rootMin_min1 hR hk) (isLh_rootMin hR hk)

/-! ### 2. Value index of `W(k,n)` -/

/-- **`ι(W(k,0)) = ξ` iff `R_k` is the `ξ`-th `≤₁`-minimal ordinal.** -/
theorem valueIndex_W0_iff (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (ξ : Ord) :
    valueIndex (RnIndexCalibration.Wv k 0) = ξ ↔ IsKappaIndex (rows 1) (rootMin rows k) ξ := by
  rw [valueIndex_eq_iff_kappaIndex hR]
  change IsKappaIndex (rows 1) (root (rows 1) (RnSharedRootCode.value k 0)) ξ ↔ _
  rw [root_value hR hk]

/-- `R_k` is the `ι(W(k,0))`-th `≤₁`-minimal ordinal. -/
theorem isKappaIndex_rootMin (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    IsKappaIndex (rows 1) (rootMin rows k) (valueIndex (RnIndexCalibration.Wv k 0)) :=
  (valueIndex_W0_iff hR hk _).1 rfl

/-- **`ι(W(k,n)) = ι(W(k,0)) + n`.** -/
theorem valueIndex_W {k : ℕ} (hk : 0 < k) (n : ℕ) :
    valueIndex (RnIndexCalibration.Wv k n) = valueIndex (RnIndexCalibration.Wv k 0) + n := by
  let b : canonicalRange 2 := ⟨(n : Ord), RnIndexCalibration.nat_mem RnIndexCalibration.one_mem n⟩
  have hb : valueIndex b = n := RnIndexCalibration.valueIndex_nat RnIndexCalibration.one_mem n b rfl
  rw [← hb]
  apply RnIndexCalibration.valueIndex_add
  change RnSharedRootCode.value k n = RnSharedRootCode.value k 0 + (n : Ord)
  rw [value_eq_rootMin RnWilken313.presents_rows hk n, value_zero RnWilken313.presents_rows hk]

theorem add_nat_right_cancel {a b : Ord} : ∀ n : ℕ, a + (n : Ord) = b + (n : Ord) → a = b
  | 0, h => by simpa using h
  | n + 1, h => by
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc, ← Order.succ_eq_add_one,
      ← Order.succ_eq_add_one] at h
    exact add_nat_right_cancel n (Order.succ_injective h)

/-- `ι(W(k,n)) = ξ + n` iff `R_k` is the `ξ`-th `≤₁`-minimal ordinal. -/
theorem valueIndex_W_iff (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ)
    (ξ : Ord) :
    valueIndex (RnIndexCalibration.Wv k n) = ξ + n ↔ IsKappaIndex (rows 1) (rootMin rows k) ξ := by
  rw [valueIndex_W hk n, ← valueIndex_W0_iff hR hk]
  exact ⟨add_nat_right_cancel n, fun h => by rw [h]⟩

/-! ### 3. The encoder at the shared-root keys -/

open LogicUnity.CrossRepo.RnSharedRootBoundary in
theorem familyValue_rooted (k n : ℕ) :
    RnEncoderFamilies.familyValue (Key.rooted k n) = RnIndexCalibration.Wv (k + 2) n := rfl

open LogicUnity.CrossRepo.RnSharedRootBoundary in
theorem rank_rooted (k n : ℕ) :
    rank (Key.rooted k n) = (ε₀ : Ord) ^ ((k + 2 : ℕ) : Ord) + n :=
  RnCrossBlockSource.rootedKeyValue_power (k + 2) n

open LogicUnity.CrossRepo.RnSharedRootBoundary in
/-- **Encoder criterion on the W family.** The order-type continuous encoder (A-R1053)
keeps the shared-root value at `rooted k n` (rank `ε₀^(k+2) + n`) iff `R_(k+2)` is the
`ε₀^(k+2)`-th `≤₁`-minimal ordinal, for any presentation. -/
theorem encoder_extends_rooted_iff (hR : presents (· ≤ 2) false rows) (k n : ℕ)
    (h : U.t (source (Key.rooted k n)) < canonicalAnswer 2) :
    RnEncoderUnitForest.encoder 2 (source (Key.rooted k n)) h =
        RnEncoderFamilies.familyValue (Key.rooted k n) ↔
      IsKappaIndex (rows 1) (rootMin rows (k + 2)) ((ε₀ : Ord) ^ ((k + 2 : ℕ) : Ord)) := by
  rw [RnEncoderFamilies.encoder_extends_iff, familyValue_rooted, rank_rooted]
  exact valueIndex_W_iff hR (by omega) n _

/-! ### 4. A κ-index is at most the ordinal -/

/-- A strictly monotone map `Iio ξ → Iio ρ` forces `ξ ≤ ρ`. -/
theorem le_of_strictMono_Iio {ξ ρ : Ord} (f : Set.Iio ξ → Set.Iio ρ) (hf : StrictMono f) :
    ξ ≤ ρ := by
  have key : ∀ x (hx : x < ξ), x ≤ (f ⟨x, hx⟩).1 := by
    intro x
    induction x using WellFoundedLT.induction with
    | _ x ih =>
      intro hx
      apply le_of_forall_lt
      intro y hy
      exact (ih y hy (hy.trans hx)).trans_lt
        (show f ⟨y, hy.trans hx⟩ < f ⟨x, hx⟩ from hf (show y < x from hy))
  by_contra hlt
  rw [not_le] at hlt
  exact (not_le.2 (f ⟨ρ, hlt⟩).2) (key ρ hlt)

/-- **A κ-index is at most the ordinal it indexes.** -/
theorem kappaIndex_le {R : Ord → Ord → Prop} {ρ ξ : Ord} (h : IsKappaIndex R ρ ξ) : ξ ≤ ρ := by
  obtain ⟨e⟩ := h.2
  exact le_of_strictMono_Iio (fun x => ⟨(e.symm x).1, (e.symm x).2.2⟩)
    (fun a b hab => show (e.symm a).1 < (e.symm b).1 from e.symm.strictMono hab)

/-- `ι(W(k,0)) ≤ R_k`. -/
theorem valueIndex_W0_le_rootMin (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    valueIndex (RnIndexCalibration.Wv k 0) ≤ rootMin rows k :=
  kappaIndex_le (isKappaIndex_rootMin hR hk)

/-- If the encoder keeps the W family (`R_k` is the `ε₀^k`-th `≤₁`-minimal ordinal),
then `ε₀^k ≤ R_k`. -/
theorem rootMin_ge_of_kappaIndex {k : ℕ}
    (h : IsKappaIndex (rows 1) (rootMin rows k) ((ε₀ : Ord) ^ (k : Ord))) :
    (ε₀ : Ord) ^ (k : Ord) ≤ rootMin rows k :=
  kappaIndex_le h

/-! ### 5. Block law for the least root -/

/-- `(a + b) - K = (a - K) + b` for `K ≤ a`. -/
theorem add_sub_comm' {a b K : Ord} (hK : K ≤ a) : a + b - K = a - K + b := by
  have h : K + (a - K + b) = a + b := by rw [← add_assoc, Ordinal.add_sub_cancel_of_le hK]
  rw [← h, Ordinal.add_sub_cancel]

/-- **Block law.** Every hard wall `H` below `R_k + T_k = W(k,0)` has `H·ω ≤ R_k`. -/
theorem wall_mul_omega_le_rootMin (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k)
    {H : Ord} (hH : HardWall rows H) (hlt : H < rootMin rows k + Bw k) :
    H * ω ≤ rootMin rows k := by
  let Q : (ℕ → Ord) → Prop := fun g => g 1 = g 0 + Bw k ∧ rows 1 (g 0) (g 1)
  have hshift : ∀ K g, HardWall rows K → (∀ i ≤ 1, K ≤ g i) → Q g → Q (fun i => g i - K) := by
    rintro K g hK hKg ⟨h1, h2⟩
    have h0 := hKg 0 (by omega)
    refine ⟨by simp only; rw [h1, add_sub_comm' h0], ?_⟩
    exact (shift_down hR hK (Or.inl rfl) h0 (by rw [h1]; exact le_self_add)).2 h2
  have hfit : ∀ g, Q g → g 1 ≤ H → False := by
    rintro g ⟨h1, h2⟩ hle
    have hmin : rootMin rows k ≤ g 0 := (rootMin_isLeast hR hk).2 (by
      show rows 1 (g 0) (g 0 + Bw k); rw [← h1]; exact h2)
    have : rootMin rows k + Bw k ≤ g 1 := by rw [h1]; exact add_le_add hmin le_rfl
    exact absurd (this.trans hle) (not_le.2 hlt)
  let g : ℕ → Ord := fun i => if i = 0 then rootMin rows k else rootMin rows k + Bw k
  have hQ : Q g := by
    refine ⟨by simp [g], ?_⟩
    simp only [g, if_pos rfl, if_neg one_ne_zero]
    exact (rootMin_isLeast hR hk).1
  have hle : ∀ i ≤ 1, g 0 ≤ g i := by
    intro i _; by_cases hi : i = 0
    · simp [g, hi]
    · simp [g, hi]
  have := RnAnFamily.ge_mul_omega hR hH hshift hfit hQ hle hQ.2
  simpa [g] using this

/-- `R_k·ω ≤ R_(k+1)`. -/
theorem rootMin_succ_ge (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    rootMin rows k * ω ≤ rootMin rows (k + 1) := by
  have hW := value_hardWall hR k 0
  rw [value_zero hR hk] at hW
  have hlt : rootMin rows k + Bw k < rootMin rows (k + 1) + Bw (k + 1) :=
    lt_of_le_of_lt (add_le_add (rootMin_mono hR hk) le_rfl)
      ((add_lt_add_iff_left _).2 (RnSerialCalibration.Bw_strictMono (Nat.lt_succ_self k)))
  exact (mul_le_mul_left le_self_add ω).trans
    (wall_mul_omega_le_rootMin hR (Nat.succ_pos k) hW hlt)

/-! ### 6. Strict limits of walls are the positive limit `≤₁`-minimal ordinals -/

/-- **Converse of (c1).** A `≤₁`-minimal limit ordinal is a strict limit of walls: the
`lh` of the root of `α + 1` is a wall in `(α, κ)`. -/
theorem limitOfWalls_of_min1 {R : Ord → Ord → Prop} (L : Laws R) (hC : Closed R) {κ : Ord}
    (hκ : Min1 R κ) (hlim : Order.IsSuccLimit κ) : LimitOfWalls R κ := by
  refine ⟨hlim.bot_lt, fun α hα => ?_⟩
  have hα1 : α + 1 < κ := by rw [← Order.succ_eq_add_one]; exact hlim.succ_lt hα
  have hρ : root R (α + 1) < κ := (root_le L _).trans_lt hα1
  obtain ⟨H, hH⟩ := exists_isLh L hC ⟨κ, hρ, hκ _ hρ⟩
  refine ⟨H, (Order.lt_add_one_iff.2 le_rfl).trans_le (hH.2 (root_mem L _)), ?_,
    wall_of_isLh L (root_min L _) hH⟩
  exact not_le.1 fun hle => hκ _ hρ (L.between hH.1 hρ.le hle)

/-- A strict limit of walls is a limit ordinal. -/
theorem isSuccLimit_of_limitOfWalls {R : Ord → Ord → Prop} {σ : Ord} (h : LimitOfWalls R σ) :
    Order.IsSuccLimit σ := by
  refine Ordinal.isSuccLimit_iff.2 ⟨h.1.ne', Order.isSuccPrelimit_of_succ_lt fun a ha => ?_⟩
  · obtain ⟨H, haH, hHσ, -⟩ := h.2 a ha
    exact (Order.succ_le_of_lt haH).trans_lt hHσ

/-- **Strict limits of walls = positive limit `≤₁`-minimal ordinals.** -/
theorem limitOfWalls_iff {R : Ord → Ord → Prop} (L : Laws R) (hC : Closed R) {κ : Ord} :
    LimitOfWalls R κ ↔ Min1 R κ ∧ Order.IsSuccLimit κ :=
  ⟨fun h => ⟨h.min1, isSuccLimit_of_limitOfWalls h⟩,
    fun h => limitOfWalls_of_min1 L hC h.1 h.2⟩

theorem eps_le_rootMin (hR : presents (· ≤ 2) false rows) : ∀ {k : ℕ}, 0 < k →
    (ε₀ : Ord) ≤ rootMin rows k
  | 1, _ => (rootMin_one hR).ge
  | k + 2, _ => (eps_le_rootMin hR (Nat.succ_pos k)).trans (rootMin_mono hR (Nat.succ_pos k))

/-- **`R_k` is a strict limit of hard walls** (`k ≥ 1`). -/
theorem rootMin_isLimitOfHardWalls (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    RnHardWall.IsLimitOfHardWalls rows (rootMin rows k) := by
  apply limitOfWalls_of_min1 (laws hR) (closed hR) (rootMin_min1 hR hk)
  refine Ordinal.isSuccLimit_iff.2 ⟨(RnFirstPairWitness.eps_pos.trans_le (eps_le_rootMin hR hk)).ne',
    Order.isSuccPrelimit_of_succ_lt fun b hb => ?_⟩
  · rw [Order.succ_eq_add_one]
    refine lt_of_le_of_ne (Order.add_one_le_of_lt hb) (fun he => ?_)
    have hpos : (0 : Ord) < Bw k := by simpa [Bw] using RnSerialCalibration.Bw_strictMono hk
    have hreach := (rootMin_isLeast hR hk).1
    change rows 1 (rootMin rows k) (rootMin rows k + Bw k) at hreach
    rw [← he] at hreach
    exact RnSerialCalibration.not_rows1_succ hR (RnSerialCalibration.lt_add_pos _ hpos) hreach

/-- `R_k` is not a hard wall, and `W(k,0) = lh(R_k)` is the least canonical value above it. -/
theorem rootMin_next_value (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    ¬ HardWall rows (rootMin rows k) ∧
      IsLeast {w | w ∈ canonicalRange 2 ∧ rootMin rows k < w} (RnSharedRootCode.value k 0) := by
  have hlt : rootMin rows k < Alexander313.Carlson.coreBound :=
    lt_of_le_of_lt (show rootMin rows k ≤ RnSharedRootCode.value k 0 by
        rw [value_zero hR hk]; exact le_self_add)
      (canonical_lt_coreBound (RnIndexCalibration.Wv k 0))
  obtain ⟨-, hn, ν, hν, hleast⟩ := limit_next_value hR (rootMin_isLimitOfHardWalls hR hk) hlt
  refine ⟨hn, ?_⟩
  rw [value_zero hR hk, (isLh_rootMin hR hk).unique hν]
  exact hleast

end LogicUnity.CrossRepo.RnRootK

#print axioms LogicUnity.CrossRepo.RnRootK.rootMin_min1
#print axioms LogicUnity.CrossRepo.RnRootK.isLh_rootMin
#print axioms LogicUnity.CrossRepo.RnRootK.root_value
#print axioms LogicUnity.CrossRepo.RnRootK.valueIndex_W0_iff
#print axioms LogicUnity.CrossRepo.RnRootK.valueIndex_W
#print axioms LogicUnity.CrossRepo.RnRootK.valueIndex_W_iff
#print axioms LogicUnity.CrossRepo.RnRootK.encoder_extends_rooted_iff
#print axioms LogicUnity.CrossRepo.RnRootK.kappaIndex_le
#print axioms LogicUnity.CrossRepo.RnRootK.valueIndex_W0_le_rootMin
#print axioms LogicUnity.CrossRepo.RnRootK.wall_mul_omega_le_rootMin
#print axioms LogicUnity.CrossRepo.RnRootK.rootMin_succ_ge
#print axioms LogicUnity.CrossRepo.RnRootK.limitOfWalls_iff
#print axioms LogicUnity.CrossRepo.RnRootK.rootMin_isLimitOfHardWalls
#print axioms LogicUnity.CrossRepo.RnRootK.rootMin_next_value
