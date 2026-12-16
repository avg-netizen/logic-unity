import LogicUnity.CrossRepo.RnVeblenOmega

/-! The two-target case of the finite fork theorem and the total UnitForest encoder. -/
namespace LogicUnity.CrossRepo.RnPhiTwoZero

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnEncoderUnitForest
open LogicUnity.CrossRepo.RnSigmaRefutation

variable {rows : Rows}
open LogicUnity.CrossRepo.RnVeblenOmega

theorem veblen_two_zero_dvd_fork_source (hR : presents (· ≤ 2) false rows) {c b₁ b₂ : Ord}
    (hcb₁ : c < b₁) (hb₁b₂ : b₁ < b₂) (h2₁ : rows 2 c b₁) (h2₂ : rows 2 c b₂) :
    veblen 2 0 ∣ c := by
  have fork : ForkPos rows 1 c b₂ := ⟨⟨b₁, ⟨hcb₁, h2₁⟩, hb₁b₂⟩, h2₂⟩
  simpa only [Nat.cast_one, show (1 : Ord) + 1 = 2 by norm_num] using fork_dvd_source hR fork

theorem veblen_two_zero_le_fork_source (hR : presents (· ≤ 2) false rows) {c b₁ b₂ : Ord}
    (hcb₁ : c < b₁) (hb₁b₂ : b₁ < b₂) (h2₁ : rows 2 c b₁) (h2₂ : rows 2 c b₂) :
    veblen 2 0 ≤ c := by
  have fork : ForkPos rows 1 c b₂ := ⟨⟨b₁, ⟨hcb₁, h2₁⟩, hb₁b₂⟩, h2₂⟩
  simpa only [Nat.cast_one, show (1 : Ord) + 1 = 2 by norm_num] using fork_le_source hR fork

theorem veblen_two_zero_dvd_idxBelow_fork_source (hR : presents (· ≤ 2) false rows)
    {c b₁ b₂ : Ord} (hc : c < coreBound)
    (hcb₁ : c < b₁) (hb₁b₂ : b₁ < b₂) (h2₁ : rows 2 c b₁) (h2₂ : rows 2 c b₂) :
    veblen 2 0 ∣ idxBelow c := by
  have fork : ForkPos rows 1 c b₂ := ⟨⟨b₁, ⟨hcb₁, h2₁⟩, hb₁b₂⟩, h2₂⟩
  simpa only [Nat.cast_one, show (1 : Ord) + 1 = 2 by norm_num] using fork_dvd_idxBelow hR hc fork

theorem veblen_two_zero_le_idxBelow_fork_source (hR : presents (· ≤ 2) false rows)
    {c b₁ b₂ : Ord} (hc : c < coreBound)
    (hcb₁ : c < b₁) (hb₁b₂ : b₁ < b₂) (h2₁ : rows 2 c b₁) (h2₂ : rows 2 c b₂) :
    veblen 2 0 ≤ idxBelow c := by
  have fork : ForkPos rows 1 c b₂ := ⟨⟨b₁, ⟨hcb₁, h2₁⟩, hb₁b₂⟩, h2₂⟩
  simpa only [Nat.cast_one, show (1 : Ord) + 1 = 2 by norm_num] using fork_le_idxBelow hR hc fork

/-- `V(Q₂)` as a canonical value in `canonicalRange 2`. -/
noncomputable def q2Canon : canonicalRange 2 :=
  ⟨q2Value, q2Code, q2Code_pattern, rfl⟩

theorem veblen_two_zero_le_q2Source {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 3 → Ord} (hf : RealizesQ2 rows f) : veblen 2 0 ≤ f 0 :=
  veblen_two_zero_le_fork_source hR
    (hf.1 (by decide : (0 : Fin 3) < 1))
    (hf.1 (by decide : (1 : Fin 3) < 2))
    hf.2.1 hf.2.2

/-- **`φ(2,0) < V(Q₂)` unconditionally.** -/
theorem veblen_two_zero_lt_q2Value : veblen 2 0 < q2Value := by
  have hR := RnWilken313.presents_rows
  obtain ⟨f, hf, htop⟩ := q2Value_attained hR
  exact ((veblen_two_zero_le_q2Source hR hf).trans_lt
    (hf.1 (by decide : (0 : Fin 3) < 2))).trans_eq htop

/-- **`φ(2,0) ≤ ι(V(Q₂))` unconditionally.** -/
theorem veblen_two_zero_le_valueIndex_q2 : veblen 2 0 ≤ valueIndex q2Canon := by
  have hR := RnWilken313.presents_rows
  obtain ⟨f, hf, htop⟩ := q2Value_attained hR
  have hq2_lt : q2Value < coreBound := canonical_lt_coreBound q2Canon
  have hf0_lt_q2 : f 0 < q2Value := (hf.1 (by decide : (0 : Fin 3) < 2)).trans_eq htop
  have hf0_lt : f 0 < coreBound := hf0_lt_q2.trans hq2_lt
  calc veblen 2 0 ≤ idxBelow (f 0) :=
        veblen_two_zero_le_idxBelow_fork_source hR hf0_lt
          (hf.1 (by decide : (0 : Fin 3) < 1))
          (hf.1 (by decide : (1 : Fin 3) < 2))
          hf.2.1 hf.2.2
    _ ≤ idxBelow q2Canon.1 := idxBelow_mono hf0_lt_q2.le
    _ = valueIndex q2Canon := idxBelow_canonical q2Canon

/-- **`φ(2,0) < canonicalAnswer 2` unconditionally.** -/
theorem veblen_two_zero_lt_canonicalAnswer : veblen 2 0 < canonicalAnswer 2 :=
  veblen_two_zero_le_valueIndex_q2.trans_lt (valueIndex_lt_answer q2Canon)

/-- **`φ(2,0) < unmarkedOrderType` unconditionally.** -/
theorem veblen_two_zero_lt_unmarkedOrderType : veblen 2 0 < RnUnmarkedCore313.unmarkedOrderType := by
  rw [← RnCanonicalOrderTypeLaws.canonicalAnswer_two_eq_unmarkedOrderType]
  exact veblen_two_zero_lt_canonicalAnswer

/-- Every `UnitForest.U` term has rank strictly below `canonicalAnswer 2`. -/
theorem unitForest_rank_lt_canonicalAnswer (x : U) : U.t x < canonicalAnswer 2 :=
  (t_lt_phi20 x).trans veblen_two_zero_lt_canonicalAnswer

/-- **Unconditional existence of a rank-strictly-monotone encoder on all of `UnitForest.U`**
(discharging A-R1053's `RnEncoderUnitForest.exists_strictMono_iff 2`). -/
theorem exists_strictMono_unitForest :
    ∃ H : U → canonicalRange 2, ∀ x y : U, U.t x < U.t y → H x < H y :=
  (exists_strictMono_iff 2).2 veblen_two_zero_lt_canonicalAnswer.le

/-- **Unconditional total, unique, order-type-continuous Candidate A → `R₂` encoder on all of
`UnitForest.U`** (discharging A-R1053's `RnEncoderUnitForest.total_encoder`). -/
theorem exists_total_unitForest_encoder :
    ∃ H : U → canonicalRange 2,
      (∀ x, valueIndex (H x) = U.t x) ∧
      (∀ x, HasValueU 2 x (H x)) ∧
      (∀ x y, H x < H y ↔ U.t x < U.t y) ∧
      (∀ x, U.Lim x → IsLeastAbove (fun m => H (U.E (m + 1) x)) (H x)) :=
  total_encoder veblen_two_zero_lt_canonicalAnswer.le

end LogicUnity.CrossRepo.RnPhiTwoZero

#print axioms LogicUnity.CrossRepo.RnPhiTwoZero.veblen_two_zero_dvd_fork_source
#print axioms LogicUnity.CrossRepo.RnPhiTwoZero.veblen_two_zero_le_fork_source
#print axioms LogicUnity.CrossRepo.RnPhiTwoZero.veblen_two_zero_le_idxBelow_fork_source
#print axioms LogicUnity.CrossRepo.RnPhiTwoZero.veblen_two_zero_lt_q2Value
#print axioms LogicUnity.CrossRepo.RnPhiTwoZero.veblen_two_zero_le_valueIndex_q2
#print axioms LogicUnity.CrossRepo.RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer
#print axioms LogicUnity.CrossRepo.RnPhiTwoZero.veblen_two_zero_lt_unmarkedOrderType
#print axioms LogicUnity.CrossRepo.RnPhiTwoZero.exists_strictMono_unitForest
#print axioms LogicUnity.CrossRepo.RnPhiTwoZero.exists_total_unitForest_encoder
