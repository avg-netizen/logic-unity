import LogicUnity.CrossRepo.RnEncoderUnitForest
import LogicUnity.CrossRepo.RnSharedRootBoundary

/-!
# The encoder against the existing V/W/B assignment and the next limit source

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-ENCODER-draft.md`.

* `encoder_extends_iff`: the order-type continuous encoder agrees with the compatible
  V/W/B assignment (`RnSharedRootBoundary.Key`) at `p` iff the assigned original value
  sits at position `rank p` of the complete canonical image.
* `family_index_ge_rank` / `family_extension_requires` (**obstruction**): any
  rank-strictly-monotone encoder on a step-closed class containing the family sources
  that retains the V/W/B values forces `rank p ≤ ι (value p)` for every key.
* `otc_source_one` (**the next limit is forced to ν**): any encoder retaining
  `H(repeated 0 k) = B(k)` that is order-type continuous at `source 1` sends
  `source 1` to the least canonical value above `σ`, with index `sup_k ι(B k)`.
  This is the positive counterpart of A-R1043's raw-continuity obstruction.
* `epsilon_omega_le_of_extension`: if moreover the encoder is strictly monotone on a
  step-closed class containing `source 1`, then `ε_ω ≤ sup_k ι(B k)`.
* `encoder_source_one_eq_nu`: if the B values sit at their rank positions along the E
  approximants, the encoder is defined at `source 1` and equals that least value ν.
-/

namespace LogicUnity.CrossRepo.RnEncoderFamilies

open OriginalProblems.Patterns Ordinal Proofs.N61
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnEncoderUnitForest

/-! ### 1. The compatible finite assignment -/

open LogicUnity.CrossRepo.RnSharedRootBoundary in
/-- The V/W/B original value of a key, as a member of the complete image. -/
noncomputable def familyValue (p : Key) : canonicalRange 2 :=
  ⟨value p, code p, code_pattern p, rfl⟩

open LogicUnity.CrossRepo.RnSharedRootBoundary in
/-- **Compatibility criterion.** The encoder retains the V/W/B value of `p` iff that
value sits at position `rank p`. -/
theorem encoder_extends_iff (p : Key) (h : U.t (RnSharedRootBoundary.source p) < canonicalAnswer 2) :
    encoder 2 (RnSharedRootBoundary.source p) h = familyValue p ↔ valueIndex (familyValue p) = rank p := by
  rw [eq_iff_valueIndex_eq, valueIndex_encoder, source_value]
  exact eq_comm

open LogicUnity.CrossRepo.RnSharedRootBoundary in
theorem encoder_extends_all_iff :
    (∀ p : Key, ∃ h : U.t (RnSharedRootBoundary.source p) < canonicalAnswer 2,
        encoder 2 (RnSharedRootBoundary.source p) h = familyValue p) ↔
      ∀ p : Key, valueIndex (familyValue p) = rank p := by
  constructor
  · rintro hall p
    obtain ⟨h, hp⟩ := hall p
    exact (encoder_extends_iff p h).1 hp
  · intro hall p
    have h : U.t (RnSharedRootBoundary.source p) < canonicalAnswer 2 := by
      rw [source_value, ← hall p]; exact valueIndex_lt_answer _
    exact ⟨h, (encoder_extends_iff p h).2 (hall p)⟩

open LogicUnity.CrossRepo.RnSharedRootBoundary in
/-- **Obstruction.** A strictly monotone encoder on a step-closed class that retains
the V/W/B value at `p` forces that value at or above position `rank p`. -/
theorem family_index_ge_rank (D : Set U) (hD : StepClosed D) (H : U → canonicalRange 2)
    (hH : ∀ x ∈ D, ∀ y ∈ D, U.t x < U.t y → H x < H y)
    {p : Key} (hp : RnSharedRootBoundary.source p ∈ D) (hHp : H (RnSharedRootBoundary.source p) = familyValue p) :
    rank p ≤ valueIndex (familyValue p) := by
  have := index_ge_rank_of_stepClosed D hD H hH _ hp
  rwa [hHp, source_value] at this

/-- The step closure of all V/W/B sources. -/
def familyClosure : Set U := {y | ∃ p : RnSharedRootBoundary.Key, Reach (RnSharedRootBoundary.source p) y}

theorem familyClosure_stepClosed : StepClosed familyClosure := by
  rintro x ⟨p, hp⟩ y hst
  exact ⟨p, Relation.ReflTransGen.tail hp hst⟩

open LogicUnity.CrossRepo.RnSharedRootBoundary in
/-- **Necessary condition for any extension.** If some strictly monotone encoder of the
step closure of the family sources retains every V/W/B value, then every family value
sits at or above its rank position. -/
theorem family_extension_requires
    (hext : ∃ H : U → canonicalRange 2,
      (∀ x ∈ familyClosure, ∀ y ∈ familyClosure, U.t x < U.t y → H x < H y) ∧
      ∀ p, H (RnSharedRootBoundary.source p) = familyValue p) :
    ∀ p : Key, rank p ≤ valueIndex (familyValue p) := by
  obtain ⟨H, hH, hfix⟩ := hext
  intro p
  exact family_index_ge_rank familyClosure familyClosure_stepClosed H hH
    ⟨p, Relation.ReflTransGen.refl⟩ (hfix p)

/-! ### 2. The next limit source -/

/-- The next limit source `source 1` (rank `ε_ω`). -/
abbrev src1 : U := RnLimitRowCode.source 1

theorem E_src1 (m : ℕ) : U.E m src1 = RnLimitIterationSource.repeated 0 (2^m-1) :=
  RnLimitIterationSource.limitRow_E 0 m

theorem B_strictMono : StrictMono B := fun _ _ hkl =>
  RnLimitRowCode.value_strictMono RnWilken313.presents_rows hkl

theorem pow_index_strictMono : StrictMono (fun m : ℕ => 2^(m+1)-1) := by
  intro a b hab
  have : 2^(a+1) < 2^(b+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h1 : 0 < 2^(a+1) := Nat.two_pow_pos _
  show 2^(a+1)-1 < 2^(b+1)-1
  omega

theorem B_pow_noMax : NoMax (fun m : ℕ => B (2^(m+1)-1)) := fun m =>
  ⟨m+1, B_strictMono (pow_index_strictMono (Nat.lt_succ_self m))⟩

theorem B_pow_iSup : (⨆ m : ℕ, (B (2^(m+1)-1)).val) = RnLimitIterationCode.iterationSup :=
  RnLimitIterationCode.E_value_iSup RnWilken313.presents_rows

/-- **The next limit is forced to ν.** Any encoder that retains the finite iterations
`H(repeated 0 k) = B(k)` along the literal E approximants and is order-type continuous
at `source 1` sends `source 1` to the least complete-image value above `σ`; its
position is `sup_k ι(B k)`. -/
theorem otc_source_one (H : U → canonicalRange 2)
    (hB : ∀ m : ℕ, H (RnLimitIterationSource.repeated 0 (2^(m+1)-1)) = B (2^(m+1)-1))
    (hotc : IsLeastAbove (fun m => H (U.E (m+1) src1)) (H src1)) :
    IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val} (H src1) ∧
      valueIndex (H src1) = ⨆ k, valueIndex (B k) := by
  have hg : (fun m => H (U.E (m+1) src1)) = fun m => B (2^(m+1)-1) := by
    funext m; rw [E_src1, hB]
  rw [hg] at hotc
  refine ⟨?_, ?_⟩
  · have := (isLeastAbove_iff_iSup B_pow_noMax _).1 hotc
    rwa [B_pow_iSup] at this
  · rw [(isLeastAbove_iff_valueIndex B_pow_noMax _).1 hotc]
    exact E_index_iSup RnWilken313.presents_rows

/-- **Necessary condition at the next limit.** If, in addition, the encoder is strictly
monotone in rank on a step-closed class containing `source 1`, then the B positions
reach `ε_ω`. -/
theorem epsilon_omega_le_of_extension (D : Set U) (hD : StepClosed D) (h1 : src1 ∈ D)
    (H : U → canonicalRange 2) (hH : ∀ x ∈ D, ∀ y ∈ D, U.t x < U.t y → H x < H y)
    (hB : ∀ m : ℕ, H (RnLimitIterationSource.repeated 0 (2^(m+1)-1)) = B (2^(m+1)-1))
    (hotc : IsLeastAbove (fun m => H (U.E (m+1) src1)) (H src1)) :
    ε_ (ω : Ordinal) ≤ ⨆ k, valueIndex (B k) := by
  have hge := index_ge_rank_of_stepClosed D hD H hH src1 h1
  rw [RnLimitIterationSource.first_limitRow_value, (otc_source_one H hB hotc).2] at hge
  exact hge

/-- If the B values on the E approximants sit at their rank positions, the encoder is
defined at `source 1` and equals the least complete-image value above `σ`. -/
theorem encoder_source_one_eq_nu
    (hB : ∀ m : ℕ, valueIndex (B (2^(m+1)-1)) = ε_ (((2^(m+1)-1 : ℕ) : Ord))) :
    ∃ h : U.t src1 < canonicalAnswer 2,
      IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val}
        (encoder 2 src1 h) := by
  obtain ⟨ν, hν, -, -, hidx⟩ := exists_least_above_iterationSup RnWilken313.presents_rows
  have hsup : (⨆ m : ℕ, valueIndex (B (2^(m+1)-1))) = U.t src1 := by
    rw [RnLimitIterationSource.first_limitRow_value, ← RnLimitIterationSource.first_repeated_cofinal]
    exact congrArg _ (funext fun m => by rw [hB, RnLimitIterationSource.first_repeated_value])
  have hν' : valueIndex ν = U.t src1 := hidx.trans hsup
  have h : U.t src1 < canonicalAnswer 2 := hν' ▸ valueIndex_lt_answer ν
  refine ⟨h, ?_⟩
  have heq : encoder 2 src1 h = ν := by
    rw [eq_iff_valueIndex_eq, valueIndex_encoder, hν']
  rw [heq]; exact hν

end LogicUnity.CrossRepo.RnEncoderFamilies

#print axioms LogicUnity.CrossRepo.RnEncoderFamilies.encoder_extends_all_iff
#print axioms LogicUnity.CrossRepo.RnEncoderFamilies.family_extension_requires
#print axioms LogicUnity.CrossRepo.RnEncoderFamilies.otc_source_one
#print axioms LogicUnity.CrossRepo.RnEncoderFamilies.epsilon_omega_le_of_extension
#print axioms LogicUnity.CrossRepo.RnEncoderFamilies.encoder_source_one_eq_nu
