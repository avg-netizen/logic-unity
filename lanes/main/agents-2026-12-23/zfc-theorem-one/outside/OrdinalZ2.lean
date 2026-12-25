import OutsideBridge
import Fidelity
import Z2BM4.Equality
import LogicUnity.CrossRepo.RoadMatrixTapeTypes

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14 (see
`zfc-total-f/outside/OutsideBridge.lean`).

**`rankWitness_z2`**: the tapes `R_K` of our library have ranks, and the supremum of these ranks is the ordinal of Z₂ (`Z2BM4.z2Ordinal`,
as defined in z2_eq_bm4, commit fd800ecc: the supremum of the order types of the arithmetical, decidable linear orders on ℕ whose minimum
principle has a derivation from Z₂).

From the outside project: `Z2BM4.z2_eq_bm4`, that this ordinal is the order type of the matrices generated from the seeds (0^h)(1^h). Here:
these matrices, as lists of lists with their order, are Hunter's set of our library (`generated_iso`). In our library: that the supremum of the
ranks is the order type of that set (`RoadMatrixTapeTypes.rankWitness_type`). -/
namespace QiOutside

open LogicUnity LogicUnity.CrossRepo LogicUnity.CrossRepo.PatMat Relation Ordinal
open YesMetaZFC.BMS (ValidArray Generated validSeed)
open YesMetaZFC.BMS.StabilityFrame (GeneratedArray GeneratedStep GeneratedStrictDescent)

/-- The same matrix, without the rows of zeros at the bottom. -/
def SameArr (a : ValidArray) (X : Arr) : Prop := ∃ (N : ℕ) (A : Mx N) (h : ℕ), Same a.raw A h ∧ strip A = X

theorem SameArr.unique {a : ValidArray} {X Y : Arr} (h1 : SameArr a X) (h2 : SameArr a Y) : X = Y := by
  obtain ⟨N, A, h, S, rfl⟩ := h1
  obtain ⟨M, B, k, T, rfl⟩ := h2
  refine strip_eq.2 ⟨S.len.symm.trans T.len, fun p m => ?_⟩
  rcases Nat.lt_or_ge p a.raw.length with l | l
  · rw [← S.val p l, ← T.val p l]
  · rw [ent_far A (by rw [← S.len]; exact l), ent_far B (by rw [← T.len]; exact l)]

theorem SameArr.expand {a : ValidArray} {X : Arr} (h : SameArr a X) (ne : a.raw ≠ []) (n : ℕ) :
    X.2 ≠ [] ∧ SameArr (a.expand n) (strip (PatMat.expand X.2 n)) := by
  obtain ⟨N, A, k, S, rfl⟩ := h
  obtain ⟨k', T⟩ := S.expand ne n
  refine ⟨(strip_sm A).symm.ne (S.ne ne), N, _, k', ?_, (strip_eq.2 (expand_sm (strip_sm A) n)).symm⟩
  have e : (a.expand n).raw = LaverZ2Shared.BMS.expand a.raw n := LaverZ2.Fidelity.expand_eq a.raw n
  rw [e]; exact T

theorem expand_empty {a : ValidArray} (h : a.raw = []) (n : ℕ) : a.expand n = a := by
  apply ValidArray.ext
  show YesMetaZFC.BMS.expand a.raw n = a.raw
  rw [h]; rfl

theorem same_seed (H : ℕ) : SameArr (validSeed H) ⟨H, PatMat.seed H⟩ := ⟨H, _, H, seed_same H, strip_seed H⟩

theorem generated_same {a : ValidArray} (h : Generated a) : ∃ X, Hun X ∧ SameArr a X := by
  induction h with
  | seed H => exact ⟨_, .seed H, same_seed H⟩
  | @expand a _ n ih =>
    obtain ⟨X, h1, h2⟩ := ih
    by_cases e : a.raw = []
    · rw [expand_empty e]; exact ⟨X, h1, h2⟩
    · exact ⟨_, .expand n h1, (h2.expand e n).2⟩

theorem same_generated {X : Arr} (h : Hun X) : ∃ a, Generated a ∧ SameArr a X := by
  induction h with
  | seed H => exact ⟨_, .seed H, same_seed H⟩
  | @expand X n hX ih =>
    obtain ⟨a, h1, h2⟩ := ih
    by_cases e : a.raw = []
    · refine ⟨a, h1, ?_⟩
      have : PatMat.expand X.2 n = X.2 := by
        obtain ⟨N, A, k, S, rfl⟩ := h2
        have : (strip A).2 = [] := List.length_eq_zero_iff.1 ((strip_sm A).1.trans (S.len.symm.trans (by rw [e]; rfl)))
        rw [this, PatMat.expand_nil]
      rwa [this, hX.strip]
    · exact ⟨_, .expand h1 n, (h2.expand e n).2⟩

/-- The matrix of our library. -/
noncomputable def toHun (a : GeneratedArray) : {X : Arr // Hun X} := ⟨(generated_same a.2).choose, (generated_same a.2).choose_spec.1⟩
theorem toHun_same (a : GeneratedArray) : SameArr a.1 (toHun a).1 := (generated_same a.2).choose_spec.2

theorem step_mono {a b : GeneratedArray} (h : GeneratedStep a b) : HRed (toHun a).1 (toHun b).1 := by
  obtain ⟨⟨n, e⟩, no⟩ := h
  have ne : b.1.raw ≠ [] := fun z => no (e.trans (expand_empty z n))
  obtain ⟨h1, h2⟩ := (toHun_same b).expand ne n
  rw [← e] at h2
  exact ⟨h1, n, (toHun_same a).unique h2⟩

theorem descent_mono {a b : GeneratedArray} (h : GeneratedStrictDescent a b) : HunAll (toHun a) (toHun b) :=
  TransGen.lift (fun a => (toHun a).1) (fun _ _ => step_mono) h

theorem generated_total (a b : GeneratedArray) : a = b ∨ GeneratedStrictDescent a b ∨ GeneratedStrictDescent b a :=
  Z2BM4.bm4WellOrdered.trichotomy a b

theorem toHun_inj {a b : GeneratedArray} (h : toHun a = toHun b) : a = b := by
  rcases generated_total a b with c | c | c
  · exact c
  · exact absurd (h ▸ descent_mono c) (irrefl_of HunAll _)
  · exact absurd (h ▸ descent_mono c) (irrefl_of HunAll _)

/-- **The matrices generated in the outside project and Hunter's set in our library, with their orders.** -/
noncomputable def generated_iso : GeneratedStrictDescent ≃r HunAll where
  toEquiv := Equiv.ofBijective toHun ⟨fun _ _ => toHun_inj, fun X => by
    obtain ⟨a, h1, h2⟩ := same_generated X.2
    exact ⟨⟨a, h1⟩, Subtype.ext ((toHun_same ⟨a, h1⟩).unique h2)⟩⟩
  map_rel_iff' := by
    intro a b
    refine ⟨fun h => ?_, descent_mono⟩
    rcases generated_total a b with c | c | c
    · subst c; exact absurd h (irrefl_of HunAll _)
    · exact c
    · exact absurd (_root_.trans h (descent_mono c)) (irrefl_of HunAll _)

/-- **The ordinal of Z₂ is the order type of Hunter's set.** -/
theorem z2_hunter : Z2BM4.z2Ordinal = type HunAll := by
  rw [Z2BM4.z2_eq_bm4]
  letI : IsWellOrder GeneratedArray GeneratedStrictDescent := generated_iso.toRelEmbedding.isWellOrder
  exact RelIso.ordinalType_congr generated_iso

/-- **The ranks of the tapes `R_K` have the ordinal of Z₂ as supremum.** -/
theorem rankWitness_z2 : ∃ r : ℕ → Ordinal.{0},
    (∀ N, TrackA.Raw.HasRankRaw (MatrixTape.rankWitness (N + 2)) (r N)) ∧ ⨆ N, r N = Z2BM4.z2Ordinal := by
  obtain ⟨r, h1, _, h2⟩ := RoadMatrixTapeTypes.rankWitness_type
  exact ⟨r, h1, h2.trans z2_hunter.symm⟩

/-- Each ordinal below that of Z₂ is below the rank of a tape `R_K`; each of these ranks is below the ordinal of Z₂. -/
theorem rankWitness_cofinal : ∃ r : ℕ → Ordinal.{0}, (∀ N, TrackA.Raw.HasRankRaw (MatrixTape.rankWitness (N + 2)) (r N)) ∧
    (∀ N, r N < Z2BM4.z2Ordinal) ∧ ∀ o < Z2BM4.z2Ordinal, ∃ N, o < r N := by
  obtain ⟨r, h1, h2, h3⟩ := RoadMatrixTapeTypes.rankWitness_type
  refine ⟨r, h1, fun N => ?_, fun o ho => ?_⟩
  · rw [z2_hunter, type_all]; exact (h2 N).2.trans_le (Ordinal.le_iSup (fun N => type (StdLt N)) _)
  · rw [z2_hunter, ← h3] at ho; exact (Ordinal.lt_iSup_iff).1 ho

end QiOutside

#print axioms QiOutside.rankWitness_z2
#print axioms QiOutside.rankWitness_cofinal
