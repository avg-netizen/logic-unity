import LogicUnity.CrossRepo.RoadWeakBaseLadUseTape
import LogicUnity.CrossRepo.RoadWeakBaseOrdACov

/-!
# WEAK BASE, use of the maximal order types, part 3: where the bounds end

H is the height, the supremum of the ranks of the chain cones; each ordinal below H is the rank of a tape of a chain cone.
* `kt_low`: φ(4,0,0,3) < H. So all maximal order types of the ladder are smaller than H.
* **`class_large`**: let each tape of a class have a rank, let each ordinal below θ be the rank of a tape of the class, and let r be a relation on the class that is monotone for the rank. Then r has names below μ only for μ ≥ θ. `class_max`: a maximal order type of r is at least θ.
* **`reading_bound`**: a map from such a class to the trees over Σ, such that an embedding of the images excludes that the rank of the first tape is larger, needs θ ≤ φ(4,0,0,3). **`no_reading`**: so there is none on the chain cones, nor on any class with them, nor one to the recognized tapes with their covering.
* `covA_max`: a maximal order type of `covA` on `OrdA` is at least H.
-/

namespace LogicUnity.CrossRepo.RoadWeakBaseLadUse
open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
open GeminiCrossRootRowOrderMonotone
open LogicUnity.CrossRepo.PointerCover.Stack (Four)
open LogicUnity.CrossRepo.RoadFiniteProof.Reduce (Covers Recognized)
open LogicUnity.CrossRepo.WeakBase.MaxTy
open LogicUnity.CrossRepo.WeakBase.Std.Lad (phi nat_lt step_eps)
open LogicUnity.CrossRepo.WeakBase.Std.Mt (A_pos)
open Alexander313.Carlson (coreBound)
open scoped Ordinal

set_option autoImplicit false
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => Ordinal.epsilon a)

/-- **The largest maximal order type of the ladder is smaller than the height.** -/
theorem kt_low : phi 4 0 0 3 < PointerCover.Stack.height εF := by
  have n (k : ℕ) : (k : O) < FiniteArityVeblen.svoStep 3 := nat_lt step_eps k
  have a : phi 4 0 0 3 < FiniteArityVeblen.svoStep 3 := FiniteArityVeblen.V_lt_svoStep [4, 0, 0] 3 3 le_rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by simpa using n 4, by simpa using n 0, by simpa using n 0⟩) (by simpa using n 3)
  have b := RnSmallVeblenOrdinal.svoStep_lt_canonicalAnswer 3
  rw [RnCanonicalOrderTypeLaws.canonicalAnswer_two_eq_unmarkedOrderType] at b
  exact ((a.trans b).trans_le RnUnmarkedCore313.unmarkedOrderType_le_coreBound).trans CtoA.core_low

section
variable {C : Pat → Prop} (rk : ∀ P, C P → ∃ x : O, HasRankRaw P x) {θ : O} (all : ∀ x < θ, ∃ P, C P ∧ HasRankRaw P x)
include rk all

/-- **A relation that is monotone for the rank needs names up to the supremum of the ranks.** -/
theorem class_large {r : {P // C P} → {P // C P} → Prop} (m : ∀ P Q x y, r P Q → HasRankRaw P.1 x → HasRankRaw Q.1 y → x ≤ y) {μ : O} (p : 0 < μ) (S : Names r μ) : θ ≤ μ := by
  choose f hf using fun P : {P // C P} => rk P.1 P.2
  refine S.all_le p f (fun P Q h => m P Q _ _ h (hf P) (hf Q)) fun x l => ?_
  obtain ⟨P, c, h⟩ := all x l
  exact ⟨⟨P, c⟩, hasRankRaw_unique (hf _) h⟩
/-- The same for the maximal order type. -/
theorem class_max {r : {P // C P} → {P // C P} → Prop} [IsPreorder _ r] (m : ∀ P Q x y, r P Q → HasRankRaw P.1 x → HasRankRaw Q.1 y → x ≤ y)
    (w : ∀ f : ℕ → {P // C P}, ∃ i j, i < j ∧ r (f i) (f j)) {μ : O} (h : MaxType r μ) : θ ≤ μ := by
  choose f hf using fun P : {P // C P} => rk P.1 P.2
  refine h.all_le w f (fun P Q h => m P Q _ _ h (hf P) (hf Q)) fun x l => ?_
  obtain ⟨P, c, h⟩ := all x l
  exact ⟨⟨P, c⟩, hasRankRaw_unique (hf _) h⟩
/-- **What a reading of tapes as trees over Σ can reach.** -/
theorem reading_bound (f : {P // C P} → Four) (m : ∀ P Q x y, Four.Emb (f P) (f Q) → HasRankRaw P.1 x → HasRankRaw Q.1 y → x ≤ y) : θ ≤ phi 4 0 0 3 :=
  kt_names.elim fun S => class_large rk all (r := fun P Q => Four.Emb (f P) (f Q)) m (A_pos _ _ _ _) (S.pull f fun _ _ h => h)
end

/-- Each ordinal below the height is the rank of a tape of a chain cone. -/
theorem cone_all (x : O) (l : x < PointerCover.Stack.height εF) : ∃ P, InCh P ∧ HasRankRaw P x := by
  obtain ⟨T, _, h, _⟩ := RoadWeakBaseOrdACov.long_chain
  exact ⟨T ⟨x, l⟩, h ⟨x, l⟩⟩
theorem cone_rank (P : Pat) (c : InCh P) : ∃ x : O, HasRankRaw P x := by
  obtain ⟨n, r⟩ := c
  obtain ⟨y, s, -⟩ := (show OrdK P from .path r).low
  exact ⟨y, s⟩

/-- **No such reading on a class that contains the chain cones.** -/
theorem no_reading {C : Pat → Prop} (c : ∀ P, InCh P → C P) : ¬ ∃ f : {P // C P} → Four, ∀ P Q x y, Four.Emb (f P) (f Q) → HasRankRaw P.1 x → HasRankRaw Q.1 y → x ≤ y := by
  rintro ⟨f, m⟩
  exact kt_low.not_ge (reading_bound cone_rank cone_all (fun P => f ⟨P.1, c _ P.2⟩) fun P Q x y h => m ⟨P.1, c _ P.2⟩ ⟨Q.1, c _ Q.2⟩ x y h)
/-- **Nor one to the recognized tapes with their covering.** -/
theorem no_reading_rec {C : Pat → Prop} (c : ∀ P, InCh P → C P) : ¬ ∃ f : {P // C P} → {U : Pat // Recognized U}, ∀ P Q x y, Covers (f P).1 (f Q).1 → HasRankRaw P.1 x → HasRankRaw Q.1 y → x ≤ y := by
  rintro ⟨f, m⟩
  exact no_reading c ⟨fun P => RoadFiniteProof.Up.tree (f P).1, fun P Q x y h => m P Q x y ((RoadFiniteProof.Up.covers_iff_emb _ _).mpr ⟨(f P).2, (f Q).2, h⟩)⟩

/-- `covA` as a relation on `OrdA`. -/
def cvA (P Q : {P : Pat // OrdA P}) : Prop := covA P.1 Q.1 P.2 Q.2 = true
instance : IsPreorder {P : Pat // OrdA P} cvA where
  refl P := covA_refl P.2
  trans _ _ _ h k := covA_trans h k
/-- **A maximal order type of `covA` is at least the height.** -/
theorem covA_max {μ : O} (h : MaxType cvA μ) : PointerCover.Stack.height εF ≤ μ :=
  class_max (r := cvA) (fun P a => by obtain ⟨y, s, -⟩ := OrdA.low a; exact ⟨y, s⟩)
    (fun x l => by obtain ⟨P, ⟨n, r⟩, k⟩ := cone_all x l; exact ⟨P, .path r, k⟩) (fun P Q x y h => covA_rank h)
    (fun f => covA_wqo (fun n => (f n).1) fun n => (f n).2) h

end LogicUnity.CrossRepo.RoadWeakBaseLadUse
#print axioms LogicUnity.CrossRepo.RoadWeakBaseLadUse.kt_low
#print axioms LogicUnity.CrossRepo.RoadWeakBaseLadUse.class_max
#print axioms LogicUnity.CrossRepo.RoadWeakBaseLadUse.no_reading
#print axioms LogicUnity.CrossRepo.RoadWeakBaseLadUse.no_reading_rec
#print axioms LogicUnity.CrossRepo.RoadWeakBaseLadUse.covA_max
