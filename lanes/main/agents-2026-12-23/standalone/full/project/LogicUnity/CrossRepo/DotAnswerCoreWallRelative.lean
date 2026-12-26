-- Origin: logic-unity, module LogicUnity.CrossRepo.DotAnswerCoreWallRelative; 154 of 193 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import LogicUnity.CrossRepo.RnCarlson2016Part1Sec2

/-! # DotAnswerCoreWallRelative

27 of the 27 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotAnswerCoreWall:
`O`, `BinaryRow`, `Cover`, `Pull`, `Cof`, `Up`, `rel1`, `rel2`, `pull_congr`, `pull_side_congr`, `up_congr`,
`rel1_spec`, `rel2_spec`, `rel2_le_rel1`.
-/

namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal

open scoped Ordinal

open RnCarlson2016Part1Sec2 (IsRhoClosed IsRhoEmb IsRhoCovering)

abbrev O := Ordinal.{0}

abbrev BinaryRow := O → O → Prop

abbrev Column := (O → Prop) × (O → Prop)

def Cover (ρ : O) (R₁ R₂ : BinaryRow) (X Y : Finset O) (h : O → O) : Prop :=
  IsRhoCovering ρ R₁ R₂ (↑(X ∪ Y) : Set O) h ∧ ∀ x ∈ X, h x = x

def Pull (ρ : O) (R₁ R₂ : BinaryRow) (a b : O) (side : O → O → Prop) : Prop :=
  ∀ X Y : Finset O,
    (∀ x ∈ X, x < a) → (∀ y ∈ Y, a ≤ y ∧ y < b) →
    IsRhoClosed ρ (↑(X ∪ Y) : Set O) →
    ∃ h : O → O, Cover ρ R₁ R₂ X Y h ∧
      (∀ x ∈ X, ∀ y ∈ Y, x < h y) ∧ (∀ y ∈ Y, h y < a) ∧
      (∀ y ∈ Y, side y (h y))

def Cof (ρ : O) (R₁ R₂ : BinaryRow) (X Y : Finset O) (b : O) : Prop :=
  ∀ u < b, ∃ h : O → O, Cover ρ R₁ R₂ X Y h ∧ ∀ y ∈ Y, u < h y ∧ h y < b

def Up (ρ : O) (R₁ R₂ : BinaryRow) (a b : O) : Prop :=
  ∀ X Y : Finset O, (∀ x ∈ X, x < a) → (∀ y ∈ Y, y < a) →
    IsRhoClosed ρ (↑X : Set O) → IsRhoClosed ρ (↑Y : Set O) →
    (∀ x ∈ X, ∀ y ∈ Y, x < y) →
    Cof ρ R₁ R₂ X Y a → Cof ρ R₁ R₂ X Y b

noncomputable def prior (b : O) (prev : ∀ y < b, Column) (k : Bool) : BinaryRow :=
  fun x y => if hy : y < b then (if k then (prev y hy).2 else (prev y hy).1) x else False

noncomputable def firstColumn (ρ b : O) (prev : ∀ y < b, Column) (a : O) : Prop :=
  a ≤ b ∧ Pull ρ (prior b prev false) (prior b prev true) a b (fun _ _ => True)

noncomputable def extendFirst (ρ b : O) (prev : ∀ y < b, Column) : BinaryRow :=
  fun x y => if y=b then firstColumn ρ b prev x else prior b prev false x y

noncomputable def makeColumn (ρ b : O) (prev : ∀ y < b, Column) : Column :=
  ⟨firstColumn ρ b prev, fun a => a ≤ b ∧
    Up ρ (prior b prev false) (prior b prev true) a b ∧
    Pull ρ (prior b prev false) (prior b prev true) a b
      (fun y z => firstColumn ρ b prev y → extendFirst ρ b prev z a)⟩

noncomputable def columns (ρ : O) (b : O) : Column :=
  WellFounded.fix (wellFounded_lt (α := O)) (makeColumn ρ) b

theorem column_eq (ρ b : O) : columns ρ b = makeColumn ρ b (fun y _ => columns ρ y) := by
  unfold columns
  rw [WellFounded.fix_eq]

def rel1 (ρ : O) : BinaryRow := fun a b => (columns ρ b).1 a

def rel2 (ρ : O) : BinaryRow := fun a b => (columns ρ b).2 a

theorem cover_congr {ρ c : O} {R₁ R₂ S₁ S₂ : BinaryRow} {X Y : Finset O}
    {h : O → O} (e₁ : ∀ x y, x < c → y < c → (R₁ x y ↔ S₁ x y))
    (e₂ : ∀ x y, x < c → y < c → (R₂ x y ↔ S₂ x y))
    (hs : ∀ t ∈ X ∪ Y, t < c) (ht : ∀ t ∈ X ∪ Y, h t < c) :
    Cover ρ R₁ R₂ X Y h ↔ Cover ρ S₁ S₂ X Y h := by
  constructor <;> rintro ⟨⟨cl,em,pr⟩,fx⟩ <;> refine ⟨⟨cl,em,?_⟩,fx⟩
  · intro x hx y hy
    exact ⟨fun e => (e₁ _ _ (ht x hx) (ht y hy)).mp ((pr x hx y hy).1
      ((e₁ _ _ (hs x hx) (hs y hy)).mpr e)),
      fun e => (e₂ _ _ (ht x hx) (ht y hy)).mp ((pr x hx y hy).2
      ((e₂ _ _ (hs x hx) (hs y hy)).mpr e))⟩
  · intro x hx y hy
    exact ⟨fun e => (e₁ _ _ (ht x hx) (ht y hy)).mpr ((pr x hx y hy).1
      ((e₁ _ _ (hs x hx) (hs y hy)).mp e)),
      fun e => (e₂ _ _ (ht x hx) (ht y hy)).mpr ((pr x hx y hy).2
      ((e₂ _ _ (hs x hx) (hs y hy)).mp e))⟩

theorem pull_congr {ρ a b : O} {R₁ R₂ S₁ S₂ : BinaryRow} {q : O → O → Prop}
    (ab : a ≤ b)
    (e₁ : ∀ x y, x < b → y < b → (R₁ x y ↔ S₁ x y))
    (e₂ : ∀ x y, x < b → y < b → (R₂ x y ↔ S₂ x y)) :
    Pull ρ R₁ R₂ a b q ↔ Pull ρ S₁ S₂ a b q := by
  constructor <;> intro p X Y hx hy cl <;>
    obtain ⟨h,hc,hxy,hb,hq⟩ := p X Y hx hy cl <;>
    have hs : ∀ t ∈ X ∪ Y, t < b := by
      intro t ht
      rcases Finset.mem_union.mp ht with h|h
      · exact (hx t h).trans_le ab
      · exact (hy t h).2
  all_goals
    have ht : ∀ t ∈ X ∪ Y, h t < b := by
      intro t ht
      rcases Finset.mem_union.mp ht with ht|ht
      · rw [hc.2 _ ht]; exact (hx t ht).trans_le ab
      · exact (hb t ht).trans_le ab
  · exact ⟨h,(cover_congr e₁ e₂ hs ht).mp hc,hxy,hb,hq⟩
  · exact ⟨h,(cover_congr e₁ e₂ hs ht).mpr hc,hxy,hb,hq⟩

theorem pull_side_congr {ρ a b : O} {R₁ R₂ : BinaryRow} {q q' : O → O → Prop}
    (e : ∀ y z, a ≤ y → y < b → z < a → (q y z ↔ q' y z)) :
    Pull ρ R₁ R₂ a b q ↔ Pull ρ R₁ R₂ a b q' := by
  constructor <;> intro p X Y hx hy cl <;>
    obtain ⟨h,hc,hxy,hb,hq⟩ := p X Y hx hy cl <;> refine ⟨h,hc,hxy,hb,?_⟩
  · intro y hy'; exact (e _ _ (hy _ hy').1 (hy _ hy').2 (hb _ hy')).mp (hq _ hy')
  · intro y hy'; exact (e _ _ (hy _ hy').1 (hy _ hy').2 (hb _ hy')).mpr (hq _ hy')

theorem cof_congr {ρ a b c : O} {R₁ R₂ S₁ S₂ : BinaryRow} {X Y : Finset O}
    (ac : a ≤ c) (bc : b ≤ c) (hx : ∀ x ∈ X, x < a) (hy : ∀ x ∈ Y, x < a)
    (e₁ : ∀ x y, x < c → y < c → (R₁ x y ↔ S₁ x y))
    (e₂ : ∀ x y, x < c → y < c → (R₂ x y ↔ S₂ x y)) :
    Cof ρ R₁ R₂ X Y b ↔ Cof ρ S₁ S₂ X Y b := by
  have hs : ∀ t ∈ X ∪ Y, t < c := by
    intro t ht
    rcases Finset.mem_union.mp ht with h|h
    · exact (hx t h).trans_le ac
    · exact (hy t h).trans_le ac
  constructor <;> intro p u hu <;> obtain ⟨h,hc,hb⟩ := p u hu
  all_goals
    have ht : ∀ t ∈ X ∪ Y, h t < c := by
      intro t ht
      rcases Finset.mem_union.mp ht with ht|ht
      · rw [hc.2 _ ht]; exact (hx t ht).trans_le ac
      · exact (hb t ht).2.trans_le bc
  · exact ⟨h,(cover_congr e₁ e₂ hs ht).mp hc,hb⟩
  · exact ⟨h,(cover_congr e₁ e₂ hs ht).mpr hc,hb⟩

theorem up_congr {ρ a b : O} {R₁ R₂ S₁ S₂ : BinaryRow}
    (ab : a ≤ b)
    (e₁ : ∀ x y, x < b → y < b → (R₁ x y ↔ S₁ x y))
    (e₂ : ∀ x y, x < b → y < b → (R₂ x y ↔ S₂ x y)) :
    Up ρ R₁ R₂ a b ↔ Up ρ S₁ S₂ a b := by
  constructor <;> intro h X Y hx hy cx cy hxy u
  · exact (cof_congr ab le_rfl hx hy e₁ e₂).mp
      (h X Y hx hy cx cy hxy ((cof_congr ab ab hx hy e₁ e₂).mpr u))
  · exact (cof_congr ab le_rfl hx hy e₁ e₂).mpr
      (h X Y hx hy cx cy hxy ((cof_congr ab ab hx hy e₁ e₂).mp u))

private theorem prior1_eq (ρ b x y : O) (h : y < b) :
    prior b (fun z _=>columns ρ z) false x y ↔ rel1 ρ x y := by simp [prior,h,rel1]

private theorem prior2_eq (ρ b x y : O) (h : y < b) :
    prior b (fun z _=>columns ρ z) true x y ↔ rel2 ρ x y := by simp [prior,h,rel2]

theorem rel1_spec {ρ a b : O} :
    rel1 ρ a b ↔ a ≤ b ∧ Pull ρ (rel1 ρ) (rel2 ρ) a b (fun _ _ => True) := by
  conv_lhs => unfold rel1; rw [column_eq]
  change (a ≤ b ∧ _) ↔ _
  constructor <;> rintro ⟨ab,h⟩ <;> refine ⟨ab,?_⟩
  · exact (pull_congr ab (fun x y _ hy => prior1_eq ρ b x y hy)
      (fun x y _ hy => prior2_eq ρ b x y hy)).mp h
  · exact (pull_congr ab (fun x y _ hy => prior1_eq ρ b x y hy)
      (fun x y _ hy => prior2_eq ρ b x y hy)).mpr h

private theorem firstColumn_eq (ρ b x : O) :
    firstColumn ρ b (fun z _=>columns ρ z) x ↔ rel1 ρ x b := by
  conv_rhs => unfold rel1; rw [column_eq]
  rfl

private theorem extendFirst_eq (ρ a b z : O) (ab : a ≤ b) :
    extendFirst ρ b (fun x _=>columns ρ x) z a ↔ rel1 ρ z a := by
  rcases ab.lt_or_eq with h|rfl
  · simpa [extendFirst,h.ne] using prior1_eq ρ b z a h
  · simpa [extendFirst] using firstColumn_eq ρ a z

theorem rel2_spec {ρ a b : O} :
    rel2 ρ a b ↔ a ≤ b ∧ Up ρ (rel1 ρ) (rel2 ρ) a b ∧
      Pull ρ (rel1 ρ) (rel2 ρ) a b (fun y z => rel1 ρ y b → rel1 ρ z a) := by
  conv_lhs => unfold rel2; rw [column_eq]
  change (a ≤ b ∧ _ ∧ _) ↔ _
  have part (ab : a ≤ b) := up_congr (ρ:=ρ) ab
    (fun x y _ hy => prior1_eq ρ b x y hy) (fun x y _ hy => prior2_eq ρ b x y hy)
  have pp (ab : a ≤ b) :=
    (pull_congr (ρ:=ρ) (q:=fun y z =>
        firstColumn ρ b (fun x _=>columns ρ x) y →
        extendFirst ρ b (fun x _=>columns ρ x) z a)
      ab (fun x y _ hy => prior1_eq ρ b x y hy)
      (fun x y _ hy => prior2_eq ρ b x y hy)).trans
    (pull_side_congr (fun y z _ _ _ => (firstColumn_eq ρ b y).imp (extendFirst_eq ρ a b z ab)))
  constructor <;> rintro ⟨ab,u,p⟩
  · exact ⟨ab,(part ab).mp u,(pp ab).mp p⟩
  · exact ⟨ab,(part ab).mpr u,(pp ab).mpr p⟩

theorem rel2_le_rel1 {ρ a b : O} (h : rel2 ρ a b) : rel1 ρ a b := by
  obtain ⟨ab,_,p⟩ := rel2_spec.mp h
  refine rel1_spec.mpr ⟨ab,?_⟩
  intro X Y hx hy cl
  obtain ⟨m,hm,mxy,mb,_⟩ := p X Y hx hy cl
  exact ⟨m,hm,mxy,mb,fun _ _ => trivial⟩

end LogicUnity.CrossRepo.DotAnswerCoreWall
