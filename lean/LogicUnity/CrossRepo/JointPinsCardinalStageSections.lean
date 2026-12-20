import LogicUnity.CrossRepo.JointPinsCardinalStageForms

/-!
# Reading the intrinsic diagrams from charts

It suffices to compare each chart separately with the intrinsic
formulas and rows of the union. The ambient comparisons are already
known and use precisely the same finite families.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w z y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}

noncomputable def column (A : Atlas M H) (h : Good X w) (x : H) := point h x A

theorem higher (x : hull A X) : ∃ y, x < y := by
  obtain ⟨w,h,z,e⟩ := x.property
  obtain ⟨i,l⟩ := A.cofinal z
  exact ⟨point h (A.point i) A,(e.symm.trans_lt (strict A h.1 l))⟩

theorem carrier_of_columns (b : Basis X)
    (e : ∀ w, ∀ h : Good X w, Elementary (column A h))
    (k : ∀ w, ∀ h : Good X w, ∀ n x y, E n x y ↔ E n (column A h ∘ x) (column A h ∘ y)) :
    Products.Carrier (hull A X) := by
  constructor
  · intro φ x
    obtain ⟨w,l,f,d⟩ := family A b ((Finset.range (bd φ)).image x)
    have t (i) (m : i < bd φ) : (column A l ∘ (f ∘ x)) i = x i :=
      d _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr m))
    have u : Sat φ (atRow A w ∘ (f ∘ x)) ↔ Sat φ (Subtype.val ∘ x) :=
      sat_congr _ (fun i m => congrArg Subtype.val (t i m))
    exact u.symm.trans ((elem A l.1 φ _).trans
      ((e w l φ _).symm.trans (sat_congr φ t)))
  intro n x y
  let F := Finset.range (n+1)
  obtain ⟨w,l,f,d⟩ := family A b (F.image x ∪ F.image y)
  have a (i) (m : i ≤ n) : (column A l ∘ (f ∘ x)) i = x i :=
    d _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le m))))
  have q (i) (m : i ≤ n) : (column A l ∘ (f ∘ y)) i = y i :=
    d _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le m))))
  exact (ground_rows a q).symm.trans ((k w l n _ _).symm.trans
    ((rows A l.1 n _ _).trans (ground_rows
      (fun i m => congrArg Subtype.val (a i m)) (fun i m => congrArg Subtype.val (q i m)))))

theorem shrink (m : #X < #Ω) (h : D ∈ M.U) :
    ∃ f : I → Ω, StrictMonoOn f X ∧ Set.MapsTo f X D := by
  classical
  obtain ⟨e⟩ := enumerate h
  have l : Ordinal.type (α:=X) (· < ·) < Ordinal.type (α:=Ω) (· < ·) := by
    rw [←base_order_type (M:=M),Cardinal.lt_ord,Ordinal.card_type]
    exact m
  choose g v using fun x : X => Ordinal.typein_surj (α:=Ω) (· < ·)
    ((Ordinal.typein_lt_type (α:=X) (· < ·) x).trans l)
  have k : StrictMono g := by
    intro x y a
    rw [←Ordinal.typein_lt_typein (α:=Ω) (· < ·),v,v]
    exact (Ordinal.typein_lt_typein _).mpr a
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let r (x : I) := if b : x ∈ X then (e (g ⟨x,b⟩)).val else d
  refine ⟨r,fun x a y b l => ?_,fun x a => ?_⟩
  · simp only [r,dif_pos a,dif_pos b]
    exact e.strictMono (k (show (⟨x,a⟩ : X) < ⟨y,b⟩ from l))
  simp only [r,dif_pos a]
  exact Subtype.property _

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.higher
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.carrier_of_columns
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.shrink
