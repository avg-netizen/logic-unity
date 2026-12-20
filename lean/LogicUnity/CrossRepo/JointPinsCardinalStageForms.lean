import LogicUnity.CrossRepo.JointPinsCardinalStageAmalgamate

/-!
# Both signed diagrams on each genuine chart

In the ambient iterate, each chart is an elementary copy of
the name order and preserves both signs of every joint-pin row.
Any finite list of points in the union can use one such chart.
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

theorem list (A : Atlas M H) (m : StrictMono w) (F : Finset H) :
    AE M {t | ∃ u, StrictMono u ∧ ∀ x ∈ F, val (A.build x w) t = A.read u x} := by
  have k := AE.list (M:=M) F.toList _ (fun x _ => A.at_build x w)
  refine ((increasing m (F.sup span)).inter k).mono ?_
  rintro t ⟨⟨u,l,e⟩,h⟩
  exact ⟨u,l,fun x b => Eq.trans (h _ (Finset.mem_toList.mpr b)) (A.finite _ _ _
    (fun i a => e i (a.trans_le (Finset.le_sup (f:=span) b))))⟩

noncomputable def atRow (A : Atlas M H) (w : ℕ → I) (x : H) := A.build x w

theorem elem (A : Atlas M H) (m : StrictMono w) : Elementary (atRow A w) := by
  intro φ x
  obtain ⟨t,⟨u,k,e⟩,j⟩ := ((list A m ((Finset.range (bd φ)).image x)).inter
    (ae_fm φ (atRow A w ∘ x))).nonempty
  have l : Sat φ (vals (atRow A w ∘ x) t) ↔ Sat φ (A.read u ∘ x) :=
    sat_congr _ (fun i r => e _ (Finset.mem_image_of_mem x (Finset.mem_range.mpr r)))
  exact Iff.trans j (l.trans (A.truth _ k φ x))

theorem rows (A : Atlas M H) (m : StrictMono w) (n : ℕ) (x y : ℕ → H) :
    E n x y ↔ E n (atRow A w ∘ x) (atRow A w ∘ y) := by
  let F := Finset.range (n+1)
  obtain ⟨t,⟨u,k,e⟩,j⟩ := ((list A m (F.image x ∪ F.image y)).inter
    (ae_row n (atRow A w ∘ x) (atRow A w ∘ y))).nonempty
  have l : E n (vals (atRow A w ∘ x) t) (vals (atRow A w ∘ y) t) ↔
      E n (A.read u ∘ x) (A.read u ∘ y) := ground_rows
    (fun _ r => e _ (Finset.mem_union_left _ (Finset.mem_image_of_mem x
      (Finset.mem_range.mpr (Nat.lt_succ_of_le r)))))
    (fun _ r => e _ (Finset.mem_union_right _ (Finset.mem_image_of_mem y
      (Finset.mem_range.mpr (Nat.lt_succ_of_le r)))))
  exact (A.signs _ k _ _ _).trans (l.symm.trans (Iff.symm j))

theorem family (A : Atlas M H) (b : Basis X) (F : Finset (hull A X)) :
    ∃ w, ∃ u : Good X w, ∃ f : hull A X → H, ∀ x ∈ F, point u (f x) A = x := by
  classical
  haveI : Nonempty H := ⟨A.point 0⟩
  obtain ⟨w,u,l⟩ := together b (F.image Subtype.val) (A:=A) (by
    intro x m
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp m
    exact y.property)
  refine ⟨w,u,Function.invFun (fun x : H => point u x A),fun x m => ?_⟩
  obtain ⟨z,e⟩ := l _ (Finset.mem_image_of_mem _ m)
  exact Function.invFun_eq (f:=fun x : H => point u x A) ⟨z,Subtype.ext e⟩

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.list
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.elem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.family
