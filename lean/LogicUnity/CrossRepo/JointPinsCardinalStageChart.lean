import LogicUnity.CrossRepo.JointPinsCardinalBaseCopyCriterion

/-!
# Charts with labels in the iterate

A whole sequence of labels in the iterate gives a single common
chart, increasing on the name order. Reading a name in that chart
commutes both with reindexing its slots and with shifting the labels.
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

theorem increasing (m : StrictMono w) (n : ℕ) :
    AE M {t | ∃ u, StrictMono u ∧ ∀ i < n, val (w i) t = u i} := by
  have l := Full.Thin.ae_first n (fun j => {t | ∀ i < j, val (w i) t < val (w j) t})
    (M:=M) (fun j _ => Full.Thin.ae_first j (fun i => {t | val (w i) t < val (w j) t})
      (fun _ h => (lt_iff_ae _ _).mp (m h)))
  refine l.mono fun t h => ?_
  obtain ⟨u,d,e⟩ := Atlas.extend M (fun i : Fin n => val (w i.val) t)
    (fun i j b => h j j.isLt i b)
  exact ⟨u,d,fun i l => (e ⟨i,l⟩).symm⟩

theorem both (A : Atlas M H) (m : StrictMono w) (x y : H) :
    AE M {t | ∃ u, StrictMono u ∧ val (A.build x w) t = A.read u x ∧
      val (A.build y w) t = A.read u y} := by
  refine ((increasing m (max (span x) (span y))).inter
    ((A.at_build x w).inter (A.at_build y w))).mono ?_
  rintro t ⟨⟨u,l,e⟩,h,j⟩
  exact ⟨u,l,Eq.trans h (A.finite _ _ _ (fun i b => e i (b.trans_le (le_max_left _ _)))),
    Eq.trans j (A.finite _ _ _ (fun i b => e i (b.trans_le (le_max_right _ _))))⟩

theorem strict (A : Atlas M H) (m : StrictMono w) :
    StrictMono (fun x : H => A.build x w) := by
  intro x y h
  apply (lt_iff_ae _ _).mpr
  refine (both A m x y).mono ?_
  rintro t ⟨u,k,e,d⟩
  exact e.trans_lt (((A.truth _ k).mono h).trans_eq d.symm)

theorem finite (A : Atlas M H) (x : H) (b : ∀ i < span x, w i = z i) :
    A.build x w = A.build x z := by
  apply (eq_iff_ae _ _).mpr
  refine ((A.at_build x w).inter (A.at_build x z)).mono ?_
  rintro t ⟨e,k⟩
  exact Eq.trans e ((A.finite x _ _ fun i l => congrArg (run t) (b i l)).trans (Eq.symm k))

theorem index (A : Atlas M H) (m : StrictMono w) (a : StrictMono p) (x : H) :
    A.build (A.act a x) w = A.build x (w ∘ p) := by
  let N := max (span (A.act a x)) (p (span x))
  apply (eq_iff_ae _ _).mpr
  refine ((increasing m N).inter ((A.at_build (A.act a x) w).inter
    (A.at_build x (w ∘ p)))).mono ?_
  rintro t ⟨⟨u,l,e⟩,h,k⟩
  exact Eq.trans h ((A.finite _ _ u (fun i b => e i (b.trans_le (le_max_left _ _)))).trans
    ((A.rename _ l a x).trans ((A.finite x _ _ fun i b =>
      (e _ ((a b).trans_le (le_max_right _ _))).symm).trans (Eq.symm k))))

theorem label (v : Pointed A g) (m : StrictMono w) (i : ℕ) :
    A.build (A.point i) w = Full.Thin.trim g (w i) := by
  have k : StrictMono (fun n : ℕ => i+n) := fun _ _ l => Nat.add_lt_add_left l i
  have t : A.act k (A.point 0) = A.point i := A.toSeedHull.act_point k 0
  rw [←t,index A m k,Atlas.Code.evaluate v (m.comp k)]
  rfl

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.both
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.index
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.label
