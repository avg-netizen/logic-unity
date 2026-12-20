import LogicUnity.CrossRepo.JointPinsCardinalStageAmbient

/-!
# Ambient truth and critical points

Every induced map of the full iterate reflects and preserves
formulas and rows. At the image of a first moved label the two
mover conditions hold on the full iterate.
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
variable {H : Set (IterUlt M)} {D : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)


variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

open RealizePair (LocallyFinite)

variable {S : Set ℕ}
open RealizeRestriction (TotalMap peel eventual_id)

variable {B : EmbeddingAlgebra.{u,v} X} {z : B.A}

namespace Ambient
local notation "All" => (Set.univ : Set I)
local notation "Whole" => hull A All


theorem under (A : Atlas M H) (a : StrictMono r) (x : hull A All) :
    run A a (iso A x) = iso A (act A (total a) x) := rfl

variable (v : Ready A)
include v

theorem elem (a : StrictMono r) : Elementary (run A a) :=
  Products.elementary_under (iso A) higher (elementary (base M) (total a) v) (under A a)

theorem rows (a : StrictMono r) (n : ℕ) (x y : ℕ → I) :
    E n x y ↔ E n (run A a ∘ x) (run A a ∘ y) := by
  let k : I → Whole := fun z => ⟨z,has A z⟩
  have u := carrier v (base M)
  exact (u.pins n (k ∘ x) (k ∘ y)).symm.trans
    ((Expansion.signed (base M) (total a) v _ _ _).trans
      (u.pins _ (act A (total a) ∘ k ∘ x) (act A (total a) ∘ k ∘ y)))

theorem moves (t : Pointed A g) (a : StrictMono r) (x : I)
    (j : ∀ y < x, r y = y) (l : x < r x) :
    Mover (run A a) (Full.Thin.trim g x) := by
  have u := mover (base M) (total a) v t ⟨x,trivial⟩ (fun _ _ e => j _ e) l
  exact Products.move_under (iso A) u (under A a)

theorem images (t : Pointed A g) (a : StrictMono r) (x : I)
    (j : ∀ y < x, r y = y) (l : x < r x) :
    MoverI (run A a) (Full.Thin.trim g x) := by
  have u := moves v t a x j l
  exact (elem v a).mover u.fix u.moves

theorem cores (t : Pointed A g) (x : I) :
    Core (Full.Thin.trim g x) ∧ CoreI (Full.Thin.trim g x) :=
  ambient (base M) v t ⟨x,trivial⟩

omit v in
theorem iterate (t : Pointed A g) (a : StrictMono r) (x : I) (n : ℕ) :
    (run A a)^[n] (Full.Thin.trim g x) = Full.Thin.trim g (r^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,at_label t,Function.iterate_succ_apply']

omit v in
theorem cofinal (t : Pointed A g) (a : StrictMono r) (x : I) (u : ∀ y, ∃ n, y < r^[n] x)
    (z : I) : ∃ n, z < (run A a)^[n] (Full.Thin.trim g x) := by
  obtain ⟨n,m⟩ := u z
  exact ⟨n,(m.trans_le (Full.Thin.mono t.strict).le_apply).trans_eq (iterate t a x n).symm⟩

end Ambient
end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.elem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.images
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.cores
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.iterate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.cofinal
