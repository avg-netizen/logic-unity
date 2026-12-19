import LogicUnity.CrossRepo.JointPinsBlockEquation

/-!
# A single application on a domain closed under its own answers

The domain contains all prescribed points, is closed under every
old shift, and is also closed under the new map. The same r solves
the equation globally. Its signed diagram is asserted on the domain.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)
open RealizePair
variable {f : H → IterUlt M}

namespace Inside
variable (v : Inside p H f) {R : IterUlt M → IterUlt M}
include v

theorem diagram (m : StrictMono q)
    (h : ∀ x, R (f x) = f (v.toSeedHull.act m x)) :
    DiagramOn (Set.range f) R := by
  classical
  haveI : Nonempty H := ⟨v.point 0⟩
  let g := Function.invFun f
  have b (x : I) (i : x ∈ Set.range f) : f (g x) = x :=
    Function.invFun_eq i
  have c (x : I) (i : x ∈ Set.range f) : f (v.toSeedHull.act m (g x)) = R x :=
    (h _).symm.trans (congrArg R (b x i))
  constructor
  · intro φ x l
    let z := g ∘ x
    have a := (v.elementary φ z).trans
      ((v.elementary.comp (v.toSeedHull.elementary m) φ z).symm)
    exact (sat_congr φ (v:=x) (w:=f ∘ z) (fun i u => (b _ (l i u)).symm)).trans
      (a.trans (sat_congr φ (fun i u => c _ (l i u))))
  intro n x y l
  have a := v.act_rows m n (g ∘ x) (g ∘ y)
  exact ⟨fun t => (a.mp (t.congr (fun i u => (b _ (l i u).1).symm)
      (fun i u => (b _ (l i u).2).symm))).congr
        (fun i u => c _ (l i u).1) (fun i u => c _ (l i u).2),
    fun t => (a.mpr (t.congr (fun i u => (c _ (l i u).1).symm)
      (fun i u => (c _ (l i u).2).symm))).congr
        (fun i u => b _ (l i u).1) (fun i u => b _ (l i u).2)⟩

end Inside

structure ClosedApplication (A : Set I) (R : I → I) : Prop where
  seeds : ∀ n, s n ∈ A
  shifts : ∀ {σ : ℕ → ℕ} (b : StrictMono σ), Set.MapsTo (shift M σ b) A A
  eq : ∀ x, R (kShift M x) = kShift M (up M x)
  maps : Set.MapsTo R A A
  diagram : DiagramOn A R

theorem Inside.closed (v : Inside p H f) (w : Spacing p) {R : I → I}
    (e : ∀ x, R (kShift M x) = kShift M (up M x))
    (a : ∀ x, R (f x) = f (v.toSeedHull.act (third_mono p) x)) :
    ClosedApplication (Set.range f) R := by
  refine ⟨fun n => ⟨_,v.at_seed n⟩,fun b => v.shift_stable w b,e,?_,v.diagram _ a⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,(a x).symm⟩

theorem closed_application {F : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #F ≤ κ) (m : κ ≤ #Ω) :
    ∃ A : Set I, F ⊆ A ∧ #A ≤ κ ∧ ∃ R : I → I, ClosedApplication A R := by
  have t : Blocks thin := ⟨thin_spacing.mono,rfl⟩
  obtain ⟨H,i,g,f,v⟩ := inside t l b m
  obtain ⟨R,e,a⟩ := v.total_equation thin_spacing
  exact ⟨_,i.trans v.cover,mk_range_le.trans g,R,v.closed thin_spacing e a⟩

theorem closed_countable {F : Set I} (b : F.Countable) :
    ∃ A : Set I, F ⊆ A ∧ A.Countable ∧ ∃ R : I → I, ClosedApplication A R := by
  haveI := infinite_base M
  haveI := b.to_subtype
  obtain ⟨A,i,m,h⟩ := closed_application le_rfl (mk_le_aleph0 (α:=F)) (aleph0_le_mk Ω)
  exact ⟨A,i,(Cardinal.mk_le_aleph0_iff.mp m),h⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.diagram
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.closed_application
#print axioms LogicUnity.CrossRepo.JointPinsRoom.closed_countable
