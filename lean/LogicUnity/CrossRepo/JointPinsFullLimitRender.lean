import LogicUnity.CrossRepo.JointPinsFullLimitOmissions

/-!
Every realization reflects the whole finite comparison

This necessity argument uses only the functor laws. Compare arbitrary
states by putting a common infinite tail after their real coordinates.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
variable {z} {o : Obj z X} {v₀ : State (Room X)}
open RnDilatorIteratedCollapse (Predilator Dilator Trace Psi psi_wellFounded normalForm_exists_unique)
variable {k l : ℕ}
variable {E : Predilator} {g : ℕ → E.obj ℕ}
namespace Faces
variable (h : Faces z E g)
include h

omit h in
noncomputable def render (g : ℕ → E.obj ℕ) (x : State X) :=
  E.map (embed x.1) (g x.2)

theorem render_add (x : State X) (a : X) : render g (add z x a) = render g x := by
  rcases x with ⟨F,n⟩
  by_cases m : a ∈ F
  · rw [present z m]
  rw [fresh z m]
  change E.map (embed (insert a F)) (g (step z (pos F a) n)) = E.map (embed F) (g n)
  rw [←h.eqn,←E.map_comp]
  exact congrArg (fun p => E.map p (g n)) (embed_insert m)

theorem render_grow (F : Finset X) (x : State X) :
    render g (grow z F x) = render g x := by
  induction F using Finset.induction_on with
  | empty => rw [empty]
  | insert a F _ ih => rw [insert_any,h.render_add,ih]

theorem render_same (u : x.1 = y.1) :
    render g x < render g y ↔ x.2 < y.2 := by
  rw [render,render,u,OrderEmbedding.lt_iff_lt,h.mono.lt_iff_lt]

theorem render_lt (x y : State X) :
    render g x < render g y ↔ Less z x y := by
  let F := x.1 ∪ y.1
  rw [←h.render_grow F x,←h.render_grow F y,h.render_same]
  · rfl
  rw [Limit.support,Limit.support,Finset.union_eq_left.mpr (show x.1 ⊆ F from Finset.subset_union_left),
    Finset.union_eq_left.mpr (show y.1 ⊆ F from Finset.subset_union_right)]

theorem render_eq (x y : State X) :
    render g x = render g y ↔ Twin z x y := by
  rw [Twin,←h.render_lt,←h.render_lt,not_lt,not_lt,and_comm,le_antisymm_iff]

theorem forced (w : ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], WellFoundedLT (E.obj X)) :
    Sound z := by
  intro X _ _
  haveI : WellFoundedLT (X ⊕ₗ ℕ) := ⟨Sum.lex_wf (wellFounded_lt (α:=X)) (wellFounded_lt (α:=ℕ))⟩
  haveI := w (X ⊕ₗ ℕ)
  exact Subrelation.wf (fun {x y} u => (h.render_lt x y).mpr u)
    (InvImage.wf (render (X:=X) g) wellFounded_lt)

end Faces

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.render_add
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.render_grow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.render_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.render_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.forced
