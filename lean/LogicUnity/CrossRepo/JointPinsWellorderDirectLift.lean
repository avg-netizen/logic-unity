import LogicUnity.CrossRepo.JointPinsWellorderDirectRank

/-!
# The universal property for elementary cocones
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)

theorem place_family {U : Type*} [Finite U] (x : U → Stage z X) :
    ∃ F y, place z F ∘ y = x := by
  letI := Fintype.ofFinite U
  choose F u h using fun i => place_full z (x i)
  let G := Finset.univ.biUnion F
  refine ⟨G,fun i => send z (F i) G (u i),funext fun i => ?_⟩
  exact (place_move z (Finset.subset_biUnion_of_mem F (Finset.mem_univ i)) _).trans (h i)

theorem check_on_copies (p : Stage z X → M)
    (f : Finset X → Space o ↪ₑ[membership] M) (t : ∀ F x, p (place z F x) = f F x)
    {U : Type*} [Finite U] (φ : membership.Formula U) (x : U → Stage z X) :
    φ.Realize (p ∘ x) ↔ φ.Realize x := by
  obtain ⟨F,y,rfl⟩ := place_family z x
  rw [← Function.comp_assoc,show p ∘ place z F = f F from funext (t F)]
  exact (f F).map_formula φ y |>.trans ((place z F).map_formula φ y).symm

noncomputable def lift (f : Finset X → Space o ↪ₑ[membership] M)
    (t : ∀ F G, F ⊆ G → ∀ x, f G (send z F G x) = f F x) : Stage z X ↪ₑ[membership] M := by
  have h : (system z X).Unary (fun F => (f F : Space o → M)) := t
  exact ⟨h.desc,fun _ => check_on_copies z h.desc f h.put⟩

theorem lift_place (f : Finset X → Space o ↪ₑ[membership] M)
    (t : ∀ F G, F ⊆ G → ∀ x, f G (send z F G x) = f F x)
    (F : Finset X) (x : Space o) : lift z f t (place z F x) = f F x :=
  Diagram.Unary.put (s:=system z X) (g:=fun F => (f F : Space o → M)) t F x

omit [membership.Structure M] in
theorem ext {p q : Stage z X → M} (t : ∀ F x, p (place z F x) = q (place z F x)) :
    p = q := by
  funext x
  obtain ⟨_,_,rfl⟩ := place_full z x
  exact t _ _

#print axioms place_family
#print axioms check_on_copies
#print axioms lift
#print axioms lift_place
#print axioms ext

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
