import LogicUnity.CrossRepo.JointPinsRankProfilesCheck

/-!
# Exact recognition of labelled unary profiles

The check uses only the rows, bounded membership graphs, and formulas
of the ambient membership structure. Its success is equivalent to a
unique genuine nonidentity realizer.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Profiles
open Horizon LaverFBridge
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "Ar" => Self ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
variable {u v : Self ho} {n m : ℕ}

theorem recognize (R : Data z) : Checked z R ↔ ∃! u : Self ho, trace z u = R := by
  constructor
  · intro t
    choose f h using t.total
    let e : RankEmbedding o :=
      ⟨f,fun {n} φ x => t.transfer n φ x (f ∘ x) (fun i => h _)⟩
    have m : MovesObject e := by
      obtain ⟨n,w⟩ := t.movement
      have y := ((t.reads n _ (κ n) _ _ (h (subsetCode _ Set.univ)) (h _)).mp w).1
      refine ⟨levels o (κ n),fun l => ?_⟩
      change f (levels o (κ n)) = _ at l
      rw [l] at y
      exact (lt_irrefl _) (level_lt.mp y)
    let u := generator ho e m
    have l : trace z u = R := by
      funext n S p
      exact propext ((recorded z u n S p).trans (t.reads n S p _ _ (h _) (h _)).symm)
    exact ⟨u,l,fun _ w => trace_inj z (w.trans l.symm)⟩
  rintro ⟨u,rfl,_⟩
  exact passes z u

theorem agrees (R : Data z) :
    Checked z R ↔ Moving z R ∧ Compatible z R :=
  (recognize z R).trans (pairwise z R)

theorem decoded_graph (R : Data z) (h : Checked z R) :
    ∃! e : RankEmbedding o, MovesObject e ∧ ∀ x y, Output z R x y ↔ e x = y := by
  obtain ⟨u,rfl,_⟩ := (recognize z R).mp h
  refine ⟨asEmbedding ho u,⟨asEmbedding_moves ho u,output_iff z u⟩,?_⟩
  intro e t
  ext x : 1
  exact (t.2 x _).mp ((output_iff z u x _).mpr rfl)


end Profiles

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.recognize
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.agrees
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.decoded_graph
