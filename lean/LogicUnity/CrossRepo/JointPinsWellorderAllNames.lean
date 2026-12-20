import LogicUnity.CrossRepo.JointPinsWellorderDiagonal

/-!
# Canonical one-step comparisons give a global well-ordering
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}

open ShiftIteration

variable (z)
local notation "Pt" => Position z X
local notation "E" => earlier (X := X) z
local notation "K" => exposeOld (X := X) z
local notation "T" => canonical z X
local notation "place" => Diagram.put (levels z X)


variable [WellFoundedLT X] [WellFoundedLT α]
variable (d : Diagonal z f X) (g : ℕ ↪o α) (s : ∀ i n, g (step z i n) ≤ f i (g n))
include d g s

theorem Diagonal.stages (x : X) :
    Stable (axes z X) f (domains z X) (through z x) := by
  letI : Nonempty α := ⟨g 0⟩
  induction x using (wellFounded_lt (α := X)).induction with
  | h x ih =>
    have prior : Stable (axes z X) f (domains z X) (E x) := by
      apply patch (nested z) (closed z)
      intro a w
      rcases ((continuous z X).1 x a).mp w with b|⟨y,l,c,t,rfl⟩
      · exact ⟨base z X,first_domain z,base_sub z x,b,
          start (base_rates z g s) (base_le z)⟩
      exact ⟨through z y,last_domain z y,through_sub z l,⟨c,t,rfl⟩,ih y l⟩
    have k : (E x).Nonempty := ⟨_,(T).ready x 0⟩
    exact advance prior k (split z x) (d.extend z x)

theorem Diagonal.global :
    Stable (axes z X) f (domains z X) Set.univ := by
  letI : Nonempty α := ⟨g 0⟩
  apply patch (nested z) (closed z)
  intro a _
  rcases (continuous z X).2 a with b|⟨y,c,t,rfl⟩
  · exact ⟨base z X,first_domain z,Set.subset_univ _,b,
      start (base_rates z g s) (base_le z)⟩
  exact ⟨through z y,last_domain z y,Set.subset_univ _,⟨c,t,rfl⟩,d.stages z g s y⟩

theorem Diagonal.wellFounded : WellFounded (Less (X := X) z) := by
  obtain ⟨p,h,_⟩ := d.global z g s
  have m : StrictMono p := fun _ _ u => h.1 (Set.mem_univ _) (Set.mem_univ _) u
  exact (precise z).mp m.wellFoundedLT

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Diagonal.stages
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Diagonal.global
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Diagonal.wellFounded
