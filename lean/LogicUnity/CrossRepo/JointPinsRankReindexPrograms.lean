import LogicUnity.CrossRepo.JointPinsRankReindexArrow

/-!
# Exactly the eventually translating lifts are finite programs

Every nonempty list of omissions gives an actual program. In the
other direction the tail theorem applies to all programs.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Reindex
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
variable {ho : IsSuccPrelimit o} {l r : List ℕ} {a b i k n : ℕ} {f g : ℕ → ℕ}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o

theorem as_program (h : l ≠ []) : ∃ w : Code, (RealizeQiSource.eval C z w).val.val = onRank z l := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    by_cases e : l = []
    · subst l
      exact ⟨orbitWord p,by rw [eval_orbit];rfl⟩
    obtain ⟨w,t⟩ := ih e
    refine ⟨.comp (orbitWord p) w,?_⟩
    rw [RealizeQiSource.eval,eval_orbit,onRank]
    exact congrArg (fun g => (D p).val.val ∘ g) t

theorem program_iff (h : StrictMono f) (v : f ≠ id) :
    (∃ w : Code, RealizeQiSource.eval C z w = arrow z h v) ↔ RealizeRestriction.TotalMap f := by
  constructor
  · rintro ⟨w,e⟩
    apply (RealizeRestriction.total_iff C z f).mp
    exact ⟨w,fun i => by rw [e,arrow_act]⟩
  rintro ⟨_,k,_,n,t⟩
  obtain ⟨l,rfl⟩ := translated h t
  obtain ⟨w,e⟩ := as_program z (l:=l) (by rintro rfl;exact v rfl)
  exact ⟨w,Subtype.ext (Subtype.ext (e.trans (finite z l).symm))⟩

theorem word_lift (l : List ℕ) (v : route l ≠ id) :
    (arrow z (strict l) v).val.val = onRank z l := finite z l

theorem omit_ne (i : ℕ) : skipAt i ≠ id :=
  fun e => (show skipAt i i ≠ i by simp [skipAt]) (congrFun e i)

theorem arrow_skip (i : ℕ) : arrow z (skipAt_mono i) (omit_ne i) = D i :=
  Subtype.ext (Subtype.ext (omission z i))

theorem arrow_eq (h : StrictMono f) (u : f ≠ id) (k : StrictMono g) (v : g ≠ id) :
    arrow z h u = arrow z k v ↔ f = g := by
  refine ⟨fun e => (faithful z h k).mp ?_,by rintro rfl;rfl⟩
  exact congrArg (fun t : Ar => t.val.val) e


end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.as_program
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.program_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.word_lift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.omit_ne
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.arrow_skip
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.arrow_eq
