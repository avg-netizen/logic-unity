import LogicUnity.CrossRepo.JointPinsRankSingleRecovery

/-!
# Enumerating the entire critical rank at one cut

Use a pair of labels for the rank of the object and a name from the
corresponding smaller list. The resulting list can have repetitions.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon LaverFBridge
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "Ar" => Self ho
variable {d b : Set.Iio o} {u v : Self ho} {c x : Space o}

theorem names_of [Nonempty (Set.Iio b)] (ho : IsSuccPrelimit o)
    (f : Set.Iio b → Space o)
    (t : ∀ i, objMem (f i) (levels o d))
    (s : ∀ x, objMem x (levels o d) → ∃ i, f i = x) :
    ∃ c, Names b d c := by
  classical
  let F := f ∘ Function.invFun (ground b)
  obtain ⟨c,w⟩ := graph_code ho b d F (fun x _ => t _)
  have e (i : Set.Iio b) : read c (ground b i) = f i := by
    refine (w (ground b i) (level_lt.mpr i.prop)).trans ?_
    exact congrArg f (Function.leftInverse_invFun (ground b).injective i)
  refine ⟨c,?_,?_⟩
  · intro x l m
    obtain ⟨i,rfl⟩ := (ground_mem b x).mp ⟨m,l⟩
    exact ⟨_,t i,e i⟩
  intro z r
  obtain ⟨i,rfl⟩ := s z r
  exact ⟨ground b i,in_hierarchy.mpr ⟨_,rfl⟩,level_lt.mpr i.prop,e i⟩

theorem crit_nonempty (u : Ar) : Nonempty (Set.Iio ((A).crit u)) := by
  have t : 0 < ((A).crit u).val := Strong.positive (a:=u.val) u.prop
  exact ⟨⟨⟨0,t.trans ((A).crit u).prop⟩,t⟩⟩

theorem full_names (u : Ar) :
    ∃ c, Names ((A).crit u) ((A).crit u) c := by
  classical
  let a := (A).crit u
  letI : Nonempty (Set.Iio a) := crit_nonempty u
  have l : IsSuccPrelimit a.val := Strong.prelimit (a:=u.val) u.prop
  let r (i : Set.Iio a) : O := ⟨succ i.val.val,ho.succ_lt i.val.prop⟩
  have t (i : Set.Iio a) : r i < a := l.succ_lt i.prop
  choose g k using fun i => names_of_crit u (t i) (bot_le.trans_lt (lt_succ i.val.val))
  obtain ⟨e⟩ := PairOrder.at_critical u
  let f (p : Set.Iio a × Set.Iio a) := read (g p.1) (ground a p.2)
  apply names_of ho (f ∘ e.symm)
  · intro j
    exact (horizon ho).increasing (t (e.symm j).1).le ((k (e.symm j).1).bound (e.symm j).2)
  intro y m
  let i : Set.Iio a := ⟨⟨y.val.rank,mem_vonNeumann.mp y.prop⟩,rank_lt.mp m⟩
  obtain ⟨j,w⟩ := (k i).hit (x:=y) (rank_lt.mpr (lt_succ y.val.rank))
  exact ⟨e (i,j),by rw [Function.comp_apply,e.symm_apply_apply]; exact w⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.names_of
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.crit_nonempty
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.full_names
