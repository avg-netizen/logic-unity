import LogicUnity.CrossRepo.JointPinsRankProfilesCollapse

/-!
# On a genuine unary row the decoder returns the actual image

Use the moved list on target labels. Its entire predecessor relation
can be read at single target coordinates, and the last test selects
exactly the members of the required image.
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

variable {b : Set.Iio o} {x y : Space o}

theorem actual [Nonempty (Set.Iio b)] (K : Key b) (u : Ar)
    (m : x.val.rank ≤ b.val) : Value K (UnaryProbe u b) x (u.val.val x) := by
  let a := (A).act u b
  let c := u.val.val K.c
  let v (i : Set.Iio a) := read c (ground a i)
  obtain ⟨f,h,t⟩ := PairOrder.read_single u K.pairs
  refine ⟨a,single_univ u b,f,h,v,?_,?_⟩
  · have r (j i : Set.Iio a) :
        network K (UnaryProbe u b) f j i ↔ objMem (v j) (v i) := by
      have w := (t (Edges b K.c) j.val i.val).symm.trans
        (probe_link u b K.c j.val i.val)
      constructor
      · intro q
        exact (w.mp ⟨j,i,rfl,rfl,q⟩).2.2
      intro q
      obtain ⟨k,l,e,g,p⟩ := w.mpr ⟨j.prop,i.prop,q⟩
      obtain rfl := (Subtype.ext e : k = j)
      obtain rfl := (Subtype.ext g : l = i)
      exact p
    intro i y
    constructor
    · intro p
      obtain ⟨q,l,w⟩ := (K.cover.move u).predecessor i.prop p
      let j : Set.Iio a := ⟨q,l⟩
      exact ⟨j,(r j i).mpr (show objMem (v j) (v i) from
        (show v j = y from w).symm ▸ p),w⟩
    rintro ⟨j,p,rfl⟩
    exact (r j i).mp p
  intro y
  constructor
  · intro p
    obtain ⟨q,l,rfl⟩ := K.cover.cover_image u m p
    exact ⟨⟨q,l⟩,(unary_members u K.c x q l).mpr p,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact (unary_members u K.c x i.val i.prop).mp h

theorem value_iff [Nonempty (Set.Iio b)] (K : Key b) (u : Ar)
    (m : x.val.rank ≤ b.val) : Value K (UnaryProbe u b) x y ↔ u.val.val x = y :=
  ⟨fun t => (actual K u m).unique t,fun e => e ▸ actual K u m⟩

theorem nonempty (n : ℕ) : Nonempty (Set.Iio (κ n)) := by
  rw [←crit_uWord]
  exact crit_nonempty (uWord A z n)

theorem read_iff (u : Ar) (m : x.val.rank ≤ (κ n).val) :
    Value (key z n) (trace z u n) x y ↔ u.val.val x = y := by
  letI := nonempty z n
  exact value_iff _ u m

end Profiles

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.actual
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.value_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.nonempty
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.read_iff
