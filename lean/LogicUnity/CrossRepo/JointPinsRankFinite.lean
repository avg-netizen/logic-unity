import LogicUnity.CrossRepo.JointPinsRankSeed

/-!
# Fixed finite levels, bounded subsets and sequences

Every level up to and including V at omega is fixed. Countably many
subsets of one bounded domain have a common graph indexed by the
finite levels.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}
local notation "κ" => firstMove a

noncomputable def before (i : Set.Iio o) (P : Space o → Prop) : Space o := by
  let T := collect fun z => objMem z (levels o i) ∧ P z
  have sub : T.val ⊆ V_ i.val := by
    intro x m
    have h : belongs T ⟨x,lower (A:=T) m⟩ := m
    exact (collected.mp h).1
  exact ⟨T.val,mem_vonNeumann.mpr ((subset_vonNeumann.mp sub).trans_lt i.prop)⟩

theorem mem_before {i : Set.Iio o} {P : Space o → Prop} {z : Space o} :
    objMem z (before i P) ↔ objMem z (levels o i) ∧ P z := collected

theorem rank_before (i : Set.Iio o) (P : Space o → Prop) :
    (before i P).val.rank ≤ i.val :=
  subset_vonNeumann.mp ((sub_iff ..).mp fun _ m => (mem_before.mp m).1)

noncomputable def Strong.omegaIndex (h : Strong a.val) : Set.Iio o :=
  ⟨ω,h.above_omega.trans (κ).prop⟩

noncomputable def Strong.natIndex (h : Strong a.val) (n : ℕ) : Set.Iio o :=
  ⟨n,(natCast_lt_omega0 n).trans h.omegaIndex.prop⟩

noncomputable def Strong.slot (h : Strong a.val) (n : ℕ) : Space o :=
  levels o (h.natIndex n)

theorem Strong.slot_inj (h : Strong a.val) : Function.Injective h.slot := by
  intro i j w
  have t : (i : Ordinal.{u}) = j :=
    congrArg Subtype.val ((levels o).injective w)
  exact_mod_cast t

theorem Strong.slot_lt (h : Strong a.val) (n : ℕ) :
    objMem (h.slot n) (levels o h.omegaIndex) :=
  level_lt.mpr (natCast_lt_omega0 n)

theorem Strong.slot_fixed (h : Strong a.val) (n : ℕ) :
    a.val (h.slot n) = h.slot n :=
  h.below ((natCast_lt_omega0 n).trans h.above_omega)

theorem Strong.slot_of (h : Strong a.val) {x : Space o} (m : belongs (hierarchy o) x)
    (l : objMem x (levels o h.omegaIndex)) : ∃ n, h.slot n = x := by
  obtain ⟨i,rfl⟩ := in_hierarchy.mp m
  obtain ⟨n,e⟩ := lt_omega0.mp (show i.val < ω from level_lt.mp l)
  exact ⟨n,congrArg (levels o) (Subtype.ext e.symm)⟩

theorem Strong.sequence (h : Strong a.val) (d : Set.Iio o) (f : ℕ → Space o)
    (b : ∀ n, (f n).val.rank ≤ d.val) :
    ∃ r, ∀ n, read r (h.slot n) = f n := by
  classical
  let g := Function.extend h.slot f (fun _ => f 0)
  have m (z) : (g z).val.rank ≤ d.val := by
    by_cases p : ∃ n, h.slot n = z
    · obtain ⟨n,rfl⟩ := p
      rw [show g (h.slot n) = f n from h.slot_inj.extend_apply ..]
      exact b n
    rw [show g z = f 0 from Function.extend_apply' _ _ _ p]
    exact b 0
  let j : Set.Iio o := ⟨succ d.val,ho.succ_lt d.prop⟩
  obtain ⟨r,w⟩ := graph_code ho h.omegaIndex j g
    (fun z _ => rank_lt.mpr ((m z).trans_lt (lt_succ _)))
  exact ⟨r,fun n => (w _ (h.slot_lt n)).trans (h.slot_inj.extend_apply ..)⟩


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.mem_before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.slot_inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.slot_of
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.slot_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.sequence
