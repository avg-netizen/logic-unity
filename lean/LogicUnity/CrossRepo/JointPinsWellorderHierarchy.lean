import LogicUnity.CrossRepo.JointPinsWellorderApplication
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Ranked structure on the von Neumann hierarchy

The levels are the actual sets Vᵢ and membership is the ordinary
membership relation. Bounded graph codes are sets of ordered pairs.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order

universe u

namespace Hierarchy

abbrev Space (o : Ordinal.{u}) := ↥(V_ o)

variable {o : Ordinal.{u}}

noncomputable def levels (o : Ordinal.{u}) : Set.Iio o ↪ Space o where
  toFun i := ⟨V_ i.val,vonNeumann_mem_of_lt i.prop⟩
  inj' := fun _ _ e => Subtype.ext (vonNeumann_injective (congrArg Subtype.val e))

def Eval (a x y : Space o) : Prop := pair x.val y.val ∈ a.val

noncomputable def read (a x : Space o) : Space o := by
  classical
  exact if t : ∃! y, Eval a x y then t.choose else x

theorem read_eq {a x y : Space o} (t : Eval a x y) (h : ∀ z, Eval a x z → z = y) :
    read a x = y := by
  have d : ∃! z, Eval a x z := ⟨y,t,h⟩
  rw [read,dif_pos d]
  exact h d.choose d.choose_spec.1

theorem pair_bound {x y : ZFSet.{u}} {r : Ordinal.{u}}
    (hx : x.rank ≤ r) (hy : y.rank ≤ r) : (pair x y).rank ≤ succ (succ r) := by
  rw [pair,rank_pair,rank_singleton,rank_pair]
  exact max_le (succ_le_succ (succ_le_succ hx))
    (succ_le_succ (max_le (succ_le_succ hx) (succ_le_succ hy)))

theorem graph_code (ho : IsSuccPrelimit o) (i j : Set.Iio o) (f : Space o → Space o)
    (h : ∀ x, x.val ∈ (levels o i).val → (f x).val ∈ (levels o j).val) :
    ∃ a, ∀ x, x.val ∈ (levels o i).val → read a x = f x := by
  let X := {x : Space o // x.val ∈ (levels o i).val}
  let a := ZFSet.range (fun x : X => pair x.val.val (f x.val).val)
  let r := max i.val j.val
  have hr : r < o := max_lt i.prop j.prop
  have b : a.rank ≤ succ (succ (succ r)) := by
    apply rank_le_iff.mpr
    intro y hy
    obtain ⟨x,rfl⟩ := mem_range.mp hy
    have u : x.val.val.rank < i.val := mem_vonNeumann.mp x.prop
    have v : (f x.val).val.rank < j.val := mem_vonNeumann.mp (h x.val x.prop)
    exact (pair_bound (u.le.trans (le_max_left ..))
      (v.le.trans (le_max_right ..))).trans_lt (lt_succ _)
  have t : a ∈ V_ o :=
    mem_vonNeumann.mpr (b.trans_lt (ho.succ_lt (ho.succ_lt (ho.succ_lt hr))))
  refine ⟨⟨a,t⟩,fun x hx => read_eq (mem_range.mpr ⟨⟨x,hx⟩,rfl⟩) ?_⟩
  intro y hy
  obtain ⟨z,w⟩ := mem_range.mp hy
  have e : z.val = x := Subtype.ext (pair_inj.mp w).1
  exact Subtype.ext ((pair_inj.mp w).2.symm.trans (congrArg (fun q => (f q).val) e))

noncomputable def horizon (ho : IsSuccPrelimit o) : Horizon (Set.Iio o) (Space o) where
  point := levels o
  inside x y := x.val ∈ y.val
  eval := read
  ordinal _ _ := vonNeumann_mem_vonNeumann_iff
  increasing h _ hx := vonNeumann_subset_of_le h hx
  exhaustive x := ⟨⟨succ x.val.rank,ho.succ_lt (mem_vonNeumann.mp x.prop)⟩,
    mem_vonNeumann_succ _⟩
  graphs := graph_code ho

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.graph_code
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.horizon
