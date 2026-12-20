import LogicUnity.CrossRepo.JointPinsRankNames

/-!
# A bounded graph for the compressed order

For all inputs u,v representing a level below the given cut's order
bound, tabulate the smaller ordinal label at the ordered pair (u,v).
The graph itself is an object of the critical level.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a b : (horizon ho).Arrow}
variable {i j d g : Set.Iio o} {x y c : Space o}

theorem piece_code (u : i < g) (v : j < g) (m : IsSuccPrelimit g.val)
    {ι : Type (u+1)} [Small.{u} ι] (s t : ι → Space o)
    (l : ∀ a, objMem (s a) (levels o i)) (r : ∀ a, objMem (t a) (levels o j))
    (k : ∀ a b, s a = s b → t a = t b) :
    ∃ c, objMem c (levels o g) ∧ ∀ a, read c (s a) = t a := by
  let A := ZFSet.range (fun a => pair (s a).val (t a).val)
  let p := max i.val j.val
  have b : p < g.val := max_lt u v
  have z : A.rank ≤ succ (succ (succ p)) := by
    refine rank_le_iff.mpr fun y hy => ?_
    obtain ⟨a,rfl⟩ := mem_range.mp hy
    exact (pair_bound ((rank_lt.mp (l a)).le.trans (le_max_left ..))
      ((rank_lt.mp (r a)).le.trans (le_max_right ..))).trans_lt (lt_succ _)
  have e : A.rank < g.val := z.trans_lt (m.succ_lt (m.succ_lt (m.succ_lt b)))
  refine ⟨⟨A,mem_vonNeumann.mpr (e.trans g.prop)⟩,rank_lt.mpr e,?_⟩
  intro a
  apply read_eq (mem_range.mpr ⟨a,rfl⟩)
  intro y hy
  obtain ⟨b,w⟩ := mem_range.mp hy
  have d := k b a (Subtype.ext (pair_inj.mp w).1)
  exact Subtype.ext ((pair_inj.mp w).2.symm.trans (congrArg Subtype.val d))

structure Sample (d : Set.Iio o) (f : Space o → Space o) where
  arg : Cut d
  val : Cut d
  idx : Set.Iio o
  isLevel : read (f arg.val) val.val = levels o idx

variable {f : Space o → Space o}

def Sample.name (p : Sample d f) : ReprSet d f :=
  ⟨p.idx,p.arg.val,p.val.val,p.arg.prop,p.val.prop,p.isLevel⟩

noncomputable def Sample.input (ho : IsSuccPrelimit o) (p : Sample d f) :=
  couple ho p.arg.val p.val.val

theorem Sample.agree (ho : IsSuccPrelimit o) (p q : Sample d f)
    (w : p.input ho = q.input ho) : p.name = q.name := by
  obtain ⟨s,t⟩ := pair_inj_code ho w
  apply Subtype.ext
  change p.idx = q.idx
  apply (levels o).injective
  rw [←p.isLevel,←q.isLevel,s,t]

theorem Sample.small (d : Set.Iio o) (f : Space o → Space o) : Small.{u} (Sample d f) := by
  apply small_of_injective (f:=fun p : Sample d f => (p.arg.val,p.val.val))
  rintro ⟨x,y,i,t⟩ ⟨x',y',j,t'⟩ e
  obtain ⟨r,s⟩ := Prod.mk.inj e
  have : x = x' := Subtype.ext r
  subst x'
  have : y = y' := Subtype.ext s
  subst y'
  have : i = j := (levels o).injective (t.symm.trans t')
  subst j
  rfl

theorem Strong.small_code (h : Strong a.val) (u : d < firstMove a) (f : Space o → Space o) :
    ∃ (j : Set.Iio o) (r : ReprSet d f → Set.Iio o) (c : Space o),
      j < firstMove a ∧ StrictMono r ∧ (∀ t, r t < j) ∧
      objMem c (levels o (firstMove a)) ∧
      ∀ p : Sample d f, read c (p.input ho) = levels o (r p.name) := by
  letI := Sample.small d f
  obtain ⟨j,r,l,m,z⟩ := h.compress u f
  obtain ⟨i,v,b⟩ := room u h.prelimit
  obtain ⟨c,e,w⟩ := piece_code b l h.prelimit (Sample.input ho)
    (fun p : Sample d f => levels o (r p.name))
    (fun p => pair_mem ho p.arg.prop p.val.prop v) (fun p => level_lt.mpr (z p.name))
    (fun p q s => congrArg (fun t => levels o (r t)) (p.agree ho q s))
  exact ⟨j,r,c,l,m,z,e,w⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.piece_code
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Sample.agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.small_code
