import LogicUnity.CrossRepo.JointPinsWellorderCompression

/-!
# The cofinality of an excluded constant is visible below the rank

The first unsafe term alone supplies a cofinal list on a bounded
initial segment. Every such list has length at least the critical
point.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Cardinal Terms
variable {δ α : Ordinal.{u+1}} {x : Terms.Term o}
variable {d : Set.Iio o}

def Reaches (δ : Ordinal.{u+1}) (d : O) :=
  ∃ f : O → Ordinal.{u+1}, (∀ i < d, f i < δ) ∧ ∀ β < δ, ∃ i < d, β < f i

theorem Frontier.above (t : Frontier z δ) (s : Starts z x) (l : α < δ) :
    Seed z x.arg (fun a => α < x.val a) := by
  rcases seed_either z x.arg (fun a => α < x.val a) with k|k
  · exact k
  have h := ((t _).mpr l).succ z
  exact (h x s (k.mono z fun _ u => lt_succ_iff.mpr (le_of_not_gt u))).elim

theorem Frontier.window (t : Frontier z δ) : ∃ d : O, Reaches δ d := by
  have m : ¬ Safe z δ := fun h => ((t _).mp h).false
  unfold Safe at m
  push Not at m
  obtain ⟨x,s,h⟩ := m
  obtain ⟨n,v⟩ := orbit_cofinal z x.arg
  let f := fun i => if x.val i < δ then x.val i else 0
  have b : Seed z x.arg (fun a => a < κ n) :=
    seed_bound z (Horizon.index_strict z.val).le_apply (fun _ l => l.trans_lt v)
  refine ⟨κ n,f,?_,?_⟩
  · intro i _
    dsimp only [f]
    split
    · assumption
    exact zero_le.trans_lt (t.between z).1
  intro β l
  obtain ⟨a,⟨u,r⟩,e⟩ := ((b.both z h).both z (t.above z s l)).witness z
  exact ⟨a,u,e.trans_eq (if_pos r).symm⟩

theorem Frontier.length (t : Frontier z δ) (u : Reaches δ d) : κ 0 ≤ d := by
  by_contra! l
  obtain ⟨f,m,w⟩ := u
  let g := fun i : Set.Iio d => f i.val
  obtain ⟨a,s,r⟩ := w _ (t.sup z l g (fun i => m _ i.prop))
  exact r.not_ge (Ordinal.le_iSup g ⟨a,s⟩)

theorem Frontier.later (t : Frontier z δ) : ∃ n, ∀ m ≥ n, ¬ Frontier (D m) δ := by
  obtain ⟨d,h⟩ := t.window z
  obtain ⟨n,l⟩ := orbit_cofinal z d
  refine ⟨n,fun m v w => ?_⟩
  have r : (A).crit (D m) ≤ d := w.length _ h
  rw [crit_uWord] at r
  exact l.not_ge (((kappa_strictMono A z).monotone v).trans r)

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.window
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.length
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.later
