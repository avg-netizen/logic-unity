import LogicUnity.CrossRepo.JointPinsRankReindexExtend

/-!
# A faithful action on the whole rank

Composition is computed on finite approximants. Equality on an
initial rank is exactly equality of the corresponding prefix.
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

theorem mem (h : StrictMono f) {x : Space o} (p : objMem x (V (κ n))) :
    objMem (extend z h x) (V (κ (f n))) := by
  rw [←extend_point z h n]
  exact (Horizon.Logical.member (Strong.logical ho (extend_strong z h)) x (V (κ n))).mp p

theorem finite_agreement (h : StrictMono f) (k : StrictMono g) (n : ℕ) :
    (∀ x, objMem x (V (κ n)) → extend z h x = extend z k x) ↔ ∀ i < n, f i = g i := by
  constructor
  · intro t i l
    have e := t _ (level_lt.mpr (kappa_strictMono A z l))
    rw [extend_point,extend_point] at e
    exact (kappa_strictMono A z).injective ((levels o).injective e)
  intro e x m
  exact (extend_at z h (l:=word h n) (fun _ p => match_word h p.le) m).trans
    (extend_at z k (l:=word h n) (fun i p => (match_word h p.le).trans (e i p)) m).symm

theorem faithful (h : StrictMono f) (k : StrictMono g) :
    extend z h = extend z k ↔ f = g := by
  refine ⟨fun e => ?_,by rintro rfl; rfl⟩
  funext i
  exact (finite_agreement z h k (i+1)).mp (fun x _ => congrFun e x) i (Nat.lt_succ_self i)

theorem finite (l : List ℕ) : extend z (strict l) = onRank z l := by
  funext x
  obtain ⟨n,m⟩ := cover z x
  exact extend_at z (strict l) (fun _ _ => rfl) m

theorem identity : extend z (strictMono_id (α:=ℕ)) = id := finite z []

theorem omission (i : ℕ) : extend z (skipAt_mono i) = (D i).val.val := finite z [i]

theorem compose (h : StrictMono f) (k : StrictMono g) :
    extend z (h.comp k) = extend z h ∘ extend z k := by
  funext x
  obtain ⟨n,m⟩ := cover z x
  let u := word h (g n)
  let v := word k n
  have r : ∀ i < n, route (u ++ v) i = (f ∘ g) i := by
    intro i p
    rw [route_append,Function.comp_apply,Function.comp_apply]
    exact (congrArg (route u) (match_word k p.le)).trans (match_word h (k p).le)
  rw [extend_at z _ r m,onRank_append,Function.comp_apply,Function.comp_apply,
    extend_at z h (l:=u) (fun _ p => match_word h p.le) (mem z k m),
    extend_at z k (l:=v) (fun _ p => match_word k p.le) m]

end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.finite_agreement
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.identity
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.omission
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.compose
