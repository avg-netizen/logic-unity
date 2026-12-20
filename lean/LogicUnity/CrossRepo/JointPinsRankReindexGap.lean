import LogicUnity.CrossRepo.JointPinsRankReindexPrograms
import LogicUnity.CrossRepo.JointPinsRankReindexApply

/-!
# Every later gap forces an image strictly between consecutive points

At k moved by g, truncate g at k and f at g(k). The application of
these finite approximants agrees with the real one below κ at f(k+1).
At that boundary its exact value is κ at f(g(k))+1.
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

theorem prune (h : StrictMono f) (u : f ≠ id) (l : StrictMono g) (v : g ≠ id)
    (t : k < g k) (p : g k < f (g k)) :
    EqualBelow (κ (f (k+1))) ((A).app (arrow z h u) (arrow z l v))
      ((A).app (arrow z (initial_mono h (g k)) (initial_ne h p))
        (arrow z (initial_mono l k) (initial_ne l t))) := by
  let h' := initial_mono h (g k)
  let l' := initial_mono l k
  have a := apply_through z h u l v l' (initial_ne l t) (n:=k+1)
    (fun i q => (initial_on l (Nat.le_of_lt_succ q)).symm)
  by_cases e : remainder f (g k) = id
  · have d : f = initial f (g k) := (factor h (g k)).trans (by rw [e,Function.comp_id])
    have w := (arrow_eq z h u h' (initial_ne h p)).mpr d
    rw [←w]
    exact a
  have q (i) (m : i < initial g k (k+1)) : remainder f (g k) i = i := by
    rw [initial_after _ _ (Nat.le_succ _)] at m
    exact remainder_on h (by omega)
  have d := removal z h u h' (initial_ne h p) (remainder_mono h _) e l' (initial_ne l t)
    (factor h _) (n:=k+1) q
  rw [initial_on h (show k+1 ≤ g k from t)] at d
  exact fun x w => (a _ w).trans (d _ w)

theorem hit (h : StrictMono f) (u : f ≠ id) (l : StrictMono g) (v : g ≠ id) (j : ℕ) :
    (A).act ((A).app (arrow z h u) (arrow z l v)) (κ (f j)) = κ (f (g j)) := by
  rw [←arrow_act z h u j,(A).act_app,arrow_act,arrow_act]

theorem gap (h : StrictMono f) (u : f ≠ id) (l : StrictMono g) (v : g ≠ id)
    (t : k < g k) (e : f k + 1 < f (k+1)) :
    let a := (A).app (arrow z h u) (arrow z l v)
    ∀ j, f k < j → j < f (k+1) →
      κ (f (g k)) < (A).act a (κ j) ∧ (A).act a (κ j) < κ (f (g k)+1) := by
  have b : k ≤ f k := h.le_apply
  have p : g k < f (g k) := RealizeRestriction.rise h (show k+1 < f (k+1) by omega) t
  intro a j m r
  refine ⟨(hit z h u l v k).symm.trans_lt ((A).act_strictMono a (kappa_strictMono A z m)),?_⟩
  have w := hit z (initial_mono h (g k)) (initial_ne h p) (initial_mono l k) (initial_ne l t) (k+1)
  have s : initial g k (k+1) = g k + 1 := by
    rw [initial_after _ _ (Nat.le_succ _)]
    omega
  have d : initial f (g k) (g k + 1) = f (g k) + 1 := by
    rw [initial_after _ _ (Nat.le_succ _)]
    omega
  rw [initial_on h (show k+1 ≤ g k from t),s,d] at w
  have i := kappa_strictMono A z r
  exact ((prune z h u l v t p).act i).trans_lt (((A).act_strictMono _ i).trans_eq w)


end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.prune
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.hit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.gap
