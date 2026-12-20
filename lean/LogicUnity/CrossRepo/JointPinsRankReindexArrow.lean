import LogicUnity.CrossRepo.JointPinsRankReindexLaws

/-!
# Exact first movement on an arbitrary reindexing

The identity is the only index map giving a trivial embedding.
The first displaced index determines the critical point, including
the fixed objects throughout the rank below it.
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

theorem moves (h : StrictMono f) : MovesObject (elementary z h) ↔ f ≠ id := by
  constructor
  · rintro ⟨x,m⟩ rfl
    exact m (congrFun (identity z) x)
  intro v
  by_contra t
  apply v
  apply (faithful z h strictMono_id).mp
  rw [identity]
  exact funext (fun x => Classical.byContradiction (fun m => t ⟨x,m⟩))

noncomputable def arrow (h : StrictMono f) (v : f ≠ id) : (A).A :=
  generator ho (elementary z h) ((moves z h).mpr v)

theorem arrow_act (h : StrictMono f) (v : f ≠ id) (n : ℕ) :
    (A).act (arrow z h v) (κ n) = κ (f n) :=
  (levels o).injective ((point_index (arrow z h v).val _).trans (extend_point z h n))

theorem arrow_fixes (h : StrictMono f) (v : f ≠ id) (w : ∀ i < n, f i = i)
    {x : Space o} (m : objMem x (V (κ n))) : (arrow z h v).val.val x = x :=
  extend_at z h (l:=[]) (fun i t => (w i t).symm) m

theorem arrow_crit (h : StrictMono f) (v : f ≠ id) (w : ∀ i < n, f i = i)
    (l : n < f n) : (A).crit (arrow z h v) = κ n := by
  let a := arrow z h v
  rcases lt_trichotomy ((A).crit a) (κ n) with r|r|r
  · exact (Strong.change (a:=a.val) a.prop (arrow_fixes z h v w (level_lt.mpr r))).elim
  · exact r
  have p : (A).act (arrow z h v) (κ n) = κ n := (A).crit_fix _ _ r
  rw [arrow_act] at p
  exact ((kappa_strictMono A z l).ne' p).elim

theorem first (h : StrictMono f) (v : f ≠ id) :
    ∃ n, (∀ i < n, f i = i) ∧ n < f n ∧ (A).crit (arrow z h v) = κ n := by
  classical
  have e : ∃ i, i < f i := by
    by_contra! t
    exact v (funext (fun i => (t i).antisymm h.le_apply))
  have p : ∀ i < Nat.find e, f i = i := fun i q =>
    (not_lt.mp (Nat.find_min e q)).antisymm h.le_apply
  exact ⟨_,p,Nat.find_spec e,arrow_crit z h v p (Nat.find_spec e)⟩

theorem arrow_agree (h : StrictMono f) (u : f ≠ id) (k : StrictMono g) (v : g ≠ id) (n : ℕ) :
    EqualBelow (κ n) (arrow z h u) (arrow z k v) ↔ ∀ i < n, f i = g i :=
  finite_agreement z h k n

theorem arrow_comp (h : StrictMono f) (u : f ≠ id) (k : StrictMono g) (v : g ≠ id)
    (w : f ∘ g ≠ id) :
    (C).comp (arrow z h u) (arrow z k v) = arrow z (h.comp k) w :=
  Subtype.ext (Subtype.ext (compose z h k).symm)


end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.arrow_act
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.arrow_fixes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.arrow_crit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.arrow_agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.arrow_comp
