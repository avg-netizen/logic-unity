import LogicUnity.CrossRepo.JointPinsWellorderCorePlaced

/-!
# All insertions preserve the scheduled inequalities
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


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}

local notation "large" => Seed z (κ 0)
variable {χ τ : Set.Iio o → Set.Iio o}
variable {T : Finset (Set.Iio o) → Set.Iio o → Prop}

variable {Q : (Set.Iio o → Set.Iio o) → Finset (Set.Iio o) → Set.Iio o → Prop}
variable {y : ℕ → Set.Iio o}

local notation "row" => lowerRow z y χ


theorem Earlier.insert (h : Earlier d F) (l : a < d) : Earlier d (insert a F) := by
  intro b t
  rcases Finset.mem_insert.mp t with rfl|t
  · exact l
  exact h _ t

theorem Scheduled.shift (h : Scheduled z L y χ) (t : Earlier (c₀) F) (k i : ℕ) :
    row F ((stepAt) (F.card+k) i) ≤ (U) k (row F i) := by
  induction F using Finset.induction_on_max generalizing k with
  | empty => rw [lower_empty,lower_empty,Finset.card_empty,Nat.zero_add]; exact h.action k i
  | insert a F w ih =>
    have u : Earlier a F := w
    have r := t.sub (Finset.subset_insert a F)
    have l := t _ (Finset.mem_insert_self ..)
    have p := h.test _ l F u
    rw [lower_insert z _ _ u,lower_insert z _ _ u,Finset.card_insert_of_notMem u.fresh,
      Nat.add_right_comm F.card 1 k,Nat.add_assoc]
    have m := h.inside_row z r i
    exact (p.le z (pool_row z _ _ (Finset.Subset.refl _) _) (h.inside_row z r _)
      (pool_act z _ _ (Finset.Subset.refl _) _ _) (m.action z _) (ih r (k+1))).trans_eq
        (p.shift _ (pool_row z _ _ (Finset.Subset.refl _) _) m _)

theorem Scheduled.end_slot (h : Scheduled z L y χ) (t : Earlier d F) (v : d < c₀) (i : ℕ) :
    row (insert d F) ((stepAt) (Limit.pos F d) i) ≤ row F i := by
  have e : Limit.pos F d = F.card := by rw [Limit.pos,Finset.filter_true_of_mem t]
  rw [lower_insert z _ _ t,e,← Nat.add_zero F.card]
  have p := h.test _ v F t
  have r := t.first v.le
  have m := h.inside_row z r i
  exact (p.le z (pool_row z _ _ (Finset.Subset.refl _) _) (h.inside_row z r _)
    (pool_act z _ _ (Finset.Subset.refl _) _ _) (m.action z _) (h.shift z r 0 i)).trans_eq
      (p.absorb _ (pool_row z _ _ (Finset.Subset.refl _) _) m)

theorem Scheduled.splice (h : Scheduled z L y χ) (t : Earlier (c₀) F) (v : d < c₀)
    (u : d ∉ F) (i : ℕ) :
    row (insert d F) ((stepAt) (Limit.pos F d) i) ≤ row F i := by
  induction F using Finset.induction_on_max with
  | empty => exact h.end_slot z (fun _ e => (Finset.notMem_empty _ e).elim) v i
  | insert a F w ih =>
    have p : Earlier a F := w
    rcases lt_or_ge a d with l|l
    · exact h.end_slot z ((p.first l.le).insert l) v i
    have b : d < a := l.lt_of_ne (fun e => u (e.symm ▸ Finset.mem_insert_self ..))
    have m := p.insert b
    have l' := t _ (Finset.mem_insert_self ..)
    have r := t.sub (Finset.subset_insert a F)
    erw [Limit.pos_left (F:=F) l,Finset.insert_comm,lower_insert z _ _ m,lower_insert z _ _ p]
    exact (h.test _ l' _ m).le z (pool_row z _ _ (Finset.Subset.refl _) _)
      (h.inside_row z (r.insert v) _) (pool_row z _ _ (Finset.subset_insert ..) _)
      (h.inside_row z r _) (ih r (fun e => u (Finset.mem_insert_of_mem e)))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scheduled.shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scheduled.end_slot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scheduled.splice
