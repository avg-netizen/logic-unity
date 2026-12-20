import LogicUnity.CrossRepo.JointPinsRankReindexArrow

/-!
# A finite initial part and a remainder fixing the given indices

Truncate at r by translating the rest of the source. The original
map factors through that translation by a map which fixes every
index up to and including r.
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

def initial (f : ℕ → ℕ) (r i : ℕ) :=
  if i < r then f i else i + (f r - r)

def remainder (f : ℕ → ℕ) (r i : ℕ) :=
  if i < r then i else f i - (f r - r)

theorem initial_on (h : StrictMono f) (t : i ≤ n) : initial f n i = f i := by
  have p : n ≤ f n := h.le_apply
  rw [initial]
  split
  · rfl
  have : i = n := by omega
  subst i
  omega

theorem initial_after (f : ℕ → ℕ) (n : ℕ) (t : n ≤ i) :
    initial f n i = i + (f n - n) := if_neg t.not_gt

theorem initial_mono (h : StrictMono f) (n : ℕ) : StrictMono (initial f n) := by
  intro i j r
  by_cases p : j ≤ n
  · rw [initial_on h (r.le.trans p),initial_on h p]; exact h r
  rw [initial_after f n (le_of_not_ge p)]
  by_cases v : i ≤ n
  · have t := h.monotone v
    rw [initial_on h v]
    omega
  rw [initial_after f n (le_of_not_ge v)]
  omega

theorem initial_ne (h : StrictMono f) (t : n < f n) : initial f n ≠ id := by
  intro e
  exact t.ne ((congrFun e n).symm.trans (initial_on h le_rfl))

theorem remainder_on (h : StrictMono f) (t : i ≤ n) : remainder f n i = i := by
  have p : n ≤ f n := h.le_apply
  rw [remainder]
  split
  · rfl
  have : i = n := by omega
  subst i
  omega

theorem remainder_mono (h : StrictMono f) (n : ℕ) : StrictMono (remainder f n) := by
  intro i j r
  by_cases p : j ≤ n
  · rw [remainder_on h (r.le.trans p),remainder_on h p]; exact r
  have a : n < j := lt_of_not_ge p
  have b := h a
  have d : n ≤ f n := h.le_apply
  rw [remainder, remainder, if_neg a.not_gt]
  have := h r
  split <;> omega

theorem factor (h : StrictMono f) (n : ℕ) :
    f = initial f n ∘ remainder f n := by
  funext i
  rw [Function.comp_apply]
  by_cases t : i ≤ n
  · rw [remainder_on h t,initial_on h t]
  have l : n < remainder f n i :=
    (remainder_on h (le_refl n)).symm.trans_lt (remainder_mono h n (lt_of_not_ge t))
  rw [initial_after f n l.le,remainder,if_neg (lt_of_not_ge t).not_gt]
  have := h (lt_of_not_ge t)
  omega

end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.initial_on
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.initial_after
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.initial_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.initial_ne
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.remainder_on
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.remainder_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.factor
