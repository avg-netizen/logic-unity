import LogicUnity.CrossRepo.JointPinsWellorderSeedOrder

/-!
# Every late seed must lie in a genuine image gap

For monotone terms, the first point where the term reaches the
common cut is the least upper preimage of the seed. Below it the
values are cofinal in the common cut.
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
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
variable {p : Set.Iio o} {x : ℕ → Set.Iio o}
variable {r : ℕ → Set.Iio o → Ordinal.{u+1}} {δ : Ordinal.{u+1}}

structure Gap (p d : O) : Prop where
  top : p < (j) d
  bot : ∀ a < d, (j) a < p

theorem Gap.unique (h : Gap z p d) (k : Gap z p b) : d = b :=
  le_antisymm (le_of_not_gt fun l => (h.bot _ l).not_ge k.top.le)
    (le_of_not_gt fun l => (k.bot _ l).not_ge h.top.le)

theorem Gap.below (h : Gap z p d) : d ≤ p := by
  by_contra! l
  exact (h.bot p l).not_ge (Horizon.index_strict z.val).le_apply

theorem Gap.high (h : Gap z p d) : κ 0 ≤ d := by
  by_contra! l
  have e : (j) d = d := (A).crit_fix z d l
  exact (h.top.trans_eq e).not_ge (h.below z)

theorem Gap.big (h : Gap z p d) (s : ℕ → O) (m : ∀ n, s n < d) :
    ∃ a < d, ∀ n, s n < a := by
  by_contra! u
  have w : Seed z p (fun a => ∃ n, a ≤ s n) := (seed_below z h.top).mono z (fun _ l => u _ l)
  obtain ⟨n,v⟩ := Seed.pick z (fun n a => a ≤ s n) w
  obtain ⟨_,t,k⟩ := (v.both z (seed_above z (h.bot _ (m n)))).witness z
  exact k.not_ge t

structure Crosses (f : O → Ordinal.{u+1}) (p d : O) (δ : Ordinal.{u+1}) : Prop where
  gap : Gap z p d
  small : ∀ a < d, f a < δ
  cofinal : ∀ γ < δ, ∃ a < d, γ < f a
  upper : δ ≤ f d

variable {n N : ℕ}

theorem Plateau.gap (h : Plateau z r x δ N) (m : N ≤ n) (u : Monotone (r n)) :
    ∃ d, Crosses z (r n) (x n) d δ := by
  let S := {d | x n ≤ (j) d}
  have v : S.Nonempty := ⟨x n,(Horizon.index_strict z.val).le_apply⟩
  let d := wellFounded_lt.min S v
  have t : x n ≤ (j) d := wellFounded_lt.min_mem S v
  have e := h.force z n d t u
  have w : Gap z (x n) d := by
    constructor
    · refine t.lt_of_ne ?_
      intro l
      obtain ⟨a,b,k⟩ := ((h.below n m).both z (seed_exact z l)).witness z
      exact (k ▸ b : r n d < δ).not_ge e
    exact fun a l => lt_of_not_ge fun b =>
      l.not_ge (wellFounded_lt.min_le (show a ∈ S from b))
  refine ⟨d,w,?_,?_,e⟩
  · intro a l
    obtain ⟨_,b,k⟩ := ((h.below n m).both z (seed_above z (w.bot _ l))).witness z
    exact (u k.le).trans_lt b
  intro γ l
  exact ((seed_below z w.top).both z (h.above _ l n)).witness z


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Gap.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Gap.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Gap.big
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Plateau.gap
