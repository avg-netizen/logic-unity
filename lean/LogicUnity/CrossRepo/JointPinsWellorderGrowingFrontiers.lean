import LogicUnity.CrossRepo.JointPinsWellorderCofinalWindow

/-!
# Cofinal ascent of excluded constants across successive shifts

A fixed threshold cannot recur arbitrarily late. Successive minima
of tails can be chosen strictly increasing, with the previous
cofinal list shorter than the next critical point.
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


variable {δ : ℕ → Ordinal.{u+1}}

def TailMinimum (δ : ℕ → Ordinal.{u+1}) (i : ℕ) :=
  ∀ k ≥ i, δ i ≤ δ k

theorem next_tail (δ : ℕ → Ordinal.{u+1}) (n : ℕ) :
    ∃ k ≥ n, TailMinimum δ k := by
  let S := {α | ∃ k ≥ n, δ k = α}
  have t : S.Nonempty := ⟨_,n,le_rfl,rfl⟩
  obtain ⟨k,v,m⟩ := wellFounded_lt.min_mem S t
  refine ⟨k,v,?_⟩
  intro i l
  rw [m]
  exact wellFounded_lt.min_le (show δ i ∈ S from ⟨i,v.trans l,rfl⟩)

theorem growing (w : ∀ n, Frontier (D n) (δ n)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ StrictMono (δ ∘ g) ∧
      (∀ n, TailMinimum δ (g n)) ∧
      ∀ n, ∃ d : O, Reaches (δ (g n)) d ∧ d < κ (g (n+1)) := by
  let S := {i | TailMinimum δ i}
  obtain ⟨i,_,q⟩ := next_tail δ 0
  have t (a : S) : ∃ b : S, a.val < b.val ∧ δ a.val < δ b.val ∧
      ∃ d : O, Reaches (δ a.val) d ∧ d < κ b.val := by
    obtain ⟨d,m⟩ := (w a.val).window _
    obtain ⟨n,l⟩ := orbit_cofinal z d
    obtain ⟨k,u,h⟩ := next_tail δ (max (a.val+1) n)
    have r : a.val < k := (le_max_left ..).trans u
    have v := l.trans_le ((kappa_strictMono A z).monotone ((le_max_right ..).trans u))
    refine ⟨⟨k,h⟩,r,lt_of_le_of_ne (a.prop k r.le) ?_,d,m,v⟩
    intro e
    have b : (A).crit (D k) ≤ d := (w k).length _ (e ▸ m)
    rw [crit_uWord] at b
    exact v.not_ge b
  choose f v using t
  let g := fun n => Nat.rec (motive:=fun _ => S) ⟨i,q⟩ (fun _ => f) n
  exact ⟨fun n => (g n).val,strictMono_nat_of_lt_succ (fun n => (v (g n)).1),
    strictMono_nat_of_lt_succ (fun n => (v (g n)).2.1),fun n => (g n).prop,
    fun n => (v (g n)).2.2⟩

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.next_tail
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.growing
