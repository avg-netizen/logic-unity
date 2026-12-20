import LogicUnity.CrossRepo.JointPinsWellorderWindowCut

/-!
# One countable closure synchronizes all the cuts

Close the ceilings under all inverse actions. Taking its supremum
below each gap gives compatible lower endpoints even when the
gaps themselves run cofinally through the rank.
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


noncomputable def margin (T : Set O) (d : O) :=
  wellFounded_lt.min {a | ∀ t ∈ T, t < d → t ≤ a} ⟨d,fun _ _ l => l.le⟩

local notation "ceil" => upper z
local notation "back" => inverse z
variable {T : Set (Set.Iio o)}
local notation "low" => margin T

theorem margin_le (v : ∀ t ∈ T, t < d → t ≤ a) : low d ≤ a :=
  wellFounded_lt.min_le (show a ∈ {b | ∀ t ∈ T, t < d → t ≤ b} from v)

theorem le_margin (m : a ∈ T) (v : a < d) : a ≤ low d :=
  (show ∀ t ∈ T, t < d → t ≤ low d from wellFounded_lt.min_mem
    {b | ∀ t ∈ T, t < d → t ≤ b} _) _ m v

theorem margin_lt (h : Gap z p d) (c : T.Countable) : low d < d := by
  obtain ⟨a,u⟩ := (seed_below z h.top).witness z
  let S := insert a (T ∩ Set.Iio d)
  have k : S.Countable := (c.mono Set.inter_subset_left).insert _
  obtain ⟨s,m⟩ := k.exists_eq_range (Set.insert_nonempty ..)
  have w (i) : s i < d := by
    have r : s i ∈ S := m.symm ▸ Set.mem_range_self i
    rcases r with t|t
    · exact t ▸ u
    exact t.2
  obtain ⟨e,l,f⟩ := h.big z s w
  refine lt_of_le_of_lt (margin_le ?_) l
  intro t v b
  have r : t ∈ S := .inr ⟨v,b⟩
  rw [m] at r
  obtain ⟨i,rfl⟩ := r
  exact (f i).le

structure Closed (x : ℕ → O) (T : Set O) : Prop where
  small : T.Countable
  contains : ∀ i, ceil (x i) ∈ T
  backstep : ∀ k, ∀ a ∈ T, back k a ∈ T

theorem close (x : ℕ → O) : ∃ T, Closed z x T := by
  let S : RootCover.SmallSet O := ⟨Set.range ((ceil) ∘ x),Set.countable_range _⟩
  let T := Solvable.close (back) S
  exact ⟨T.val,T.prop,fun i => Solvable.inside (Set.mem_range_self i),
    fun k _ => Solvable.more k⟩

theorem Closed.reach (h : Closed z x T) {i : ℕ} (m : back k (ceil (x i)) < d) :
    ceil (x i) ≤ (U) k (low d) :=
  (le_inverse z _ _).trans (((A).act_strictMono (D k)).monotone
    (le_margin (h.backstep k _ (h.contains i)) m))

theorem Closed.next (h : Closed z x T) (c : ExactCut z d (some k) b) :
    low b ≤ (U) k (low d) := by
  apply margin_le
  intro t v l
  obtain ⟨a,m,u⟩ := (c.image z).2 t l
  exact (le_inverse z k t).trans (((A).act_strictMono (D k)).monotone
    (le_margin (h.backstep k _ v) ((inverse_le z u).trans_lt m)))

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.margin_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.close
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Closed.reach
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Closed.next
