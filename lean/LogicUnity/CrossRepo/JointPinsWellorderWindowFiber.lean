import LogicUnity.CrossRepo.JointPinsWellorderWindowHighTest

/-!
# Countable final intervals of ordinals

The first point leaving a countable interval changes only across
an uncountable interval. This permits inserting countable blocks
without crossing any endpoint with no countable final interval.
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


local notation "ceil" => upper z
local notation "back" => inverse z
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

def Remote (b : O) := ∀ a < b, ¬(Set.Ico a b).Countable

theorem Gap_remote (h : Gap z p d) : Remote d := by
  intro a t w
  obtain ⟨s,u⟩ := w.exists_eq_range ⟨a,le_rfl,t⟩
  have b (i) : s i < d := (show s i ∈ Set.Ico a d from u.symm ▸ Set.mem_range_self i).2
  obtain ⟨q,m,l⟩ := h.big z s b
  have v : q ∈ Set.Ico a d :=
    ⟨(show s 0 ∈ Set.Ico a d from u.symm ▸ Set.mem_range_self _).1.trans (l 0).le,m⟩
  obtain ⟨i,rfl⟩ := u ▸ v
  exact (l i).false

theorem short_end (a : O) : {b | b ≤ a ∧ (Set.Ico b a).Countable}.Nonempty :=
  ⟨a,le_rfl,by simp⟩

noncomputable def base (a : O) := wellFounded_lt.min _ (short_end a)

theorem base_spec (a : O) : base a ≤ a ∧ (Set.Ico (base a) a).Countable :=
  wellFounded_lt.min_mem _ (short_end a)

theorem base_le (h : a ≤ b) (c : (Set.Ico a b).Countable) : base b ≤ a :=
  wellFounded_lt.min_le (show a ∈ {v | v ≤ b ∧ (Set.Ico v b).Countable} from ⟨h,c⟩)

theorem base_remote (b : O) : Remote (base b) := by
  intro a t m
  apply t.not_ge
  apply base_le (t.le.trans (base_spec _).1)
  refine (m.union (base_spec b).2).mono ?_
  rintro c ⟨u,v⟩
  rcases lt_or_ge c (base b) with l|l
  · exact .inl ⟨u,l⟩
  exact .inr ⟨l,v⟩

theorem Remote.le_base (h : Remote d) (l : d ≤ a) : d ≤ base a := by
  by_contra! t
  exact h _ t ((base_spec _).2.mono (Set.Ico_subset_Ico le_rfl l))

theorem base_mono : Monotone (base (o:=o)) :=
  fun _ _ h => (base_remote _).le_base ((base_spec _).1.trans h)

theorem Remote.fixed (h : Remote d) : base d = d :=
  (base_spec _).1.antisymm (h.le_base le_rfl)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Gap_remote
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.base_remote
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Remote.le_base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.base_mono
