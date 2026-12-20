import LogicUnity.CrossRepo.JointPinsWellorderWindowPad

/-!
# The inserted blocks need never lower an old value

Include all the countably many predecessors in each used final
interval. Their images force that interval's endpoint to move
weakly upward.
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

variable {y g : ℕ → Set.Iio o} {r : ℕ → Ordinal.{0}}

theorem Padded.up (h : Padded z y r g) (i : ℕ)
    (e : ∀ a ∈ Set.Ico (base (y i)) (y i), ∃ k, y k = a) : y i ≤ g i := by
  let S := Set.Ico (base (y i)) (y i)
  choose k w using fun a : S => e _ a.prop
  have m (a : S) : g (k a) < g i := by
    have l : y (k a) < y i := (w a).trans_lt a.prop.2
    exact h.strict _ _ l.le (fun v => (l.ne v).elim)
  have b (a : S) : base (y i) ≤ g (k a) := by
    apply le_trans _ (h.floor _)
    rw [w]
    exact (base_remote _).le_base a.prop.1
  by_contra! t
  let f := fun a : S => (⟨g (k a),b a,(m a).trans t⟩ : S)
  have p : StrictMono f := by
    intro a c l
    have u : y (k a) < y (k c) := by rw [w,w]; exact l
    exact h.strict _ _ u.le (fun v => (u.ne v).elim)
  let s : S := ⟨g i,h.floor i,t⟩
  exact (m s).not_ge (p.le_apply (x:=s))

theorem Padded.select (h : Padded z y r g) (f : ℕ → ℕ) :
    Padded z (y ∘ f) (r ∘ f) (g ∘ f) :=
  ⟨fun _ => h.floor _,fun _ => h.below _,fun _ _ => h.strict _ _,fun _ _ _ => h.weak _ _ _⟩

theorem pad_up (y : ℕ → O) (r : ℕ → Ordinal.{0}) :
    ∃ g, Padded z y r g ∧ ∀ i, y i ≤ g i := by
  let S := Set.range y ∪ ⋃ i, Set.Ico (base (y i)) (y i)
  have c : S.Countable := (Set.countable_range y).union
    (Set.countable_iUnion fun i => (base_spec (y i)).2)
  obtain ⟨q,w⟩ := c.exists_eq_range ⟨y 0,.inl (Set.mem_range_self 0)⟩
  let p := fun n => if (Nat.unpair n).1 = 0 then y (Nat.unpair n).2 else q (Nat.unpair n).2
  let s := fun n => r (Nat.unpair n).2
  have a : p ∘ Nat.pair 0 = y := by funext i; simp [p]
  have b : s ∘ Nat.pair 0 = r := by funext i; simp [s]
  obtain ⟨g,h⟩ := pad z p s
  have v := h.select z (Nat.pair 0)
  rw [a,b] at v
  refine ⟨_,v,?_⟩
  intro i
  rw [←a]
  apply h.up
  intro x l
  have k : p (Nat.pair 0 i) = y i := congrFun a i
  rw [k] at l
  have u : x ∈ S := .inr (Set.mem_iUnion.mpr ⟨i,l⟩)
  rw [w] at u
  obtain ⟨j',rfl⟩ := u
  exact ⟨Nat.pair 1 j',by simp [p]⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Padded.up
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.pad_up
