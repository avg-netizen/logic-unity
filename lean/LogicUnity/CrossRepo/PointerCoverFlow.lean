import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Ordered products and ordinal iteration for elimination of live cuts
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section
abbrev K := Ordinal.{0}

variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000

/-- Concatenation preserves suprema of nonempty limit families in the right argument.
No continuity in the left argument is assumed. -/
class Flow (X : Type 1) [PartialOrder X] where
  e : X
  cat : X → X → X
  bot : ∀ x, e ≤ x
  start : ∀ x, cat e x = x
  finish : ∀ x, cat x e = x
  assoc : ∀ x y z, cat (cat x y) z = cat x (cat y z)
  mono : ∀ {x y u v}, x ≤ y → u ≤ v → cat x u ≤ cat y v
  lim : ∀ {a : K}, Order.IsSuccLimit a → (∀ i : K, i < a → X) → X
  lim_le : ∀ {a : K} (l : Order.IsSuccLimit a) f y, lim l f ≤ y ↔ ∀ i h, f i h ≤ y
  cont : ∀ {a : K} (l : Order.IsSuccLimit a) f x,
    cat x (lim l f) = lim l (fun i h => cat x (f i h))

open Flow
variable [Flow X] {x y z : X}

theorem first (x y : X) : x ≤ cat x y := (finish x).symm.le.trans (mono le_rfl (bot _))
theorem last (x y : X) : y ≤ cat x y := (start y).symm.le.trans (mono (bot _) le_rfl)

def rep (x : X) (a : K) : X :=
  Ordinal.limitRecOn a e (fun _ r => cat r x) (fun _ l f => lim l f)

@[simp] theorem rep_zero (x : X) : rep x 0 = e := by simp [rep]
theorem rep_succ (x : X) (a : K) : rep x (a+1) = cat (rep x a) x := by simp [rep]
theorem rep_lim (x : X) (l : Order.IsSuccLimit α) :
    rep x α = lim l (fun i _ => rep x i) := by
  unfold rep
  rw [Ordinal.limitRecOn_limit _ _ _ _ l]

theorem rep_le (l : Order.IsSuccLimit α) : rep x α ≤ z ↔ ∀ i < α, rep x i ≤ z := by
  rw [rep_lim x l,lim_le]

@[simp] theorem rep_one (x : X) : rep x 1 = x := by
  simpa only [zero_add,rep_zero,start] using rep_succ x 0

theorem left (u : x ≤ y) (a : K) : rep x a ≤ rep y a := by
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih => rw [rep_succ,rep_succ];exact mono ih u
  | limit a l ih =>
    exact (rep_le l).mpr fun i h => (ih i h).trans ((rep_le l).mp le_rfl i h)

theorem right (x : X) : Monotone (rep x) := by
  intro a b h
  induction b using Ordinal.limitRecOn generalizing a with
  | zero => obtain rfl := le_bot_iff.mp h;exact le_rfl
  | add_one b ih =>
    rcases h.eq_or_lt with rfl|l
    · exact le_rfl
    exact (ih (Order.lt_succ_iff.mp l)).trans (by rw [rep_succ];exact first ..)
  | limit b l ih =>
    rcases h.eq_or_lt with rfl|u
    · exact le_rfl
    exact (rep_le l).mp le_rfl _ u

theorem single (x : X) (p : 0 < α) : x ≤ rep x α :=
  (rep_one x).symm.le.trans (right x (by simpa using Order.succ_le_iff.mpr p))

instance ordFlow : Flow K where
  e := 0
  cat := (· + ·)
  bot := fun _ => zero_le
  start := zero_add
  finish := add_zero
  assoc := add_assoc
  mono := fun h k => add_le_add h k
  lim := fun {a} _ f => by
    letI := small_Iio a
    exact ⨆ i : Set.Iio a, f i i.property
  lim_le := by
    intro a l f y
    letI := small_Iio a
    exact ⟨fun h i hi => (Ordinal.le_iSup _ (⟨i,hi⟩ : Set.Iio a)).trans h,
      fun h => Ordinal.iSup_le fun i : Set.Iio a => h _ _⟩
  cont := by
    intro a l f x
    letI := small_Iio a
    letI : Nonempty (Set.Iio a) := ⟨⟨0,l.bot_lt⟩⟩
    exact Ordinal.add_iSup ..

#print axioms rep_le
#print axioms right
#print axioms ordFlow

end
end LogicUnity.CrossRepo.PointerCover.Stack
