import LogicUnity.CrossRepo.JointPinsShiftChart

/-!
# A single sample for all strictly moving rows

Every strictly forward increasing match is the restriction of
a shift of a sublist. The shift starts at the first domain point
so the mandatory parameter bound in E.restrict stays unchanged.
The sample positions do not depend on that match.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}


structure MovingChart (m : ℕ) (x : ℕ → Ω) : Prop where
  inc : ∀ i j, i < j → j ≤ m → x i < x j
  row : ∀ (n : ℕ) (I J : ℕ → ℕ),
    (∀ i j, i < j → j ≤ n → I i < I j) →
    (∀ i j, i < j → j ≤ n → J i < J j) →
    (∀ i ≤ n, I i < J i) → J n ≤ m → E n (x ∘ I) (x ∘ J)

theorem ShiftChart.sample (h : ShiftChart (m * 2^m) x) :
    MovingChart m (fun i => x (i * 2^m)) := by
  have p : 0 < 2^m := Nat.pow_pos (by decide)
  refine ⟨fun _ _ r s => h.inc _ _ (Nat.mul_lt_mul_of_pos_right r p)
    (Nat.mul_le_mul_right _ s),?_⟩
  intro n I J u w r b
  have sI : StrictMono (fun i : Fin (n+1) => I i.val) :=
    fun i j t => u _ _ t (Nat.le_of_lt_succ j.isLt)
  have sJ : StrictMono (fun i : Fin (n+1) => J i.val) :=
    fun i j t => w _ _ t (Nat.le_of_lt_succ j.isLt)
  obtain ⟨v,s,vinc,sinc,layout,hit⟩ :=
    unit_stride sI sJ (fun i => r _ (Nat.le_of_lt_succ i.isLt)) (m:=m) b
  let o' := v (I 0)
  have base (i) (t : i ≤ n) : o' ≤ v (I i) := by
    rcases (Nat.zero_le i).eq_or_lt with e|e
    · subst i; exact le_rfl
    exact (vinc (u _ _ e t)).le
  have hi (i) (t : i ≤ n) : v (J i) = v (I i) + 2^m :=
    hit ⟨i,Nat.lt_succ_of_le t⟩
  let φ (i) := v (I i) - o'
  let s' (i) := s (i + o')
  have left (i) (t : i ≤ n) : s' (φ i) = I i * 2^m := by
    unfold s' φ
    rw [Nat.sub_add_cancel (base i t),layout]
  have right (i) (t : i ≤ n) : s' (φ i + 2^m) = J i * 2^m := by
    unfold s' φ
    have e := base i t
    rw [show v (I i) - o' + 2^m + o' = v (J i) by rw [hi i t]; omega,layout]
  have z := h.row (φ n) (2^m) s' p (fun _ _ l => sinc (Nat.add_lt_add_right l _))
    (by rw [right n le_rfl]; exact Nat.mul_le_mul_right _ b)
  have l : ∀ i j, i < j → j ≤ n → φ i < φ j := by
    intro i j a t
    have := base i (a.trans_le t).le
    have := vinc (u i j a t)
    unfold φ
    omega
  exact (z.restrict l (Nat.sub_self _) le_rfl).congr
    (fun i t => congrArg x (left _ t)) (fun i t => congrArg x (right _ t))

include u in
theorem moving_below (e : Enough (qiTests Ω) a) (m : ℕ) :
    ∃ x : ℕ → Ω, MovingChart m x ∧ ∀ i ≤ m, x i < a := by
  obtain ⟨y,h,b⟩ := charts_below u e (m * 2^m)
  exact ⟨_,h.sample,fun _ t => b _ (Nat.mul_le_mul_right _ t)⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.ShiftChart.sample
#print axioms LogicUnity.CrossRepo.JointPinsRoom.moving_below
