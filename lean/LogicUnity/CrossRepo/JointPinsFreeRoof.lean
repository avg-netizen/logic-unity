import LogicUnity.CrossRepo.JointPinsMovingChart

/-!
# Fixed initial parameters and an arbitrary last pair

Space chart points one further position apart. First raise the right roof
so it moves strictly. Weakening puts the original roof back, including
when the two roofs coincide. Initial fixed pairs are inserted afterwards.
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


def NoReturn {α : Type*} [LT α] (n : ℕ) (x y : ℕ → α) :=
  ∀ i j, i < j → j < n → x i < y i → x j < y j

variable {I J : ℕ → ℕ}

theorem MovingChart.roof (h : MovingChart (2*m+1) x)
    (u : ∀ i j, i < j → j ≤ n → I i < I j)
    (w : ∀ i j, i < j → j ≤ n → J i < J j)
    (r : ∀ i < n, I i < J i) (e : I n ≤ J n) (b : J n ≤ m) :
    E n (fun i => x (2*I i)) (fun i => x (2*J i)) := by
  let K (i) := if i = n then 2*J i + 1 else 2*J i
  have top : K n = 2*J n + 1 := if_pos rfl
  have pr (i) (l : i < n) : K i = 2*J i := if_neg l.ne
  have z := h.row n (fun i => 2*I i) K
    (fun i j t v => Nat.mul_lt_mul_of_pos_left (u i j t v) (by decide)) (by
      intro i j t v
      have := w i j t v
      rw [pr _ (t.trans_le v)]
      unfold K
      split <;> omega) (by
        intro i v
        rcases v.eq_or_lt with rfl|l
        · rw [top]; omega
        rw [pr _ l]
        have := r _ l
        omega) (by rw [top]; omega)
  have t : x (2*I n) ≤ x (2*J n) := e.eq_or_lt.elim
    (fun l => by rw [l]) fun l => (h.inc _ _ (by omega) (by omega)).le
  have q : x (2*J n) ≤ (x ∘ K) n := by
    rw [Function.comp_apply,top]
    exact (h.inc _ _ (by omega) (by omega)).le
  have y := z.weaken le_rfl t q (by
    intro i v
    rw [Function.comp_apply,pr i v]
    have := w i n v le_rfl
    exact h.inc _ _ (by omega) (by omega)) (.inr rfl)
  refine y.congr (by
    intro i v
    rcases v.eq_or_lt with rfl|l
    · rw [Function.update_self]; rfl
    rw [Function.update_of_ne l.ne]; rfl) ?_
  intro i v
  rcases v.eq_or_lt with rfl|l
  · rw [Function.update_self]
  rw [Function.update_of_ne l.ne,Function.comp_apply,pr _ l]

theorem MovingChart.allow (h : MovingChart (2*m+1) x)
    (u : ∀ i j, i < j → j ≤ n → I i < I j)
    (w : ∀ i j, i < j → j ≤ n → J i < J j)
    (e : ∀ i ≤ n, I i ≤ J i) (r : NoReturn n I J) (b : J n ≤ m) :
    E n (fun i => x (2*I i)) (fun i => x (2*J i)) := by
  induction n generalizing I J with
  | zero => exact h.roof u w (by omega) (e _ le_rfl) b
  | succ n ih =>
    rcases (e 0 (Nat.zero_le _)).eq_or_lt with eq|l
    · have z := ih (I:=fun i => I (i+1)) (J:=fun i => J (i+1))
        (fun i j t v => u _ _ (Nat.succ_lt_succ t) (Nat.succ_le_succ v))
        (fun i j t v => w _ _ (Nat.succ_lt_succ t) (Nat.succ_le_succ v))
        (fun i v => e _ (Nat.succ_le_succ v))
        (fun i j t v => r _ _ (Nat.succ_lt_succ t) (Nat.succ_lt_succ v)) b
      have s := u 0 1 (by decide) (by omega)
      have d := e 1 (by omega)
      have g : J 1 ≤ J (n+1) := by
        by_cases v : 1 = n+1
        · exact (congrArg J v).le
        exact (w 1 _ (by omega) le_rfl).le
      have c := z.param (p:=x (2*I 0)) (h.inc _ (2*I 1) (by omega) (by omega))
      refine c.congr (fun i t => ?_) (fun i t => ?_)
      · cases i <;> rfl
      cases i
      · simp [cons,eq]
      rfl
    exact h.roof u w (fun i t =>
      (Nat.zero_le i).eq_or_lt.elim (by rintro rfl; exact l)
        (fun a => r 0 i a t l)) (e _ le_rfl) b


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.MovingChart.roof
#print axioms LogicUnity.CrossRepo.JointPinsRoom.MovingChart.allow
