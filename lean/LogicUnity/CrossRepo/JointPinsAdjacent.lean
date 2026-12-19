import LogicUnity.CrossRepo.JointPinsMovingCut

/-!
# Generators for a finite full E chart

At index i move just the head from i+1 to i and fix the entire
remaining tail through m. The last generator is width zero.
Only m rows are needed, one at each index below m.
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


def nextHead (x : ℕ → Ω) (i : ℕ) (J : ℕ → ℕ) : ℕ → Ω :=
  fun j => if j = 0 then x i else x (J j)

structure Adjacent (m : ℕ) (x : ℕ → Ω) : Prop where
  inc : ∀ i j, i < j → j ≤ m → x i < x j
  step : ∀ i < m, E (m-(i+1)) (nextHead x i (fun j => i+1+j))
      (fun j => x (i+1+j))

variable {I J : ℕ → ℕ}

theorem Adjacent.head_step (h : Adjacent m x) (l : i < m)
    (v : ∀ j, 0 < j → j ≤ n → i+1 < J j ∧ J j ≤ m)
    (w : ∀ j k, j < k → k ≤ n → J j < J k) :
    E n (nextHead x i J) (nextHead x (i+1) J) := by
  let φ (j) := if j = 0 then 0 else J j - (i+1)
  have eq (j) (z : 0 < j) (r : j ≤ n) : 0 < φ j ∧ i+1+φ j = J j := by
    have := v _ z r
    unfold φ
    rw [if_neg z.ne']
    omega
  have inc : ∀ j k, j < k → k ≤ n → φ j < φ k := by
    intro j k s t
    have a := eq k (by omega) t
    rcases Nat.eq_zero_or_pos j with rfl|p
    · exact a.1
    have := eq j p (s.trans_le t).le
    have := w j k s t
    omega
  have last : φ n ≤ m-(i+1) := by
    rcases Nat.eq_zero_or_pos n with rfl|p
    · exact Nat.zero_le _
    have := eq n p le_rfl
    have := v n p le_rfl
    omega
  refine ((h.step i l).restrict inc (by simp [φ]) last).congr ?_ ?_ <;>
    intro j r
  · rcases Nat.eq_zero_or_pos j with rfl|p
    · rfl
    have := eq j p r
    simp [nextHead,p.ne',this.1.ne',this.2]
  rcases Nat.eq_zero_or_pos j with rfl|p
  · rfl
  simp [nextHead,p.ne',(eq j p r).2]

theorem Adjacent.head (h : Adjacent m x)
    (w : ∀ i j, i < j → j ≤ n → J i < J j) (b : J n ≤ m)
    (a : i ≤ J 0) :
    E n (nextHead x i J) (x ∘ J) := by
  have t (j) (l : j ≤ n) : J j ≤ m :=
    l.eq_or_lt.elim (fun v => (congrArg J v).le.trans b) fun v => (w _ _ v le_rfl).le.trans b
  induction a using Nat.decreasingInduction with
  | self =>
    have z : E n (x ∘ J) (x ∘ J) := E.refl fun i j p q => h.inc _ _ (w i j p q) (t _ q)
    exact z.congr (fun i _ => by cases i <;> rfl) (by simp)
  | of_succ i l ih =>
    have g := t 0 (Nat.zero_le _)
    apply E.comp _ ih
    exact h.head_step (l.trans_le g)
      (fun j s k => ⟨(show i+1 ≤ J 0 from l).trans_lt (w 0 j s k),t _ k⟩) w

theorem Adjacent.row (h : Adjacent m x)
    (u : ∀ i j, i < j → j ≤ n → I i < I j)
    (w : ∀ i j, i < j → j ≤ n → J i < J j)
    (r : ∀ i ≤ n, I i ≤ J i) (b : J n ≤ m) : E n (x ∘ I) (x ∘ J) := by
  induction n generalizing I J with
  | zero =>
    refine (h.head w b (r _ le_rfl)).congr ?_ (fun _ _ => rfl)
    intro i z
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    have d := ih (I:=fun i => I (i+1)) (J:=fun i => J (i+1))
      (fun i j a t => u _ _ (Nat.succ_lt_succ a) (Nat.succ_le_succ t))
      (fun i j a t => w _ _ (Nat.succ_lt_succ a) (Nat.succ_le_succ t))
      (fun i t => r _ (Nat.succ_le_succ t)) b
    have j : J 1 ≤ m := by
      by_cases l : 1 = n+1
      · exact (congrArg J l).le.trans b
      exact (w 1 _ (by omega) le_rfl).le.trans b
    have g := d.param (h.inc (I 0) (I 1) (u _ _ (by decide) (by omega))
      ((r _ (by omega)).trans j))
    exact (g.congr (fun i _ => by cases i <;> rfl)
      (fun i _ => by cases i <;> rfl) : E (n+1) (x ∘ I) (nextHead x (I 0) J)).comp
      (h.head w b (r _ (Nat.zero_le _)))


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Adjacent.head_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Adjacent.head
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Adjacent.row
