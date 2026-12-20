import LogicUnity.CrossRepo.JointPinsClosureBandStart

/-!
# Terminal transport at the first two positions in the new interval

Above the successor, all proper pairs at or below the successor
are fixed. When the source terminal remains there, the proper
inputs must all lie below the new start or even below the old one.
This gives two possible applications of terminal transport.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg



variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {δ : Ω}

theorem ProperBand.touch (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (v : y n < δ) (k : p < y n) (j : i < n) (g : d ≤ x i)
    (l : x i ≤ p) (h : y i ≤ c) :
    x i = y i ∧ FixThrough d n x y := by
  rcases lt_or_ge (x i) a with z|z
  · exact B.first.hold hreg e (B.step.lt.trans k).le v j g z
      (B.mark hreg U e k v j (g.trans (e.shape.le _ j.le)) h)
  exact B.through_step hreg U e v k j z l h

theorem restore_terminal (e : E n x y) (h : d ≤ x n) (u : x n ≤ p) (w : p < y n)
    (l : ∀ i < n, y i < d) (R : Reach d (y n)) (Q : Reach d (f (y n)))
    (v : p < f (y n)) (N : d < x n → ¬Reach (x n) (y n)) :
    E n (restoreThrough p f ∘ x) (restoreThrough p f ∘ y) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl|j
  · have A : Reach (x 0) (y 0) :=
      e.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
    have z := h.eq_or_lt.resolve_right fun g => N g A
    refine E.congr Q ?_ ?_ <;> intro i j <;> interval_cases i
    · exact z.trans (show restoreThrough p f (x 0) = x 0 from if_pos u).symm
    exact (show restoreThrough p f (y 0) = f (y 0) from if_neg w.not_ge).symm
  have X : restoreThrough p f (x n) = x n := if_pos u
  have Y : restoreThrough p f (y n) = f (y n) := if_neg w.not_ge
  have J := carried e R j h l (f:=restoreThrough p f)
    (h.trans_eq X.symm) (X.le.trans ((u.trans v.le).trans_eq Y.symm)) (by rw [Y]; exact Q)
  have H : resetAt d (restoreThrough p f) = restoreThrough p f := by
    funext z
    by_cases k : z < d
    · simp [resetAt,restoreThrough,k,((k.le.trans h).trans u)]
    simp [resetAt,k]
  rwa [H] at J

theorem ProperBand.last (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (k : p < y n) (v : y n ≤ c) (u : x n ≤ p)
    (l : d ≤ x n) (s : p < f (y n)) (r : f (y n) ≤ c) :
    E n (restoreThrough p f ∘ x) (restoreThrough p f ∘ y) := by
  have t' := v.trans B.high
  have V := t'.trans_lt U.base.bound
  have h (i) (j : i < n) := (e.shape.right _ _ j le_rfl).le.trans v
  rcases lt_or_ge (x n) a with x'|x'
  · obtain ⟨b,g,z,C'⟩ := B.first.below _ x'
    have L (i) (j : i < n) : y i < d := by
      by_contra! A
      have X := U.limit.floor e V j A ((h _ j).trans B.high)
      have Y := e.shape.left _ _ j le_rfl
      have T := (B.touch hreg U e V k j X (Y.le.trans u) (h _ j)).2
      exact (z.trans (B.step.lt.trans k)).not_ge
        (C'.level.blocks (T.age e (X.trans_lt Y)) g.le)
    have R := (U.limit.reach hreg U.lt.le).2
    have w := B.first.lt.trans B.step.lt
    exact restore_terminal e l u k L (R.lower (w.trans k).le t')
      (R.lower (w.trans s).le (r.trans B.high)) s
      (fun h R => (z.trans (B.step.lt.trans k)).not_ge (C'.level.blocks (R.param h) g.le))
  have L (i) (j : i < n) : y i < a := by
    by_contra! A
    have X := B.floor hreg U e k V j A (h _ j)
    have Y := e.shape.left _ _ j le_rfl
    have T := (B.touch hreg U e V k j (B.first.lt.le.trans X) (Y.le.trans u) (h _ j)).2
    have J := B.promote hreg U e V k j X (h _ j) T
    exact k.not_ge (((PrefixLevel.base a).next B.step).blocks (J.age e (X.trans_lt Y)) u)
  exact restore_terminal e x' u k L (Reach.lower B.top.1 (B.step.lt.trans k).le v)
    (Reach.lower B.top.1 (B.step.lt.trans s).le r) s
    (fun h R => k.not_ge (((PrefixLevel.base a).next B.step).blocks (R.param h) u))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.touch
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.last
