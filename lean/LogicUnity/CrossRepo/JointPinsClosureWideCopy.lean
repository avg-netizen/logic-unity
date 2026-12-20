import LogicUnity.CrossRepo.JointPinsClosureMappedSuffix

/-!
# Copies whose tests extend beyond the common endpoint

Only the final pair can cross from the lower interval past
the common endpoint without a proper movement there. The
original region supplies a fixed finite test for that case.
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



variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ} {r : Ω}

structure WideCopy (z q d b t c a : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop where
  copy : PosCopy a d F f
  start : d ∈ F
  base : z ∈ F
  old : q ∈ F
  cut : b ∈ F
  raised : b ≤ f b
  src : ∀ w ∈ F, w < c
  out : ∃ A, Exterior q t c A ∧ A ⊆ F

def WideRestore (z q d b t c a : Ω) :=
  ∀ F f, WideCopy z q d b t c a F f → f d = d → PosCopy a b F (restoreThrough b f)

variable {δ : Ω}

theorem WideCopy.bounded (P : WideCopy (o) q d b t δ a F f)
    (U : TowerBoundary q d t δ) (m : r ∈ F) (k : r ≤ t) : f r ≤ t := by
  rcases lt_or_ge r q with h|h
  · exact (P.copy.fix _ m (h.trans U.limit.1)).le.trans k
  exact U.base.top.2 (U.base.restart.map_reach P.copy P.old
    (P.copy.fix _ P.old U.limit.1) m h k)

theorem WideCopy.last (P : WideCopy (o) q d b t δ a F f)
    (U : TowerBoundary q d t δ) (l : d ≤ b) (u : b ≤ t) (L : PrefixLevel d b)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (low : ∀ i < n, y i < d) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have W := P.copy.keep _ _ _ e m
  have J (z) (p : z ∈ F) (h : z < d) : f z = restoreThrough b f z :=
    (P.copy.fix _ p h).trans (show restoreThrough b f z = z from if_pos (h.le.trans l)).symm
  have V (z) (h : b < z) : f z = restoreThrough b f z :=
    (show restoreThrough b f z = f z from if_neg h.not_ge).symm
  have G (t : f (x n) = restoreThrough b f (x n)) :
      E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
    refine W.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    exacts [t,J _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (low _ j)),V _ k,
      J _ (m _ j.le).2 (low _ j)]
  rcases lt_or_ge (x n) d with r|r
  · exact G (J _ (m _ le_rfl).1 r)
  rcases lt_or_ge b (x n) with x'|x'
  · exact G (V _ x')
  have H := P.raised.trans_lt (P.copy.mono _ P.cut _ (m _ le_rfl).2 k)
  have A : At n x y (x n) (f (y n)) := by
    rcases le_or_gt (y n) t with y'|y'
    · have R := (U.limit.reach hreg U.lt.le).2.lower
        (l.trans H.le) (P.bounded hreg U (m _ le_rfl).2 y')
      rcases Nat.eq_zero_or_pos n with rfl|p
      · have A : Reach (x 0) (y 0) :=
          e.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
        have t := r.eq_or_lt.resolve_right fun l => k.not_ge (L.blocks (A.param l) x')
        refine E.congr R ?_ ?_ <;> intro i j <;> interval_cases i <;> simp [t]
      have D := (U.limit.reach hreg U.lt.le).2.lower (l.trans k.le) y'
      have J' := carried e D p r low (f:=restoreThrough b f)
        (r.trans_eq (show restoreThrough b f (x n) = x n from if_pos x').symm)
        ((image_shape e.shape (restore_order P.copy.mono P.cut P.raised) m).le _ le_rfl)
        (show Reach d (restoreThrough b f (y n)) from by rw [← V _ k]; exact R)
      refine J'.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
      · simp [resetAt,restoreThrough,x',r.not_gt]
      · simp [resetAt,j.ne,(e.shape.le _ j.le).trans_lt (low _ j)]
      · simp [resetAt,restoreThrough,k.not_ge,(l.trans k.le).not_gt]
      simp [resetAt,j.ne,low _ j]
    obtain ⟨A,J',Z⟩ := P.out
    have T := J'.2 _ _ _ e (P.src _ (m _ le_rfl).2) (U.limit.1.trans_le r) (x'.trans u) y'
    have Q : PosCopy a q F f := ⟨P.copy.mono,
      fun _ i h => P.copy.fix _ i (h.trans U.limit.1),P.copy.bound,P.copy.keep⟩
    exact T.2.2 _ _ _ Z m Q P.old (P.copy.fix _ P.old U.limit.1) (x'.trans H.le)
  refine E.congr A ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp [restoreThrough,x']
  · simp [restoreThrough,j.ne,((e.shape.le _ j.le).trans (low _ j).le).trans l]
  · simp [restoreThrough,k.not_ge]
  simp [restoreThrough,j.ne,(low _ j).le.trans l]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.WideCopy.last
