import LogicUnity.CrossRepo.JointPinsClosureTwoCross

/-!
# Positive preservation while restoring both successors

Above the second successor, changed proper coordinates admit
a fixing response by the lower induction hypothesis. Below it
we use terminal shortening, inside or outside common reach.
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


variable {F A : Finset Ω} {f : Ω → Ω}

theorem TwoSteps.keep (L : TwoSteps q d p b t S) (J : Exterior q t S A)
    (s : A ⊆ F) (Q : q ∈ F) (K : TwoCopy d b t a F f) (I : ThroughBand b t a)
    (e : E n x y) (v : y n < S) (m : On F n x y) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have W := K.copy.keep _ _ _ e m
  have D := (L.band hreg).le
  rcases le_or_gt (y n) b with l|l
  · have Y (i) (j : i ≤ n) : y i ≤ b := by
      rcases j.eq_or_lt with rfl|j
      exacts [l,(e.shape.right _ _ j le_rfl).le.trans l]
    exact e.congr (fun _ j => (show restoreThrough b f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough b f _ = _ from if_pos (Y _ j)).symm)
  rcases lt_or_ge b (x n) with k|k
  · refine K.above I e m k ?_
    intro i j u
    apply L.hold hreg e v l j
    rcases u with ⟨g,h⟩|⟨g,h⟩
    · exact (L.band hreg).lower (le_of_not_gt fun r => g (K.copy.fix _ (m _ j.le).1 r)) h
    exact (L.long hreg).pass hreg e j
      ((L.band hreg).lower (le_of_not_gt fun r => g (K.copy.fix _ (m _ j.le).2 r)) h)
  rcases le_or_gt d (x n) with r|r
  · have U : At n x y (x n) (f (y n)) ∧ ∀ i < n, y i < d := by
      rcases le_or_gt (y n) t with g|g
      · exact ⟨L.inner hreg e m K r k l g,L.low hreg e r k l g⟩
      obtain ⟨_,Y,B⟩ := J.2 _ _ _ e v (L.limit.1.trans_le r)
        (k.trans (L.bound hreg).le) g
      have H : PosCopy a q F f :=
        ⟨K.copy.mono,fun _ z h => K.copy.fix _ z (h.trans L.limit.1),K.copy.bound,K.copy.keep⟩
      have u := (k.trans K.raised).trans (K.copy.mono _ K.high _ (m _ le_rfl).2 l).le
      exact ⟨B _ _ _ s m H Q (K.copy.fix _ Q L.limit.1) u,fun _ j => (Y _ j).trans L.limit.1⟩
    obtain ⟨N,Y⟩ := U
    refine E.congr N ?_ ?_ <;> intro i u <;> rcases u.eq_or_lt with rfl|u
    · simp [restoreThrough,k]
    · simp [restoreThrough,u.ne,(e.shape.le _ u.le).trans ((Y _ u).le.trans D)]
    · simp [restoreThrough,l.not_ge]
    simp [restoreThrough,u.ne,(Y _ u).le.trans D]
  have X (i) (u : i ≤ n) : x i < d := by
    rcases u.eq_or_lt with rfl|u
    exacts [r,(e.shape.left _ _ u le_rfl).trans r]
  refine W.congr ?_ ?_
  · intro i u
    exact (K.copy.fix _ (m _ u).1 (X _ u)).trans
      (show restoreThrough b f (x i) = x i from if_pos ((X _ u).le.trans D)).symm
  intro i u
  by_cases w : y i ≤ b
  · have j' := u.lt_of_ne fun h => l.not_ge (h ▸ w)
    have z : y i < d := lt_of_not_ge fun h =>
      (X _ u).not_ge ((L.long hreg).pass hreg e j' ((L.band hreg).lower h w)).le
    exact (K.copy.fix _ (m _ u).2 z).trans (show restoreThrough b f (y i) = y i from if_pos w).symm
  exact (show restoreThrough b f (y i) = f (y i) from if_neg w).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TwoSteps.keep
