import LogicUnity.CrossRepo.JointPinsClosureTwoKeep

/-!
# Restart after the first limiting start

Every row under stage one with a proper input in common reach
at or above the second successor admits responses fixing the
entire prefix through that successor.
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


theorem TwoSteps.through (L : TwoSteps q d p b t S) : ThroughBand b t S := by
  classical
  obtain ⟨A,J⟩ := L.base.out
  suffices main : ∀ r ≤ S, ThroughBand b t r from main _ le_rfl
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro h n x y e w i j l v F low
    have z := w.trans_le h
    have s := l.trans_lt (e.shape.right _ _ j le_rfl)
    have p' := L.two.lt.trans s
    have d' := L.one.lt.trans p'
    have q' := L.limit.1.trans d'
    let B := insert b (insert p (insert d (insert q (A ∪ F))))
    have D : d ∈ B := by simp [B]
    have P : p ∈ B := by simp [B]
    have H : b ∈ B := by simp [B]
    have Q : q ∈ B := by simp [B]
    have U : A ⊆ B := fun _ m => by simp [B,m]
    have M : F ⊆ B := fun _ m => by simp [B,m]
    obtain ⟨f,V,K⟩ := L.prepare hreg e z j l v D P H (by
      intro u m
      simp only [B,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|rfl|rfl|rfl|m|m
      exacts [s,p',d',q',(J.1 _ m).trans_lt q',low _ m])
    have I := restore_order V.mono H K.raised
    refine ⟨restoreThrough b f,⟨fun _ l _ h => I _ (M l) _ (M h),?_,?_,?_,?_⟩,?_⟩
    · intro u m k
      by_cases a : u ≤ b
      · exact if_pos a
      exact (show restoreThrough b f u = f u from if_neg a).trans (V.fix _ (M m) k)
    · intro r m k
      by_cases a : y r ≤ b
      · rw [show restoreThrough b f (y r) = y r from if_pos a]
        rcases lt_or_ge (y r) d with Y|Y
        · exact (K.copy.fix _ (M k) Y).symm.trans (V.pin _ m (M k))
        have j' := m.lt_of_ne (fun l => (lt_irrefl _) (low _ (l ▸ k : y n ∈ F)))
        exact (L.hold hreg e z s j' ((L.long hreg).pass hreg e j'
          ((L.band hreg).lower Y a))).symm
      exact (show restoreThrough b f (y r) = f (y r) from if_neg a).trans (V.pin _ m (M k))
    · intro u m
      by_cases a : u ≤ b
      · exact (show restoreThrough b f u = u from if_pos a).trans_lt
          ((a.trans K.raised).trans_lt (V.bound _ H))
      exact (show restoreThrough b f u = f u from if_neg a).trans_lt (V.bound _ (M m))
    · intro m X Y e' mem
      have W : On B m X Y := fun _ j => ⟨M (mem _ j).1,M (mem _ j).2⟩
      have u := (e.shape.le _ le_rfl).trans_lt w
      exact L.keep hreg J U Q K (ih _ u (u.le.trans h)) e'
        ((low _ (mem _ le_rfl).2).trans z) W
    exact fun _ _ l => if_pos l

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TwoSteps.through
