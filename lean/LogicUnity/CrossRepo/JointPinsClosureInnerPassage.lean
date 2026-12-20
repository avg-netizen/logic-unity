import LogicUnity.CrossRepo.JointPinsClosureInnerRoof
import LogicUnity.CrossRepo.JointPinsClosureInteriorFailure

/-!
# Passage with a test using only the strict interior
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}

theorem CappedBand.inner_cap (D : CappedBand hreg q d a p c t δ b r u w)
    (T : InnerSteps a w) :
    ∃ v, Age a w v ∧ CappedEnd hreg q d a p c t δ b r u w v ∧ InnerSteps a v := by
  obtain ⟨v,A,V,G,Q,L⟩ := D.roof hreg
  have J := T.transport A
  exact ⟨v,A,⟨D,A.le,V,G,Q,L,J.short hreg,J.no_over hreg L⟩,J⟩

theorem ProperBand.level_pass (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages LevelActions q d t δ)
    (N : ¬Passable LevelActions d t δ) :
    ∃ b r u w v, CappedEnd hreg q d a p c t δ b r u w v ∧
      c = t ∧ Passage d a v t δ ∧ LevelActions a w ∧ Age a w v ∧
      InnerSteps a v ∧ ¬LevelActions a v := by
  obtain ⟨b,r,u,w,D⟩ := B.capped_band hreg U M J K N
    (fun _ F _ _ _ M l => (F _ _ _ M l).elim)
    (fun _ => B.level_greatest hreg U K M)
  have T := B.level_before_mover hreg U K M D.layer D.next ⟨_,D.motion⟩ D.low D.step
  obtain ⟨v,A,Y,H⟩ := D.inner_cap hreg T.steps
  have R := Y.total hreg
  exact ⟨_,_,_,_,_,Y,R.1,R.2,T,A,H,fun L => N ⟨_,_,R.2,.inr L⟩⟩

include hreg in
theorem level_exception (T : LevelActions a w) (A : Age a w v) (L : PrefixLevel a v)
    (N : ¬LevelActions a v) :
    ∃ s x y, w < s ∧ Motion a s x y ∧ y ⋖ s ∧ s ⋖ v ∧ Age a s v ∧
      ∀ t b c, Motion a t b c → t < s → PrefixLevel a t := by
  classical
  unfold LevelActions at N
  push Not at N
  obtain ⟨s,x,y,M,h,W⟩ := N
  have k := h.lt_of_ne (fun e => W (e.symm ▸ L))
  have g := lt_of_not_ge (fun l => W (T _ _ _ M l))
  have Z (t b c j) (D : Motion a t b c) (p : w < t) (m : t < j) (l : j < v) :
      False := by
    have U := age_part hreg A p.le m.le l.le
    let F : Finset Ω := {a,b,c,t,j}
    obtain ⟨f,H⟩ := A.respond F (by
      intro u i
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at i
      rcases i with rfl|rfl|rfl|rfl|rfl
      exacts [U.lo.trans (m.trans l),D.1.trans (D.hi.trans (m.trans l)),
        D.hi.trans (m.trans l),m.trans l,l])
    have Q : PosCopy w a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
    have X : a ∈ F := by simp [F]
    have Y : t ∈ F := by simp [F]
    have J : j ∈ F := by simp [F]
    have G := D.map Q X (by simp [F]) (by simp [F]) Y
    have R := U.map Q X Y J
    have E : f a = a := H.pin 0 (by decide) X
    rw [E] at G R
    exact (Q.mono _ Y _ J m).not_ge ((T _ _ _ G (Q.bound _ Y).le).blocks R le_rfl)
  refine ⟨s,x,y,g,M,(T.steps.transport A).immediate hreg M (M.hi.trans k),
    ⟨k,fun _ i j => Z _ _ _ _ M g i j⟩,age_part hreg A g.le k.le le_rfl,?_⟩
  intro t b c D l
  exact T _ _ _ D (le_of_not_gt fun p => Z _ _ _ _ D p l k)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.CappedBand.inner_cap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.level_pass
#print axioms LogicUnity.CrossRepo.JointPinsClosure.level_exception
