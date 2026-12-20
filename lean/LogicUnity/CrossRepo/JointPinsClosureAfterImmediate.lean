import LogicUnity.CrossRepo.JointPinsClosureAfterSteps

/-!
# An extended motion gives arbitrarily many interior steps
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
open JointPinsFiniteGapRigidity
variable {j k l : Ω}

theorem long_steps (M : Motion a u b c) (V : ∃ t j k, Motion a t j k ∧ Age a t c)
    (n : ℕ) : ∃ t j k, Motion a t j k ∧ Age a t c ∧ Span n t c := by
  classical
  induction n with
  | zero =>
    obtain ⟨t,j,k,N,A⟩ := V
    exact ⟨_,_,_,N,A,A.le⟩
  | succ n ih =>
    obtain ⟨t,j,k,N,A,S'⟩ := ih
    obtain ⟨L,W,T⟩ := S'.support
    let F : Finset Ω := {a,j,k,t,c} ∪ L
    have g := A.le.trans_lt M.hi
    obtain ⟨f,H⟩ := M.2.respond F (by
      intro z m
      simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl)|m
      exacts [A.lo.trans g,N.1.trans (N.hi.trans g),N.hi.trans g,g,M.hi,
        (W _ m).trans_lt M.hi])
    have Q : PosCopy u a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
    have X : a ∈ F := by simp [F]
    have Y : t ∈ F := by simp [F]
    have Z : c ∈ F := by simp [F]
    have P := N.map Q X (by simp [F]) (by simp [F]) Y
    have R := A.map Q X Y Z
    have J := T F (fun _ i => by simp [F,i]) _ Q.mono
    have fa : f a = a := H.pin 0 (by decide) X
    have fc : f c = b := H.pin 1 (by decide) Z
    rw [fa] at P R
    rw [fc] at R J
    exact ⟨_,_,_,P,E.comp R (age_motion M),_,J,M.1⟩

include hreg in
theorem AfterBound.immediate (D : AfterBound n a v) (M : Motion a u b c)
    (l : c < v) : c ⋖ u := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ⟨M.hi,?_⟩
  intro s k h
  obtain ⟨z,w⟩ := exists_covBy_of_noMaxOrder c
  have p := (le_of_not_gt (w.2 k)).trans_lt h
  let F : Finset Ω := {a,b,c,z}
  obtain ⟨f,H⟩ := M.2.respond F (by
    intro y m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans M.hi),M.1.trans M.hi,M.hi,p])
  have Q : PosCopy u a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have A : a ∈ F := by simp [F]
  have C' : c ∈ F := by simp [F]
  have G := (M.trim w).map Q A (by simp [F]) C' (by simp [F])
  have X : f a = a := H.pin 0 (by decide) A
  have Y : f c = b := H.pin 1 (by decide) C'
  rw [X,Y] at G
  obtain ⟨b',W⟩ := exists_covBy_of_noMaxOrder b
  have V := le_of_not_gt (W.2 M.1)
  have U := age_part hreg (age_motion M) W.le V le_rfl
  obtain ⟨_,_,_,N,A,S'⟩ := long_steps M ⟨_,_,_,G.trim W,U⟩ n
  exact D _ _ _ _ N S' l A

include hreg in
theorem AfterBound.no_over (D : AfterBound n a v) (L : PrefixLevel a v) :
    NoOver a v := by
  classical
  intro u x y M k h
  rcases (L.blocks (age_motion M) k).eq_or_lt with e|e
  · subst y
    obtain ⟨A,H,T⟩ := L
    let F := insert v A
    obtain ⟨f,Q⟩ := M.2.respond F (by
      intro z m
      exact (Finset.mem_insert.mp m).elim (fun e => e.trans_lt h) (fun m => (H _ m).trans_lt h))
    have P : PosCopy u a F f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
    have J := T F (Finset.subset_insert _ _) _ _ _ P (by
      intro z m g
      rcases g.eq_or_lt with rfl|g
      exacts [Q.pin 0 (by decide) m,P.fix _ m g])
    exact M.1.not_ge (J.trans_eq (show f v = x from Q.pin 1 (by decide) (by change v ∈ F; simp [F])))
  exact (D.immediate hreg M e).2 e h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.long_steps
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterBound.immediate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterBound.no_over
