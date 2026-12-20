import LogicUnity.CrossRepo.JointPinsClosureCappedHold

/-!
# A criterion using prefix levels at motion roofs

If all activated roofs are levels, extending a motion past its
successor would force two consecutive lower motions. The first
lower motion forces the original pair to be consecutive too,
and the second would give a prefix level at the original output.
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


variable {v w u z' : Ω}

def LevelActions (a v : Ω) :=
  ∀ s x y, Motion a s x y → s ≤ v → PrefixLevel a s

theorem InteriorFree.level_actions (D : InteriorFree a v) (L : PrefixLevel a v) :
    LevelActions a v :=
  fun _ _ _ M h => h.eq_or_lt.elim (fun e => e.symm ▸ L) (fun l => (D _ _ _ M l).elim)

theorem LevelActions.short (D : LevelActions a v) : ShortMotions a v := by
  intro u x y z M k l R
  exact k.not_ge ((D _ _ _ M (k.trans l).le).blocks
    (R.param (M.lo.trans M.1)) M.hi.le)

include hreg in
theorem LevelActions.immediate (D : LevelActions a v) (M : Motion a u b c)
    (l : c < v) : c ⋖ u := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ⟨M.hi,?_⟩
  intro s k h
  obtain ⟨z,w⟩ := exists_covBy_of_noMaxOrder c
  have p := (le_of_not_gt (w.2 k)).trans_lt h
  let F : Finset Ω := {a,b,c,z}
  have A : a ∈ F := by simp [F]
  have B : b ∈ F := by simp [F]
  have C' : c ∈ F := by simp [F]
  have Z : z ∈ F := by simp [F]
  obtain ⟨f,H⟩ := M.2.respond F (by
    intro y m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans M.hi),M.1.trans M.hi,M.hi,p])
  have Q : PosCopy u a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have G := (M.trim w).map Q A B C' Z
  have X : f a = a := H.pin 0 (by decide) A
  have Y : f c = b := H.pin 1 (by decide) C'
  rw [X,Y] at G
  obtain ⟨b',W⟩ := exists_covBy_of_noMaxOrder b
  have V := le_of_not_gt (W.2 M.1)
  have J := D _ _ _ (G.trim W) (V.trans l.le)
  have E := le_antisymm V (J.blocks (age_motion M) W.le)
  subst b'
  let F' : Finset Ω := {a,f b,b,c}
  obtain ⟨g,H'⟩ := M.2.respond F' (by
    intro y m
    simp only [F',Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans M.hi),G.1.trans (M.1.trans M.hi),
      M.1.trans M.hi,M.hi])
  have T : PosCopy u a F' g := ⟨H'.mono,H'.fix,H'.bound,H'.keep⟩
  have R := (G.trim W).map T (by simp [F']) (by simp [F']) (by simp [F']) (by simp [F'])
  have X' : g a = a := H'.pin 0 (by decide) (by change a ∈ F'; simp [F'])
  have Y' : g c = b := H'.pin 1 (by decide) (by change c ∈ F'; simp [F'])
  rw [X',Y'] at R
  exact M.1.not_ge ((D _ _ _ R (M.1.trans l).le).blocks (age_motion M) le_rfl)

include hreg in
theorem LevelActions.no_over (D : LevelActions a v) (L : PrefixLevel a v) :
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

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LevelActions.immediate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LevelActions.no_over
