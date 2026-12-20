import LogicUnity.CrossRepo.JointPinsClosureFreeLast

/-!
# Reflection up to the next relative prefix level

An earlier moving input constrains every point in its relative
age interval. Their images all lie below the threshold because
the reflected start is exactly the earlier passage's start.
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


variable {u w z' : Ω}

include hreg in
theorem age_part (H : Age a b r) (l : b ≤ w) (g : w ≤ u) (v : u ≤ r) :
    Age a w u :=
  age_no_level hreg (H.lo.trans_le l) g (fun _ s k L =>
    (k.trans_le v).not_ge (L.blocks H (l.trans s)))

theorem age_motion (D : Motion a u w z') : Age a w z' :=
  (through_head D.2 rfl (le_refl a)).proper_age D.2 (i := 1) (by decide) D.lo

theorem ProperBand.reflect_interval (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages MotionFree q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (V : AnyMotion (o) d b) (l : b < r) (D : Motion a u w z')
    (s : Age a b w) (h : z' < r) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u',W⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨y',Y⟩ := exists_covBy_of_noMaxOrder z'
  have v := le_of_not_gt (W.2 l)
  have v' := le_of_not_gt (Y.2 h)
  let F : Finset Ω := {a,b,u',w,z',y',r}
  have g := D.lo.trans (D.1.trans h)
  obtain ⟨_,N'⟩ := N
  obtain ⟨A,R,f,J,_,T,z,h',_,L,H,_,fr,S'⟩ := B.reflect hreg U K M N' g k F (by
    intro s m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [g.le,l.le,v,(D.1.trans h).le,h.le,v',le_rfl])
  have X : a ∈ F := by simp [F]
  have B' : b ∈ F := by simp [F]
  have Z : u' ∈ F := by simp [F]
  have I : w ∈ F := by simp [F]
  have P : z' ∈ F := by simp [F]
  have Q : y' ∈ F := by simp [F]
  obtain ⟨_,V⟩ := V
  have W' := S' _ _ (V.trim W) v B' Z
  have C' := J.restart.start
  have fb := (H.mono _ B' _ Z W.lt).le.trans W'
  have E := h'.eq_or_lt.resolve_right fun g => z.not_ge
    (C'.blocks (L.param g) ((H.mono _ X _ B' s.lo).le.trans fb))
  have A' := s.map H X B' I
  rw [←E] at A'
  have fw := C'.blocks A' fb
  have D' := (D.trim Y).map H X I P Q
  rw [←E] at D'
  rcases le_or_gt (f y') R with y|y
  · exact T _ _ _ D' y
  have L' : f y' ≤ d := v'.eq_or_lt.elim (fun g => ((congrArg f g).trans fr).le)
    (fun g => ((H.mono _ Q _ (by simp [F]) g).trans_eq fr).le)
  exact D'.1.ne (J.restart.quiet _ _ _ D'.2 y
    (L'.trans_lt (U.lt.trans U.base.bound)) 1 (by decide) D'.lo fw)


theorem ProperBand.interval_free (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages MotionFree q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (V : AnyMotion (o) d b) (l : b < r) (D : Motion a u w z')
    (s : w ≤ b ∨ Age a b w) : False := by
  rcases lt_or_ge z' r with h|h
  · exact s.elim (fun W => B.reflect_anchor hreg U K M N k V l D W h)
      (fun W => B.reflect_interval hreg U K M N k V l D W h)
  refine B.separate hreg U K M N k V l ?_
  rcases s with y|y
  · exact age_part hreg (age_motion D) y l.le h
  exact age_part hreg (E.comp y (age_motion D)) le_rfl l.le h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.reflect_interval
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.interval_free
