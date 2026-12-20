import LogicUnity.CrossRepo.JointPinsClosureActivePin

/-!
# The active interval stays below the same limit bound

Each active step after p is detected by a supported motion to q.
Its image must again be a covering pair, so bounding the image of p
by a limit already bounds all active positions.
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


open JointPinsSuccInsertInduction (leastTrap leastTrap_gt_and_limit)
variable {r u' v z' : Ω} {F : Finset Ω} {f : Ω → Ω}

structure ActiveCopy (z q p d a r : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop
    extends RootMap q a r F f where
  bot : z ∈ F
  fixed_bot : f z = z
  first : p ∈ F
  bound_first : f p < d

theorem ActiveCopy.step (B : ActiveCopy (o) q p d a r F f)
    (D : FiniteFloor (o) q) (U : ActivePin (o) q b)
    (m : b ∈ F) (k : q < c) (w : c ⋖ b) : f c ⋖ f b := by
  obtain ⟨v,M⟩ := U.2 c k w.lt
  have H := (M.trim w).map B.copy B.bot B.root (B.closed _ m _ w) m
  rw [B.fixed_bot,B.fixed] at H
  exact D.immediate hreg (.base q) H

theorem ActiveCopy.inside (B : ActiveCopy (o) q p d a r F f)
    (D : FiniteFloor (o) q) (u : q ⋖ p)
    (L : ∀ z < d, ∃ v, z < v ∧ v < d)
    (U : ActivePin (o) q b) (m : b ∈ F) : f b < d := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    rcases U.1.le.eq_or_lt with rfl|k
    · exact (B.copy.mono _ m _ B.first u.lt).trans B.bound_first
    rcases (le_of_not_gt (u.2 k)).eq_or_lt with rfl|l
    · exact B.bound_first
    obtain ⟨j,J⟩ := U.1
    cases j with
    | zero =>
      exact (k.ne (JointPinsFiniteGapRigidity.iterSucc_zero.mp J)).elim
    | succ j =>
      obtain ⟨c,H,w⟩ := J
      have h := u.lt.trans_le (w.le_of_lt l)
      have V := ih c w.lt (U.lower h.le w.le) (B.closed _ m _ w)
      obtain ⟨v,s,t⟩ := L _ V
      exact (le_of_not_gt ((B.step hreg D U m h w).2 s)).trans_lt t

def EntryRule (z q p d : Ω) :=
  ∀ a r F f, ActiveCopy z q p d a r F f →
    ∀ b ∈ F, ActivePin z q b → AnyMotion z q b →
      ∀ c ∈ F, b ⋖ c → EntryLift q b (f b)

theorem OpenSlide.entry_short (D : OpenSlide (o) q p a) (w : p ⋖ b)
    (N : ¬AnyMotion (o) q b) : EntryRule (o) q p (leastTrap D.bound) := by
  intro c r F f B t m U M _ _ _
  obtain ⟨_,H⟩ := M
  have V : p ≤ t := le_of_not_gt (D.step.2 H.1)
  have W : t < b := lt_of_not_ge fun k => by
    rcases k.eq_or_lt with rfl|k
    · exact N ⟨_,H⟩
    exact N (U.2 _ (D.step.lt.trans w.lt) k)
  obtain rfl := le_antisymm V (w.le_of_lt W)
  have g := B.lower m U.1
  have L : TerminalLift p (f p) := fun _ _ _ e l =>
    slide_up_top hreg D.slide D.step D.rigid D.bound g B.bound_first.le e l
  exact L.entry g D.step.le

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ActiveCopy.inside
#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenSlide.entry_short
