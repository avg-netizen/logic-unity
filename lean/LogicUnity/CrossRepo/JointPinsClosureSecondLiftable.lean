import LogicUnity.CrossRepo.JointPinsClosureLiftTerminal

/-!
# The second point past a proper end can always be lifted

A proper input at or above the end must be fixed at this roof.
The first motion has already arrived at the preceding roof, so it
rules out another descent from the immediate successor itself.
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
open JointPinsFiniteGapRigidity
variable {r δ : Ω} {i : ℕ}

theorem ProperBand.second_liftable (B : ProperBand (o) d a p c t δ)
    (L : RegionLimit q d t δ) (k : t < δ)
    (M : Motion (o) p d a) (N : ¬AnyMotion (o) d p)
    (w : p ⋖ b) (v : b ≤ t) : LiftableRoof a b := by
  refine ⟨B.step.lt.trans w.lt,?_,?_⟩
  · intro n x y e Y i j g
    have l := Y.trans_lt (v.trans_lt k)
    have D := B.first.lt.trans B.first.bound
    have J := (L.reach hreg D.le).2
    have z := L.rigid hreg D k
    have h (s) (u : s < n) := (e.shape.right _ _ u le_rfl).trans_eq Y
    have V (s) (u : s < n) (r : d ≤ y s) : x s = y s := by
      have F := (h _ u).le.trans v
      have G := L.floor e l u r F
      have W := w.le_of_lt (h _ u)
      have K := (e.shape.le _ u.le).trans W
      have H := row_system hreg e u ((botElem_le hreg _).trans_lt L.1)
        (J.lower G ((e.shape.le _ u.le).trans F))
      have A := (H.dichotomy hreg z).resolve_right (by
        rintro ⟨s',m⟩
        have T : y s = p := le_antisymm W (s'.le_of_lt (w.lt.trans_eq Y.symm))
        exact N ⟨_,T ▸ m⟩)
      rcases lt_trichotomy (x s) a with x'|x'|x'
      · exact (B.first.hold hreg e ((B.step.lt.trans w.lt).le.trans_eq Y.symm)
          l u G x' A).1
      · refine (e.shape.le _ u.le).eq_or_lt.resolve_right ?_
        intro X
        have T : y s = p := le_antisymm W (le_of_not_gt (B.step.2 (x'.symm.trans_lt X)))
        have P := descend hreg e (JointPinsCoreHardWalls.reach_refl _) u
          (e.shape.right _ _ u le_rfl) X
        rw [x',T] at P
        exact N (moves_chain hreg ⟨_,M⟩ ⟨_,P⟩)
      exact le_antisymm (e.shape.le _ u.le) (W.trans (le_of_not_gt (B.step.2 x')))
    intro s m
    rcases m.eq_or_lt with rfl|m
    · refine (e.shape.le _ le_rfl).eq_or_lt.resolve_right ?_
      intro U
      have A := V _ j (B.first.lt.le.trans g)
      have H := (g.trans_eq A.symm).trans_lt (e.shape.left _ _ j le_rfl)
      have X := le_antisymm (w.le_of_lt (U.trans_eq Y)) (le_of_not_gt (B.step.2 H))
      have G : y i = a := le_antisymm (B.step.le_of_lt
        (A.symm.trans_lt ((e.shape.left _ _ j le_rfl).trans_eq X))) g
      exact finite_end_unmarked e U (m:=1) ⟨a,iterSucc_zero.mpr rfl,X.symm ▸ B.step⟩
        (anchor_mark e j (A.trans G) G)
    rcases lt_or_ge (y s) d with y'|y'
    · have J' : s < i := by
        by_contra! R
        rcases R.eq_or_lt with rfl|R
        exacts [y'.not_ge (B.first.lt.le.trans g),
          y'.not_ge ((B.first.lt.le.trans g).trans (e.shape.right _ _ R m.le).le)]
      exact L.prior e l j (B.first.lt.le.trans g) ((h _ j).le.trans v) J' y'
    exact V _ m y'
  intro z g h R
  have E := R.param g
  exact w.lt.not_ge (((PrefixLevel.base a).next B.step).blocks E (w.le_of_lt h))

theorem ProperBand.second_terminal (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (w : p ⋖ b) (g : b ≤ r) (k : r ≤ c) : TerminalLift b r := by
  have N : ¬AnyMotion (o) d p := by
    rintro ⟨_,H⟩
    exact M.1.ne (U.quiet_at hreg H (B.low.trans B.high) _ _ _ M.2 rfl
      1 (by decide) U.limit.1.le)
  exact (B.second_liftable hreg U.limit U.base.bound M N w
    ((g.trans k).trans B.high)).terminal (Reach.lower B.top.1 (B.step.le.trans (w.le.trans g)) k) g

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.second_liftable
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.second_terminal
