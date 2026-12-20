import LogicUnity.CrossRepo.JointPinsClosureClusterRise

/-!
# An earlier row test excludes any interior loss of the limit marker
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
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
include U D hreg

omit D in
theorem QuietObstruction.anchored (s : d ≤ p) (H : Motion p k a w)
    (v : k < δ) (b : w ≤ t) :
    Marked (Response 2 (triple p a k) (triple p w k) E E) k d d := by
  by_contra N
  have G := QuietObstruction.exceptional hreg U H.2 v (i:=1) (by decide)
    (s.trans (H.lo.trans H.1).le) b N
  exact s.not_gt (G.prior 0 (by decide) (by decide)).2

theorem GuardLimit.interior (e : E n x y) (V : y n < δ) (s : i < n)
    (h : j < w) (b : w ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (Y : Marked (Response n x y E E) (y n) j w)
    (T : Motion d k j w) (K : k < y n) :
    Marked (Response n x y E E) (y n) j j := by
  classical
  obtain ⟨A,L,X⟩ := M
  obtain ⟨B,Q,Z⟩ := Y
  let F := {d,j,w,k,y i} ∪ (A ∪ B)
  have c := e.shape.right _ _ s le_rfl
  refine ⟨F,?_,?_⟩
  · intro z m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [D.low.trans (h.trans (b.trans_lt c)),h.trans (b.trans_lt c),
      b.trans_lt c,K,c,L _ m,Q _ m]
  intro G f P I
  have A' : d ∈ G := I (by simp [F])
  have B' : j ∈ G := I (by simp [F])
  have W : w ∈ G := I (by simp [F])
  have K' : k ∈ G := I (by simp [F])
  have Y' : y i ∈ G := I (by simp [F])
  have fD := X _ _ P (fun _ m => I (by simp [F,m]))
  have fW := Z _ _ P (fun _ m => I (by simp [F,m]))
  have J : PosCopy (x n) (x 0) G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have N := T.map J A' B' W K'
  have U' : Reach (f j) (f w) := J.keep _ _ _ (R.lower h.le b) (fun _ _ => ⟨B',W⟩)
  have fK := (P.bound _ K').trans ((e.shape.le _ le_rfl).trans_lt V)
  have fY := (P.pin _ s.le Y').le.trans (e.shape.le _ s.le)
  have t := b.eq_or_lt.elim (fun z => (congrArg f z).le.trans fY)
    (fun z => (P.mono _ W _ Y' z).le.trans fY)
  have H := QuietObstruction.anchored hreg U fD N fK (t.trans v)
  apply le_of_not_gt
  intro a
  have D' := D.rows _ (fD.trans N.lo.le) a (U'.lower a.le fW) _ R
  exact N.1.ne ((D' N.2 fK (i:=1) (by decide) N.1.le t U' H).2 1 (by decide) le_rfl)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietObstruction.anchored
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.interior
