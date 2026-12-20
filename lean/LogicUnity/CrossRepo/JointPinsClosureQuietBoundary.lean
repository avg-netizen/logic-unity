import LogicUnity.CrossRepo.JointPinsClosureQuietCeiling

/-!
# Adjacent common starts at the first nonquiet roof

The first nonquiet common roof has a last common start
strictly below it. A moving pair at the roof bounds all
earlier starts by its proper input.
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


variable {r δ w : Ω} {i : ℕ}

structure QuietBoundary (q a w t : Ω) : Prop where
  lower : q ≤ a
  step : a < w
  quiet : QuietRoof q a
  moves : ¬QuietRoof q w
  left : Reach a t
  right : Reach w t
  clear : ∀ z, Reach z t → z < w → z ≤ a

include hreg in
theorem QuietBoundary.last (D : QuietBoundary q a w t)
    (R : Reach b t) (Q : QuietRoof q b) : b ≤ a := by
  refine D.clear _ R (lt_of_not_ge fun j => D.moves (Q.lower hreg ?_))
  exact D.right.lower j (R.shape.le 0 le_rfl)

include hreg in
theorem first_nonquiet (T : Reach q t) (M : ¬QuietRoof q t) :
    ∃ a w, QuietBoundary q a w t := by
  classical
  obtain ⟨w,⟨R,V⟩,B⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | Reach w t ∧ ¬QuietRoof q w} ⟨t,JointPinsCoreHardWalls.reach_refl t,M⟩
  have L (z) (H : Reach z t) (j : z < w) : QuietRoof q z :=
    Classical.byContradiction fun P => B z ⟨H,P⟩ j
  have A := V
  unfold QuietRoof at A
  push Not at A
  obtain ⟨n,x,y,e,Y,i,j,g,k⟩ := A
  have p := (e.shape.le _ j.le).lt_of_ne k
  have m := (e.shape.right _ _ j le_rfl).trans_eq Y
  have v := R.shape.le 0 le_rfl
  obtain ⟨a,h,⟨s,J⟩,K⟩ := greatest_start hreg T (g.trans p.le) (m.le.trans v)
  have b := s.trans_lt m
  refine ⟨a,w,h,b,L _ J b,V,J,R,?_⟩
  intro z Z u
  refine K (show z ∈ {r | r ≤ y i ∧ Reach r t} from ⟨le_of_not_gt ?_,Z⟩)
  intro r
  have H := descend hreg e (show Reach z (y n) from Y.symm ▸ Z.lower u.le v) j r p
  exact k (L _ Z u _ _ _ H.2 rfl 1 (by decide) g)

include hreg in
theorem MinimalMixed.quiet_boundary (K : MinimalMixed t δ)
    (T : Region q t δ) (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ a w, QuietBoundary q a w t ∧ a < x i := by
  obtain ⟨_,M⟩ := K.local_lower hreg T e h v j g l u
  obtain ⟨a,w,D⟩ := first_nonquiet hreg T.top.1
    (fun Q => l.ne (Q _ _ _ M.2 rfl 1 (by decide) g.le))
  exact ⟨a,w,D,K.above_quiet hreg T e h v j g l u D.quiet D.left⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_nonquiet
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.quiet_boundary
