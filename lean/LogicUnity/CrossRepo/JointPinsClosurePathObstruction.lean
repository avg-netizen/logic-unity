import LogicUnity.CrossRepo.JointPinsClosurePathInterval

/-!
# A high pair leaves no restart inside its rigid interval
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


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (D : PathBlock (botElem hreg) d a t)
include D

omit D in
include hreg in
theorem MinimalMixed.region_limit (K : MinimalMixed t δ)
    (T : Region q t δ) (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, RegionLimit q d t δ ∧ d ≤ x i ∧
      ∀ b, q ≤ b → Region b t δ → b < x i → b < d := by
  classical
  let A := {d | ∀ b, q ≤ b → Region b t δ → b < x i → b < d}
  have top : x i ∈ A := fun _ _ _ j => j
  obtain ⟨d,D,M⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨_,top⟩
  refine ⟨d,⟨D _ le_rfl T g,?_⟩,le_of_not_gt (M _ top),D⟩
  intro z r
  have U : ¬ ∀ b, q ≤ b → Region b t δ → b < x i → b < z :=
    fun B => M _ B r
  push Not at U
  obtain ⟨b,j',H,s,w⟩ := U
  obtain ⟨a,N,Q,V⟩ := K.local_restart hreg H.restart e h v j s l u
  have m := j'.trans N.low.le
  exact ⟨a,w.trans_lt N.low,D _ m Q V,m,Q⟩

theorem PathBlock.no_middle (_G : a < w) (R : Reach w t)
    (Z : ∀ z, a < z → z < w → ¬Reach z w)
    (L : d < j) (V : j < w) (W : Reach j t) (I : PathRigid (o) j) : False := by
  have A := le_of_not_gt fun b => Z _ b V (W.lower V.le (reach_le R))
  exact L.ne (D.part hreg W L.le A I)

theorem PathBlock.no_restart (G : a < w) (R : Reach w t)
    (Z : ∀ z, a < z → z < w → ¬Reach z w) (K : MinimalMixed t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (L : d ≤ j) (b : j < x i) (l : x i < y i) (m : y i ≤ t) (Y : x i ≤ w) :
    ¬RestartRegion j r t δ := by
  intro B
  obtain ⟨z,N,T,X⟩ := K.local_restart hreg B e h v s b l m
  exact D.no_middle hreg G R Z (L.trans_lt N.low) (X.trans_le Y)
    T.top.1 (T.rigid_input hreg).path

theorem PathBlock.no_limit (G : a < w) (R : Reach w t)
    (Z : ∀ z, a < z → z < w → ¬Reach z w)
    (L : d < j) (Y : j ≤ w) : ¬RegionLimit q j t δ := by
  intro B
  obtain ⟨_,h,k,_,U⟩ := B.2 _ L
  exact D.no_middle hreg G R Z h (k.trans_le Y) U.top.1 (U.rigid_input hreg).path

theorem PathBlock.limit_before (G : a < w) (R : Reach w t)
    (Z : ∀ z, a < z → z < w → ¬Reach z w) (K : MinimalMixed t δ)
    (T : Region q t δ) (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (g : q < x i) (l : x i < y i) (m : y i ≤ t) (Y : x i ≤ w) :
    ∃ z, RegionLimit q z t δ ∧ z ≤ d ∧
      ∀ b, q ≤ b → Region b t δ → b < x i → b < z := by
  obtain ⟨z,L,J,P⟩ := K.region_limit hreg T e h v s g l m
  exact ⟨z,L,le_of_not_gt fun g => D.no_limit hreg G R Z g (J.trans Y) L,P⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.no_middle
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.no_restart
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.no_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.limit_before
