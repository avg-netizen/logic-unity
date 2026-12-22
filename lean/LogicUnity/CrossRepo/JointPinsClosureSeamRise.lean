import LogicUnity.CrossRepo.JointPinsClosureSeamLanding

/-!
# Any surviving motion forces a strict rise of the parent on one finite test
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)
variable {α β χ : Ω}
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
  DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanLower DotJointPinsReachLimitPlanPinnedFix
  DotJointPinsReachLimitRowsOnlyRepair DotJointPinsReachLimitRowsOnlyLeastCase
  DotJointPinsReachLimitAncestralRestore DotJointPinsReachLimitMovingWindow
  DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginOrder
  DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitRestoreOrigin
  DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitHighLanding DotJointPinsReachLimitInputGraphCover
  DotJointPinsReachLimitLandingPrefixRepair DotJointPinsReachLimitOutputHorizon
  DotJointPinsReachLimitCapParameter DotJointPinsReachLimitExactLandingAlternative
  DotJointPinsReachLimitHighParentCopy DotJointPinsReachLimitGeometryOriginCap

variable (U : QuietObstruction q d t δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t δ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t δ)
  (H : ActualMove (botElem hreg) d p j t δ n i x y)

include hreg U A D B J Early Rows H

/-- One finite test forces a strict rise in every response fixing the
lower region. Both the image of the base and that of the parent reach
the moved coordinate, on opposite sides of the original parent. -/
theorem parent_forced_rise :
    ∃ W : Finset Ω, (∀ z ∈ W, z < y n) ∧
      ∀ ⦃F f⦄, Response n x y E E F f → PosCopy (x n) d F f → W ⊆ F →
        d ≤ f d ∧ f d ≤ p ∧ p < f p ∧ f p < x i ∧ Reach (f p) (x i) := by
  classical
  have N : ¬ExactSupport d p n x y := no_exact_parent hreg U A D B J Early Rows H
  unfold ExactSupport at N
  push Not at N
  obtain ⟨F,FL,Fail⟩ := N
  obtain ⟨S₀,SL,ST⟩ := geometry_stops_at_every_earlier_output hreg U A D B Early Rows
    H.parent H.left H.roof H.openRoof
  obtain ⟨X,XL,XT⟩ := H.baseMarked
  obtain ⟨Y,YL,YT⟩ := H.parentMarked.here
  let W := {d,p,y i} ∪ (F ∪ (S₀ ∪ (X ∪ Y)))
  have roof := H.row.shape.right _ _ H.index le_rfl
  have py := H.parent.trans_lt H.move
  have dy := D.low.trans_lt py
  refine ⟨W,?_,?_⟩
  · intro z m
    simp only [W,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m|m|m|m
    exacts [dy.trans roof,py.trans roof,roof,FL _ m,SL _ m,XL _ m,YL _ m]
  intro G f R P I
  have dg : d ∈ G := I (by simp [W])
  have pg : p ∈ G := I (by simp [W])
  have yg : y i ∈ G := I (by simp [W])
  have fy := R.pin _ H.index.le yg
  have fd := XT _ _ R (fun _ m => I (by simp [W,m]))
  have fp := YT _ _ R (fun _ m => I (by simp [W,m]))
  have Rd : Reach (f d) (x i) := fy ▸ P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower dy.le H.inside) (fun _ _ => ⟨dg,yg⟩)
  have Rp : Reach (f p) (x i) := fy ▸ P.keep _ _ _ H.reach (fun _ _ => ⟨pg,yg⟩)
  have Stop := ST (fun _ m => I (by simp [W,m])) P Rd
  have Sub : F ⊆ G := fun _ m => I (by simp [W,m])
  have Q := P.restrict Sub
  have Resp : Response n x y E E F f :=
    ⟨Q.mono,fun _ m => R.fix _ (Sub m),fun _ h m => R.pin _ h (Sub m),Q.bound,Q.keep⟩
  exact ⟨fd,Stop,fp.lt_of_ne (fun e => Fail f Resp Q fd e.symm),
    (P.mono _ pg _ yg py).trans_eq fy,Rp⟩

theorem surviving_parent_active : AnyMotion (o) d p := by
  obtain ⟨F,L,T⟩ := parent_forced_rise hreg U A D B J Early Rows H
  obtain ⟨f,R,P,_⟩ := U.local_respond H.row H.bound H.index
    (D.low.trans (H.parent.trans H.move.le)) H.inside H.baseMarked F L
  obtain ⟨_,v,g,_⟩ := T R P (fun _ m => m)
  exact D.resolve_left (fun e => g.not_ge ((congrArg f e).le.trans v))

theorem surviving_parent_later_input :
    ∃ a, p < a ∧ Reach a (x i) ∧ AnyMotion (o) d a := by
  have M := surviving_parent_active hreg U A D B J Early Rows H
  exact (actual_move_exact_parent_or_later_active_input hreg U A B M Early Rows H).resolve_left
    (no_exact_parent hreg U A D B J Early Rows H)

/-- A parent reaching the global top cannot support a high move. -/
theorem no_high_at_parent_top (Rt : Reach p t) (High : t < x n) : False := by
  classical
  obtain ⟨F,L,T⟩ := parent_forced_rise hreg U A D B J Early Rows H
  have Tn := High.trans_le (H.row.shape.le _ le_rfl)
  let G := {p,t} ∪ F
  obtain ⟨f,R,P,_,Ft⟩ := high_local_respond_fixing_top hreg U D H High G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m
    exacts [(reach_le Rt).trans_lt Tn,Tn,L _ m])
  obtain ⟨_,_,g,h,_⟩ := T R P Finset.subset_union_right
  have R' : Reach (f p) t := Ft ▸ P.keep _ _ _ Rt (fun _ _ => ⟨by simp [G],by simp [G]⟩)
  exact A.gap _ g (h.trans H.left) (R'.lower (h.trans H.left).le B)

#print axioms parent_forced_rise
#print axioms surviving_parent_active
#print axioms surviving_parent_later_input
#print axioms no_high_at_parent_top

end LogicUnity.CrossRepo.JointPinsClosure
