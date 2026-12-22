import LogicUnity.CrossRepo.JointPinsClosureSeamSource

/-!
# Elimination of the entire moving-row alternative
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
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitPivot
  DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitStopFrontier
  DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitLocalOriginCap
  DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitRowsOnlyWeakRepair
open DotJointPinsReachLimitNormalizeStop

variable (U : QuietObstruction q d t δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t δ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t δ)
  (H : ActualMove (botElem hreg) d p j t δ n i x y)

include hreg U A D B J Early Rows H

/-- The first compatible source u reaches the image of r. As r
reaches the point immediately past the maximum reach of u, that
maximum has to drop. The finite repair at u protects the maximum,
since all of its pin origins are strictly below r. -/
theorem no_first_pass_image (L : FirstPass d p r n x y)
    (V : LeastImage p r (x i) v n x y) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,pu,Ru,Mu,N,Old⟩ := first_image_source hreg U A D B J Early Rows H L V
  have rp := (L.compatible hreg).le
  have dr := (L.active hreg (surviving_parent_active hreg U A D B J Early Rows H)).choose_spec.1
  have du := D.low.trans_lt pu
  have Uj := ((reach_le Ru).trans V.below).trans_lt H.left
  have Ux : u < x i := by
    obtain ⟨_,_,_,g,_,h,_⟩ := V.at_source Ru N ∅ (by simp)
    exact g.trans_lt h
  obtain ⟨roof,_,CJ,Room⟩ := A.room pu Uj
  obtain ⟨l,Top⟩ := bounded_reach_top (Room u pu le_rfl)
  have Rl : Reach u l := Top.1
  have Lj := (Room _ pu le_rfl _ Rl).trans_lt CJ
  have T := Lj.le.trans B
  have UL := Ux.trans_le (Top.2 (reach_trans Ru (V.reach hreg)))
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder u
  have KL := le_of_not_gt (K.2 UL)
  obtain ⟨w,W⟩ := exists_covBy_of_noMaxOrder l
  have Wj := le_of_not_gt (W.2 Lj)
  have WY : w < y n := Wj.eq_or_lt.elim
    (fun e => e.trans_lt (H.openRoof.resolve_right (fun h => h ⟨_,e ▸ W⟩)))
    (fun h => h.trans_le H.roof)
  obtain ⟨F,FL,Test⟩ := max_level hreg ((botElem_le hreg _).trans_lt du) Top
  obtain ⟨Pack⟩ := repair_from_rows_only hreg U Mu K KL Rl T
    (Rows _ Uj (no_step_of_reach Rl UL) Mu) (fun _ h => Rows _ (h.trans Uj)) (c:=w) F FL
  let G := {d,r,u,k,l,w} ∪ Pack.test
  have PG : Pack.test ⊆ G := Finset.subset_union_right
  have IG := Pack.contains.trans PG
  have rG : r ∈ G := by simp [G]
  have uG : u ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  have lG : l ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have PL (z) (m : z ∈ Pack.test) : z ≤ l :=
    (Pack.test_range _ m).elim (FL _) (fun h => h.trans KL)
  obtain ⟨f,_,P,uf,fv,_,_⟩ := V.at_source Ru N G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [D.low.trans_lt (A.lt.trans_le H.roof),rp.trans_lt (A.lt.trans_le H.roof),Uj.trans_le H.roof,
      KL.trans_lt (W.lt.trans WY),W.lt.trans WY,WY,(PL _ m).trans_lt (W.lt.trans WY)])
  have Rw := (reach_trans (L.compatible hreg).reach A.reach).lower
    (rp.trans (pu.le.trans (UL.le.trans W.le))) Wj
  have R' : Reach (f r) (f w) := P.keep _ _ _ Rw (fun _ _ => ⟨rG,wG⟩)
  have Drop := (P.mono _ lG _ wG W.lt).trans_le (Top.2 (reach_trans (Ru.lower uf fv) R'))
  have Bound (z) (m : z ∈ Pack.test) : f z ≤ l :=
    ((PL _ m).eq_or_lt.elim (fun E => (congrArg f E).le)
      (fun E => (P.mono _ (PG m) _ lG E).le)).trans Drop.le
  have Raised (z) (m : z ∈ G) (h : z ≤ u) : z ≤ f z := by
    rcases lt_trichotomy z r with E|E|E
    · exact (P.fix _ m E).ge
    · exact h.trans (uf.trans_eq (congrArg f E).symm)
    exact h.trans (uf.trans (P.mono _ rG _ m E).le)
  have Ku := Raised _ uG le_rfl
  have Kf := le_of_not_gt (K.2 (Ku.trans_lt (P.mono _ uG _ kG K.lt)))
  have Guard (z) (m : z ∈ Pack.guard) := Raised z (PG (Pack.guard_mem m)) (Pack.guard_sound _ m).1.le
  have Orig (z) (m : z ∈ Pack.test) (H' : NeedsPin d u z) :
      f z = z ∧ SourceRow (o) d (f z) t δ := by
    have Z := H'.resolve_right (fun h => N h.2)
    have E := P.fix _ (PG m) (Old _ Z)
    exact ⟨E,E.symm ▸ Rows _ (Z.lt.trans Uj) (no_step_of_reach Z.reach Z.lt) (Z.above hreg Mu)⟩
  have Q : PosCopy (x n) d Pack.test f :=
    ⟨(P.restrict PG).mono,fun _ m h => P.fix _ (PG m) (h.trans dr),
      (P.restrict PG).bound,(P.restrict PG).keep⟩
  let g := restoreThrough k f
  have Copy : PosCopy (x n) k F g := by
    refine ⟨fun _ m _ h => restore_order P.mono kG Kf _ (IG m) _ (IG h),
      fun _ _ h => if_pos h.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z k with h|h
      · exact (show g z = z from if_pos h).trans_lt (h.trans_lt (Kf.trans_lt (P.bound _ kG)))
      exact (show g z = f z from if_neg h.not_ge).trans_lt (P.bound _ (IG m))
    intro n x y e On
    exact Pack.preserve Q Bound (P.fix _ (by simp [G]) dr) Guard
      (fun _ m N' => ⟨(Orig _ m N').1.ge,fun h => (h.not_ge (Orig _ m N').1.le).elim⟩)
      (fun _ m N' => (Orig _ m N').2) e On ((FL _ (On _ le_rfl).2).trans_lt W.lt)
  have Rise := Test _ (fun _ m => m) _ _ _ Copy (fun _ _ h => if_pos (h.trans K.le))
  rcases KL.eq_or_lt with E|E
  · exact Drop.not_ge (E ▸ Kf)
  exact Drop.not_ge (Rise.trans_eq (show g l = f l from if_neg E.not_ge))

theorem no_crossed_move (Y : j ≤ y i) : False := by
  obtain ⟨r,L⟩ := first_pass_exists hreg U A D B J Early Rows H
  obtain ⟨v,V⟩ := first_pass_image hreg U A D B J Early Rows H L Y
  exact no_first_pass_image hreg U A D B J Early Rows H L V

theorem no_actual_move : False := by
  obtain ⟨a,v,_,V,Y,M,R,W⟩ := move_at_crossed_child hreg U A D B J Early Rows H
  exact no_crossed_move hreg U R M (V.trans B) J (fun _ h => Early _ (h.trans_le V))
    (fun _ h => Rows _ (h.trans_le V)) W Y

#print axioms no_first_pass_image
#print axioms no_crossed_move
#print axioms no_actual_move

end LogicUnity.CrossRepo.JointPinsClosure
