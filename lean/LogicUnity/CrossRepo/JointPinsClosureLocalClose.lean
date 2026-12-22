import LogicUnity.CrossRepo.JointPinsClosureLocalPass
import LogicUnity.CrossRepo.JointPinsClosureLocalOriginStop

/-!
# No actual move from local rows and geometry

The least-image contradiction of A-R2363 needs no source row at or
above the tested cutoff. In the final application the repaired horizon
is strictly below the child and hence strictly below κ.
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
variable {a b c d p q t : Ω} {n : ℕ} {m s : Ω} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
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
open DotJointPinsReachLimitIntegratedEFrontier DotJointPinsReachLimitGeometryInterior
  DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitPathTrap
  DotJointPinsReachLimitCofinalRankFrontier
open JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
open DotJointPinsReachLimitRowsOnlyInteriorTop DotJointPinsReachLimitSingleOrigin
  DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitMark
  DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction
  DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail
variable {κ : Ω}
open DotJointPinsReachLimitLeastCase DotJointPinsReachLimitPacketKeep
  DotJointPinsReachLimitRowsOnlyPacketKeep DotJointPinsReachLimitRowsOnlyEscape
  DotJointPinsReachLimitRowsOnlyPlanLower DotJointPinsReachLimitRowsOnlyPlanBuild
  DotJointPinsReachLimitAllOriginFloor
open JointPinsClosureClusterSite
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitWeakBandLower
  DotJointPinsReachLimitWeakBandRepair
variable {a₀ : Ω}
open DotJointPinsReachLimitCofinalDirect DotJointPinsReachLimitOutgoingHorizon
  DotJointPinsReachLimitGeneralRepair DotJointPinsReachLimitRows
open DotJointPinsReachLimitOriginStopGeometry DotJointPinsReachLimitCapObstruction
  DotJointPinsReachLimitGeometryStopFrontier DotJointPinsReachLimitHeight
  DotJointPinsReachLimitParentHorizonTest DotJointPinsReachLimitLocalFixedStamp
  DotJointPinsReachLimitHighTopRespond DotJointPinsReachLimitRemoteHorizonCore

section

variable (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t κ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)
  (L : FirstPass d p r n x y)
include hreg U Cap A D B J Early Rows H L

theorem local_first_pass_image (Y : j ≤ y i) : ∃ v, LeastImage p r (x i) v n x y := by
  have W : ImageBound p r (x i) (x i) n x y := by
    intro F FL
    obtain ⟨f,R,P,Fr,Rx,Fx⟩ := local_first_pass_strict hreg U Cap A D B J Early Rows H L Y F FL
    exact ⟨f,R,P,Fr,Rx,Fx,Fx.le⟩
  obtain ⟨v,Q,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {z | ImageBound p r (x i) z n x y} ⟨_,W⟩
  exact ⟨v,Q,fun _ h W' => Min _ W' h,le_of_not_gt (Min _ W)⟩

theorem local_first_pass_image_active (V : LeastImage p r (x i) v n x y) :
    AnyMotion (o) d v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Q := V.strict
  have vj := V.below.trans_lt H.left
  rcases split_actual_input hreg U A D B Q.le vj with M|⟨a,b,pa,Ma,Ab,Rb,Nb⟩
  · exact M.resolve_left (D.low.trans_lt Q).ne'
  have Mr := L.active hreg (local_surviving_parent_active hreg U Cap A D B J Early Rows H)
  have Dr := Mr.choose_spec.1
  have Rp := (L.compatible hreg).le
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  have Kx := le_of_not_gt (K.2 (Rp.trans_lt H.parent_strict))
  have Y := Kx.trans_lt (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
  have T := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (Kx.trans (H.move.le.trans H.inside))
  let F : Finset Ω := {d,r,k}
  obtain ⟨f,_,P,Bf,fv,_,RX⟩ := V.at_source Rb Ab.no_cofinal F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [Dr.trans (K.lt.trans Y),K.lt.trans Y,Y])
  have dF : d ∈ F := by simp [F]
  have T' := T.map P dF (by simp [F]) (by simp [F])
  rw [P.fix _ dF Dr] at T'
  have Db := D.low.trans_lt (pa.trans_lt Ab.lt)
  have Mf : AnyMotion (o) d (f r) := ⟨_,T'.motion ((botElem_le hreg _).trans_lt U.limit.1)
    (Db.trans_le Bf)⟩
  have Z := Rb.lower Bf fv
  exact (Nb ((ChainActive.before hreg (.inr Mf) Z Db.le).resolve_left Db.ne')).elim

end

section

variable (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t κ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)
  (L : FirstPass d p r n x y) (V : LeastImage p r (x i) v n x y)
include hreg U Cap A D B J Early Rows H L V

omit J Cap in
/-- The least rising source cannot pin to its limiting image. The
finite stop for that very pin would put the image back below p. -/
theorem local_first_image_unpinned : ¬PinnedFrom d r v := by
  classical
  intro Pin
  have Rp := (L.compatible hreg).le
  have Vj := V.below.trans_lt H.left
  obtain ⟨T,TL,TT⟩ := local_origin_stops_from_rows_only
    hreg U (H.roof.trans_lt H.bound) A D B H.roof H.openRoof Rows V.strict.le Vj Rp Pin
  let F := {d,r,p} ∪ T
  have Py := A.lt.trans_le H.roof
  obtain ⟨f,_,P,Fr,R,_,fv⟩ := V.bound F (by
    intro z m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [D.low.trans_lt Py,Rp.trans_lt Py,Py,TL _ m])
  have Q : PosCopy (x n) d F f :=
    ⟨P.mono,fun _ m h => P.fix _ m (h.trans Pin.low),P.bound,P.keep⟩
  have c (z) (m : z ∈ F) (Z : z ≤ p) : z ≤ f z := by
    rcases lt_trichotomy z r with E|E|E
    · exact (P.fix _ m E).ge
    · exact Z.trans (Fr.le.trans_eq (congrArg f E).symm)
    exact Z.trans (Fr.trans (P.mono _ (by simp [F]) _ m E)).le
  have fd := P.fix _ (by simp [F]) Pin.low
  exact Fr.not_ge (TT ⟨Finset.subset_union_right,Q,fd.ge,fd.le.trans D.low,
    c _ (by simp [F]) le_rfl,fun _ m Z _ => c _ (Finset.mem_union_right _ m) Z.le⟩
    (R.lower fv V.below))

/-- In particular there is a source with no exceptional origin at
or above r. Only points strictly below r have to stay fixed. -/
theorem local_first_image_source :
    ∃ u, p < u ∧ Reach u v ∧ AnyMotion (o) d u ∧ ¬ReachCofinal u u ∧
      ∀ z, PinnedFrom d z u → z < r := by
  have M := local_first_pass_image_active hreg U Cap A D B J Early Rows H L V
  have N := local_first_image_unpinned hreg U A D B Early Rows H L V
  obtain ⟨u,pu,Q,Mu,NC,Old⟩ := least_compatible_source hreg U D.low V.strict
    (V.below.trans (H.left.le.trans B)) M
  refine ⟨u,pu,Q.reach,Mu,NC,?_⟩
  intro z P
  have zp := Old _ P
  have Pv := Q.inherit _ P
  rcases lt_trichotomy z r with h|h|h
  · exact h
  · exact (N (h ▸ Pv)).elim
  rcases L.site with E|Pin
  · exact (h.not_ge (zp.trans_eq E.symm)).elim
  have R := Pv.reach.lower zp V.strict.le
  exact (N (pinned_trans hreg (Pin.trim hreg h R) Pv)).elim

end

section

variable (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t κ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)

include hreg U Cap A D B J Early Rows H

/-- The first compatible source u reaches the image of r. As r
reaches the point immediately past the maximum reach of u, that
maximum has to drop. The finite repair at u protects the maximum,
since all of its pin origins are strictly below r. -/
theorem local_no_first_pass_image (L : FirstPass d p r n x y)
    (V : LeastImage p r (x i) v n x y) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,pu,Ru,Mu,N,Old⟩ := local_first_image_source hreg U Cap A D B J Early Rows H L V
  have rp := (L.compatible hreg).le
  have dr := (L.active hreg (local_surviving_parent_active hreg U Cap A D B J Early Rows H)).choose_spec.1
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
  obtain ⟨Pack⟩ := local_repair_from_rows_only hreg U Mu K KL Rl T (Lj.trans (H.roof.trans_lt H.bound))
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
      f z = z ∧ SourceRow (o) d (f z) t κ := by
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

theorem local_no_crossed_move (Y : j ≤ y i) : False := by
  obtain ⟨r,L⟩ := local_first_pass_exists hreg U Cap A D B J Early Rows H
  obtain ⟨v,V⟩ := local_first_pass_image hreg U Cap A D B J Early Rows H L Y
  exact local_no_first_pass_image hreg U Cap A D B J Early Rows H L V

theorem local_no_actual_move : False := by
  obtain ⟨a,v,_,V,Y,M,R,W⟩ := local_move_at_crossed_child hreg U Cap A D B J Early Rows H
  exact local_no_crossed_move hreg U Cap R M (V.trans B) J (fun _ h => Early _ (h.trans_le V))
    (fun _ h => Rows _ (h.trans_le V)) W Y

end

#print axioms local_first_pass_image
#print axioms local_first_pass_image_active
#print axioms local_first_image_unpinned
#print axioms local_first_image_source
#print axioms local_no_first_pass_image
#print axioms local_no_crossed_move
#print axioms local_no_actual_move

end LogicUnity.CrossRepo.JointPinsClosure
