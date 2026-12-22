import LogicUnity.CrossRepo.JointPinsClosureLocalStop

/-!
# Exact protection of reached horizons in the bounded problem

The weak-base theorem handles Dot’s ParentHorizonTest and OutputHorizon
at the lower row cutoff. The test itself still controls arbitrary finite supports.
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

theorem local_parent_exact_first_class_horizon
    (U : QuietObstruction q d t δ) (Jκ : j < κ) (Yroof : j ≤ y n)
    (Pv : p < v) (Vj : v < j) (Bv : b < v)
    (M : AnyMotion (o) d v) (NC : ¬ReachCofinal v v)
    (Top : IsGreatest {z | Reach v z} l) (V : v < l) (Lj : l < j) (Lt : l ≤ t)
    (Room : ∀ z, p < z → z ≤ v → ∀ w, Reach z w → w < j)
    (First : ∀ a, p < a → PinnedFrom d a v → ¬IsGreatest {z | Reach a z} l)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
    (Root : ∀ z, Compatible d z v → AnyMotion (o) d z → LocalMarker d z n x y)
    (Past : ∀ z ≤ p, PinnedFrom d z v → z ≤ b)
    (Cap : ParentTest d p n x y (fun f => f d ≤ p ∧ f b ≤ p))
    (Old : ∀ a, p < a → PinnedFrom d a v → ∀ l, IsGreatest {z | Reach a z} l →
      ParentTest d p n x y (fun f => l ≤ f l)) :
    ParentTest d p n x y (fun f => l ≤ f l) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Rvl : Reach v l := Top.1
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have KL := le_of_not_gt (K.2 V)
  obtain ⟨roof,Kroof⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨F,FL,FT⟩ := max_level hreg ((botElem_le hreg _).trans_lt M.choose_spec.1) Top
  obtain ⟨Pack,_⟩ := local_weak_repair_from_rows_only hreg U M K KL Rvl Lt (Lj.trans Jκ)
    (Rows _ Vj (no_step_of_reach Rvl V) M) (fun _ L => Rows _ (L.trans Vj))
    (c:=roof) F FL
  let O := Pack.test.filter (NeedsPin d v)
  have Orig (a) (m : a ∈ O) : PinnedFrom d a v :=
    ((Finset.mem_filter.mp m).2).elim id (fun R => (NC R.2).elim)
  let OH := O.filter (p < ·)
  have ProofTop (a) (m : a ∈ OH) : ∃ l, IsGreatest {z | Reach a z} l :=
    bounded_reach_top (fun w R =>
      (Room a (Finset.mem_filter.mp m).2 (Orig a (Finset.mem_filter.mp m).1).lt.le w R).le)
  let Tl := fun a => if h : a ∈ OH then (ProofTop _ h).choose else l
  have TT (a) (m : a ∈ OH) : IsGreatest {z | Reach a z} (Tl a) := by
    simpa only [Tl,dif_pos m] using (ProofTop _ m).choose_spec
  have Hi (a) (m : a ∈ OH) : l < Tl a := by
    have Pin := Orig _ (Finset.mem_filter.mp m).1
    exact ((TT _ m).2 (reach_trans Pin.reach Rvl)).lt_of_ne (fun E =>
      First _ (Finset.mem_filter.mp m).2 Pin (E.symm ▸ TT _ m))
  have Tj (a) (m : a ∈ OH) : Tl a < j :=
    Room _ (Finset.mem_filter.mp m).2 (Orig _ (Finset.mem_filter.mp m).1).lt.le _ (TT _ m).1
  let Marks := insert v (Pack.guard ∪ O)
  have Mark (a) (m : a ∈ Marks) : ParentTest d p n x y (fun f => a ≤ f a) := by
    rcases Finset.mem_insert.mp m with rfl|m
    · exact ParentTest.of_local (Root _ (Compatible.refl _ _) M)
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨A,M'⟩ := Pack.guard_sound _ m
      exact ParentTest.of_local (Root _ A M')
    exact ParentTest.of_local (Root _ (Compatible.origin hreg (Orig _ m)) ((Orig _ m).above hreg M))
  obtain ⟨Controls,CL,CT⟩ := (Cap.and (simultaneous_parent_tests Mark)).and
    (simultaneous_parent_tests (S:=OH) (fun a A => Old _ (Finset.mem_filter.mp A).2
      (Orig _ (Finset.mem_filter.mp A).1) _ (TT _ A)))
  let Test := {o,d,v,k,l} ∪ Pack.test
  have TL (z) (m : z ∈ Test) : z ≤ l := by
    simp only [Test,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,M.choose_spec.1.le.trans V.le,V.le,KL,le_rfl,
      (Pack.test_range _ m).elim (FL _) (fun h => h.trans KL)]
  let G₀ := Test ∪ (Controls ∪ (OH.image Tl ∪ {b}))
  have GJ (z) (m : z ∈ G₀) : z < y n := by
    simp only [G₀,Finset.mem_union,Finset.mem_singleton] at m
    rcases m with m|m|m|rfl
    · exact (TL _ m).trans_lt (Lj.trans_le Yroof)
    · exact CL _ m
    · obtain ⟨a,ma,ea⟩ := Finset.mem_image.mp m
      exact ea ▸ ((Tj _ ma).trans_le Yroof)
    -- If b is relevant it is an earlier origin; b is supplied
    -- separately below as a constant bound on all capped origins.
    exact (Bv.trans (Vj.trans_le Yroof))
  refine ⟨G₀,GJ,?_⟩
  intro G f Resp P I Eq
  apply le_of_not_gt
  intro D
  obtain ⟨⟨⟨FD,Fb⟩,Marks'⟩,High⟩ := CT Resp P (fun _ m => I (by simp [G₀,m])) Eq
  have TG : Test ⊆ G := Finset.subset_union_left.trans I
  have TP : Pack.test ⊆ Test := Finset.subset_union_right
  have FG : F ⊆ Test := Pack.contains.trans TP
  have Pos := P.restrict TG
  have lT : l ∈ Test := by simp [Test]
  have vT : v ∈ Test := by simp [Test]
  have dT : d ∈ Test := by simp [Test]
  have kT : k ∈ Test := by simp [Test]
  have FH (z) (m : z ∈ Test) : f z ≤ l := ((TL _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le) (fun e => (Pos.mono _ m _ lT e).le)).trans D.le
  have Fv := Marks' _ (Finset.mem_insert_self _ _)
  have dv := FD.trans_lt Pv
  have RD : Reach (f d) v := (show Reach (f d) (f v) from Pos.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower M.choose_spec.1.le (V.le.trans Lt))
    (fun _ _ => ⟨dT,vT⟩)).lower dv.le Fv
  obtain ⟨g,Norm,Gd,GB,Eq⟩ := local_normalize_bottom_of_anchor_copy hreg U M V.le (Lj.trans Jκ) Lt RD dv
    (fun _ L A R => Rows _ (L.trans Vj) (no_step_of_reach R L) A) Pos (by simp [Test]) dT TL FH
  have Gv := Fv.trans_eq (Eq _ M.choose_spec.1).symm
  have Gk := le_of_not_gt (K.2 (Gv.trans_lt (Norm.mono _ vT _ kT K.lt)))
  have Guard (a) (m : a ∈ Pack.guard) : a ≤ g a :=
    (Marks' _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Eq _ (Pack.guard_sound _ m).2.choose_spec.1).symm
  have Origins (a) (m : a ∈ O) :
      a ≤ g a ∧ (a < g a → PinnedFrom d a (g a)) ∧ SourceRow (o) d (g a) t κ := by
    have Pin := Orig _ m
    have aT := TP (Finset.mem_filter.mp m).1
    have A' := Marks' _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ m))
    have E := Eq _ Pin.low
    have Ga := A'.trans_eq E.symm
    have dl := Pin.low.trans_le Ga
    have Rv : f a < v ∧ Reach (f a) v := by
      by_cases H : p < a
      · have hm : a ∈ OH := Finset.mem_filter.mpr ⟨m,H⟩
        have L' := High _ hm
        have Ra : Reach (f a) (f (Tl a)) := P.keep _ _ _
          (show Reach a (Tl a) from (TT _ hm).1)
          (fun _ _ => ⟨TG aT,I (by simp [G₀,Finset.mem_image_of_mem Tl hm])⟩)
        have Fa : f a < v := by
          apply lt_of_not_ge
          intro H
          exact (Hi _ hm).not_ge (Top.2 (reach_trans (Rvl.lower H (FH _ aT))
            (Ra.lower ((FH _ aT).trans (Hi _ hm).le) L')))
        exact ⟨Fa,Ra.lower Fa.le (V.le.trans ((Hi _ hm).le.trans L'))⟩
      have AB := Past _ (le_of_not_gt H) Pin
      have bG : b ∈ G := I (by simp [G₀])
      have Z := AB.eq_or_lt.elim (fun E => (congrArg f E).le)
        (fun E => (P.mono _ (TG aT) _ bG E).le)
      have Fa := (Z.trans Fb).trans_lt Pv
      have Ra : Reach (f a) (f v) := Pos.keep _ _ _ Pin.reach
        (fun _ _ => ⟨aT,vT⟩)
      exact ⟨Fa,Ra.lower Fa.le Fv⟩
    have Gf := E.trans_lt Rv.1
    have Rg : Reach (g a) v := E.symm ▸ Rv.2
    exact ⟨Ga,fun h => Pin.trim hreg h Rg,
      Rows _ (Gf.trans Vj) (no_step_of_reach Rg Gf)
        ((ChainActive.before hreg (.inr M) Rg dl.le).resolve_left dl.ne')⟩
  let f' := restoreThrough k g
  have Z : PosCopy (x n) v F f' := by
    refine ⟨fun _ m _ n h => restore_order Norm.mono kT Gk _ (FG m) _ (FG n) h,
      fun _ _ h => if_pos (h.le.trans K.le),?_,?_⟩
    · intro a m
      rcases le_or_gt a k with L|L
      · exact (show f' a = a from if_pos L).trans_lt (L.trans_lt (Gk.trans_lt (Norm.bound _ kT)))
      exact (show f' a = g a from if_neg L.not_ge).trans_lt (Norm.bound _ (FG m))
    intro n x y e On
    exact Pack.preserve (Norm.restrict TP) (fun _ m => GB _ (TP m)) Gd Guard
      (fun a m Need => let T := Origins a (Finset.mem_filter.mpr ⟨m,Need⟩); ⟨T.1,T.2.1⟩)
      (fun a m Need => (Origins a (Finset.mem_filter.mpr ⟨m,Need⟩)).2.2)
      e On ((FL _ (On _ le_rfl).2).trans_lt Kroof.lt)
  rcases KL.eq_or_lt with E|Lk
  · have H := Gk.trans_eq (Eq _ (M.choose_spec.1.trans K.lt)); exact D.not_ge (E ▸ H)
  have MarkLast := FT _ (fun _ m => m) _ _ _ Z (fun _ _ h => if_pos (h.trans K.le))
  have Last : l ≤ f l := MarkLast.trans_eq
    ((show f' l = g l from if_neg Lk.not_ge).trans (Eq _ (M.choose_spec.1.trans V)))
  exact D.not_ge Last

theorem local_exact_parent_protects_reached_horizons
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
    (H : ActualMove (o) d p j t κ n i x y) :
    ∀ v, p < v → v ≤ x i → Reach v (y i) → AnyMotion (o) d v →
      ∀ l, IsGreatest {z | Reach v z} l → ParentTest d p n x y (fun f => l ≤ f l) := by
  classical
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro PV VX R M l Top
    have Vj := VX.trans_lt H.left
    have Vl := (VX.trans_lt H.move).trans_le (Top.2 R)
    obtain ⟨roof,_,CJ,Room⟩ := A.room PV Vj
    have Lj := (Room _ PV le_rfl _ Top.1).trans_lt CJ
    by_cases Shared : ∃ z, p < z ∧ z < v ∧ Compatible d z v ∧ IsGreatest {w | Reach z w} l
    · obtain ⟨z,PZ,ZV,C,T⟩ := Shared
      have Dz := D.low.trans_lt PZ
      have Mz := (ChainActive.before hreg (.inr M) C.reach Dz.le).resolve_left Dz.ne'
      exact ih _ ZV PZ (ZV.le.trans VX) (reach_trans C.reach R) Mz _ T
    have NC : ¬ReachCofinal v v := by
      intro Q
      have Room' (z) (Dz : d < z) (ZV : z ≤ v) (w) (W : Reach z w) :=
        U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans Dz).le
          (ZV.trans (Vj.le.trans B))) W)
      obtain ⟨cut,_,CV,Tail⟩ := final_top_class hreg Top Room' M.choose_spec.1
      obtain ⟨z,L,ZV,Rz,_,Inh⟩ := compatible_child_cofinal hreg U (Vj.le.trans B) M Q _ (max_lt PV CV)
      exact Shared ⟨z,(le_max_left _ _).trans_lt L,ZV,⟨ZV.le,Rz,Inh⟩,
        Tail _ ((le_max_right _ _).trans_lt L) Rz⟩
    have Cap : ParentTest d p n x y (fun f => f d ≤ p ∧ f p ≤ p) := by
      let F : Finset Ω := {d,p}
      refine ⟨F,?_,?_⟩
      · intro z m
        simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl|rfl
        exacts [(D.low.trans_lt PV).trans (Vj.trans_le H.roof),PV.trans (Vj.trans_le H.roof)]
      intro G f Resp Pos I Eq
      refine ⟨?_,Eq.le⟩
      rcases D.low.eq_or_lt with E|E
      · exact ((congrArg f E).trans Eq).le
      exact ((Pos.mono _ (I (by simp [F])) _ (I (by simp [F])) E).trans_eq Eq).le
    have Root (z) (C : Compatible d z v) (Z : AnyMotion (o) d z) : LocalMarker d z n x y :=
      ordinary_mark_implies_local (actual_move_marks_every_active_source_reaching_output hreg Rows H
        (C.le.trans VX) Z (reach_trans C.reach R)).here
    exact local_parent_exact_first_class_horizon hreg U (H.roof.trans_lt H.bound) H.roof PV Vj PV M NC Top Vl Lj (Lj.le.trans B)
      (fun _ P L _ R => (Room _ P L _ R).trans_lt CJ)
      (fun a Pa P T => Shared ⟨a,Pa,P.lt,Compatible.origin hreg P,T⟩)
      Rows Root (fun _ L _ => L) Cap
      (fun a Pa P L T => ih _ P.lt Pa (P.lt.le.trans VX) (reach_trans P.reach R)
        (P.above hreg M) _ T)

theorem local_exact_parent_protects_landing_source
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
    (H : ActualMove (o) d p j t κ n i x y)
    (PM : p ≤ m) (M : ChainActive (o) d m) (MX : m ≤ x i)
    (XR : x i < r) (Mr : ReachParent m r) (RY : Reach r (y i)) :
    ParentTest d p n x y (fun f => f m = m) := by
  classical
  rcases PM.eq_or_lt with E|PM
  · subst m
    exact ⟨∅,by simp,fun {_ _} _ _ _ Eq => Eq⟩
  have Mm := M.resolve_left (D.low.trans_lt PM).ne'
  have Mj := MX.trans_lt H.left
  have YM := reach_trans Mr.reach RY
  obtain ⟨roof,_,CJ,Room⟩ := A.room PM Mj
  obtain ⟨l,Top⟩ := bounded_reach_top (fun w R => ((Room _ PM le_rfl _ R).trans_lt CJ).le)
  have Lj := (Room _ PM le_rfl _ Top.1).trans_lt CJ
  have Ly := Top.2 YM
  have Mark := (actual_move_marks_every_active_source_reaching_output hreg Rows H MX Mm YM).here
  obtain ⟨F,FL,FT⟩ := (local_exact_parent_protects_reached_horizons hreg U A D B Rows H
    _ PM MX YM Mm _ Top).and (ParentTest.of_local (p:=p) (ordinary_mark_implies_local Mark))
  let G := {m,l,y i} ∪ F
  refine ⟨G,?_,?_⟩
  · intro z a
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with (rfl|rfl|rfl)|a
    exacts [Mj.trans_le H.roof,Lj.trans_le H.roof,H.row.shape.right _ _ H.index le_rfl,FL _ a]
  intro S f Resp Pos I Eq
  have ⟨Hl,Hm⟩ := FT Resp Pos (Finset.subset_union_right.trans I) Eq
  have Xm := (Pos.mono _ (I (by simp [G])) _ (I (by simp [G]))
    (MX.trans_lt H.move)).trans_eq (Resp.pin _ H.index.le (I (by simp [G])))
  have Rl : Reach (f m) (f l) := Pos.keep _ _ _ (show Reach m l from Top.1)
    (fun _ _ => ⟨I (by simp [G]),I (by simp [G])⟩)
  have Rr := Rl.lower (Xm.trans XR).le ((reach_le RY).trans (Ly.trans Hl))
  exact (le_of_not_gt (fun L => Mr.gap _ L (Xm.trans XR) Rr)).antisymm Hm

#print axioms local_parent_exact_first_class_horizon
#print axioms local_exact_parent_protects_reached_horizons
#print axioms local_exact_parent_protects_landing_source

end LogicUnity.CrossRepo.JointPinsClosure
