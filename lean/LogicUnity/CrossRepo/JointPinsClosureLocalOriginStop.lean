import LogicUnity.CrossRepo.JointPinsClosureLocalStop

/-!
# Stops for pin origins below a bounded window

The argument of Dot’s RowsOnlyOriginStop factors through the local
restoration theorem since the offending point has reach ending before j.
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

theorem local_first_origin_stop_impossible_from_rows (U : QuietObstruction q d t δ) (Jκ : j < κ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (C : j ≤ c) (N : j < c ∨ ¬Step j)
    (BP : b ≤ p) (P : PinnedFrom d b r) (RJ : r < j) (PV : p < v) (V : Reach v r)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
    (Small : ∀ a < b, a ≤ p → PinnedFrom d a r → OriginStop (o) d p a r c)
    (Stops : ∀ a < v, p ≤ a → Reach a r → OriginStop (o) d p b a c)
    (Fail : ¬OriginStop (o) d p b v c) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have vj := (reach_le V).trans_lt RJ
  have Pbv := P.trim hreg (BP.trans_lt PV) V
  have Mb := P.start hreg D BP (PV.le.trans (reach_le V))
  have Mv := Pbv.active hreg Mb
  have pR := A.reach.lower PV.le vj.le
  have Q : ReachCofinal v v := by
    by_contra NC
    have No : ¬ReachCofinal v v := NC
    unfold ReachCofinal at NC
    push Not at NC
    obtain ⟨a,H,Last⟩ := NC
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
    have kj := le_of_not_gt (K.2 vj)
    have kc : k < c := kj.eq_or_lt.elim
      (fun e => e.trans_lt (N.resolve_right fun h => h ⟨_,e ▸ K⟩)) (fun e => e.trans_le C)
    have Dir := Pbv.pin.choose_spec.pull (reach_refl _) Pbv.lt K
    let F : Finset Ω := {b,v,k}
    have LF (z) (m : z ∈ F) : z < c := by
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      exacts [Pbv.lt.trans (K.lt.trans kc),K.lt.trans kc,kc]
    obtain ⟨G,s,f,Copy,_,g,R⟩ := first_origin_stop_failure_above hreg pR PV V Fail Stops LF H
    have E : f b = v := (reach_le R).eq_or_lt.resolve_right (fun L => Last _ g L R)
    have GP := Dir.map Copy.pos (Copy.subset (by simp [F])) (Copy.subset (by simp [F])) (Copy.subset (by simp [F]))
    exact No (E ▸ GP.cofinal (Copy.pos.mono _ (Copy.subset (by simp [F])) _ (Copy.subset (by simp [F])) Pbv.lt))
  obtain ⟨L,_,Lj,Room⟩ := A.room PV vj
  obtain ⟨l,T⟩ := bounded_reach_top (Room v PV le_rfl)
  have lj := (Room v PV le_rfl l T.1).trans_lt Lj
  have lt : l ≤ t := lj.le.trans B
  have Rvl : Reach v l := T.1
  have vl := reach_le Rvl
  obtain ⟨cut,_,cv,Tail⟩ := final_top_class hreg T
    (fun x g H w R => (Room _ g H _ R).trans Lj.le) PV
  obtain ⟨u,g,uv,Ru,NC,Inherit⟩ := compatible_child_cofinal hreg U (vj.le.trans B) Mv Q
    _ (max_lt cv PV)
  have cu := (le_max_left _ _).trans_lt g
  have pu := (le_max_right _ _).trans_lt g
  have bu := BP.trans_lt pu
  have du := P.low.trans bu
  have Mu := (ChainActive.before hreg (.inr Mv) Ru du.le).resolve_left du.ne'
  have uTop := Tail _ cu Ru
  have Ul : Reach u l := uTop.1
  have PU := A.reach.lower pu.le (uv.le.trans vj.le)
  have Pb := Pbv.trim hreg bu Ru
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder u
  have kv : k < v := (le_of_not_gt (K.2 uv)).lt_of_ne fun e => Q.no_step ⟨_,e ▸ K⟩
  obtain ⟨k₀,K₀⟩ := exists_covBy_of_noMaxOrder p
  have k₀u := le_of_not_gt (K₀.2 pu)
  obtain ⟨roof,Kroof⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨H,HL,HT⟩ := max_level hreg ((botElem_le hreg _).trans_lt du) uTop
  obtain ⟨Pack⟩ := local_repair_from_rows_only hreg U Mu K (kv.le.trans vl) Ul lt (lj.trans Jκ)
    (Rows _ (uv.trans vj) (no_step_of_reach Ru uv) Mu)
    (fun _ h => Rows _ (h.trans (uv.trans vj)))
    (c:=roof) H HL
  let Roots := Pack.test.filter (NeedsPin d u)
  have Origin (z) (m : z ∈ Roots) : PinnedFrom d z u :=
    ((Finset.mem_filter.mp m).2).elim id (fun h => (NC h.2).elim)
  let Low := Roots.filter (· < b)
  have LowPins (z) (m : z ∈ Low) : PinnedFrom d z r := by
    obtain ⟨Rm,Z⟩ := Finset.mem_filter.mp m
    have HO := Origin _ Rm
    exact pinned_trans hreg (HO.trim hreg Z Pb.reach) P
  have Supplies (z) (m : z ∈ Low) : OriginStop (o) d p z r c :=
    Small _ (Finset.mem_filter.mp m).2 ((Finset.mem_filter.mp m).2.le.trans BP) (LowPins _ m)
  let Tests := fun z => if h : z ∈ Low then (Supplies _ h).choose else ∅
  have TestSpec (z) (m : z ∈ Low) :
      (∀ z' ∈ Tests z, z' < c) ∧
      ∀ ⦃G s f⦄, AnchorCopy s (o) d p (Tests z) G f → Reach (f z) r → f z ≤ p := by
    simpa only [Tests,dif_pos m] using (Supplies _ m).choose_spec
  let succ (z : Ω) : Ω := (exists_covBy_of_noMaxOrder z).choose
  have SU (z) : z ⋖ succ z := (exists_covBy_of_noMaxOrder z).choose_spec
  let Base := {o,d,b,p,k₀,u,k,l} ∪ (Pack.test ∪ Roots.image succ)
  have BL (z) (m : z ∈ Base) : z ≤ l := by
    simp only [Base,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [botElem_le hreg _,du.le.trans (reach_le Ul),bu.le.trans (reach_le Ul),pu.le.trans (reach_le Ul),
      k₀u.trans (reach_le Ul),reach_le Ul,kv.le.trans vl,le_rfl,
      (Pack.test_range _ m).elim (HL _) (fun w => w.trans (kv.le.trans vl)),
      (Finset.mem_image.mp m).elim (fun z ⟨m,E⟩ =>
        E ▸ (le_of_not_gt ((SU z).2 (Origin _ m).lt)).trans (reach_le Ul))]
  have PL : Pack.test ⊆ Base := fun _ m => by simp [Base,m]
  let Set' := Base ∪ Low.biUnion Tests
  have LL (z) (m : z ∈ Set') : z < c := by
    rcases Finset.mem_union.mp m with m|m
    · exact (BL _ m).trans_lt (lj.trans_le C)
    obtain ⟨a,h,ma⟩ := Finset.mem_biUnion.mp m
    exact (TestSpec _ h).1 _ ma
  obtain ⟨G,s,f,Copy,Fb,fu,R,Top,Ftop⟩ := first_origin_stop_lowers_top hreg A BP P PV V RJ C N
    Fail Stops T LL uv
  have BG : Base ⊆ G := Finset.subset_union_left.trans Copy.subset
  have BC : Base ⊆ Set' := Finset.subset_union_left
  have dB : d ∈ Base := by simp [Base]
  have bB : b ∈ Base := by simp [Base]
  have pB : p ∈ Base := by simp [Base]
  have k₀B : k₀ ∈ Base := by simp [Base]
  have uB : u ∈ Base := by simp [Base]
  have kB : k ∈ Base := by simp [Base]
  have lB : l ∈ Base := by simp [Base]
  have Pos := Copy.pos.restrict BG
  have FL (z) (m : z ∈ Base) : f z ≤ l := (BL _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans Ftop.le) (fun e => (Pos.mono _ m _ lB e).le.trans Ftop.le)
  have Rd : Reach d b := (U.limit.reach hreg U.lt.le).2.lower P.low.le (BP.trans (PV.le.trans (vj.le.trans B)))
  have Fdv : Reach (f d) v := reach_trans (Pos.keep _ _ _ Rd (fun _ _ => ⟨dB,bB⟩)) R
  have Norm : PosCopy s d Base (restoreThrough d f) := by
    rcases Copy.base_low.eq_or_lt with X|X
    · have E (z) (m : z ∈ Base) : restoreThrough d f z = f z := by
        rcases le_or_gt z d with L|L
        · rcases L.eq_or_lt with e|e
          · subst z
            exact (if_pos le_rfl).trans X
          exact (if_pos e.le).trans (Pos.fix _ m e).symm
        exact if_neg L.not_ge
      exact ⟨fun _ m _ n h => (E _ m).trans_lt ((Pos.mono _ m _ n h).trans_eq (E _ n).symm),
        fun _ _ h => if_pos h.le,fun _ m => (E _ m).trans_lt (Pos.bound _ m),
        fun n x y e On => (Pos.keep _ _ _ e On).congr
          (fun _ r => (E _ (On _ r).1).symm) (fun _ r => (E _ (On _ r).2).symm)⟩
    have fv := Copy.base_high.trans_lt PV
    have Mf := (ChainActive.before hreg (.inr Mv) Fdv X.le).resolve_left X.ne'
    exact local_normalize_stop_base hreg U (lj.trans Jκ)
      ((U.limit.reach hreg U.lt.le).2.lower (D.low.trans (PV.le.trans vl)) lt)
      lt Pos (by simp [Base]) dB BL FL Mf (Rows _ (fv.trans vj) (no_step_of_reach Fdv fv) Mf)
  let f' := restoreThrough d f
  have Fold (z) (L : d < z) : f' z = f z := if_neg L.not_ge
  have FU : u ≤ f' u := (fu.trans (Pos.mono _ bB _ uB bu)).le.trans_eq (Fold _ du).symm
  have Fk := le_of_not_gt (K.2 (FU.trans_lt (Norm.mono _ uB _ kB K.lt)))
  have MarkLow (z) (m : z ∈ Base) (T : Compatible d z u) (M : AnyMotion (o) d z) (Z : z ≤ p) :
      z ≤ f z := by
    have Comp : Compatible d z p :=
      ⟨Z,T.reach.lower Z pu.le,fun x X => (T.inherit _ X).trim hreg (X.lt.trans_le Z) PU⟩
    exact Copy.origins _ (BC m) Comp M
  have Control (z) (m : z ∈ Pack.guard) : z ≤ f' z := by
    obtain ⟨T,M⟩ := Pack.guard_sound _ m
    have ZB := PL (Pack.guard_mem m)
    rw [Fold _ M.choose_spec.1]
    by_cases L : z ≤ p
    · exact MarkLow _ ZB T M L
    have bz := BP.trans_lt (lt_of_not_ge L)
    exact T.le.trans ((fu.trans (Pos.mono _ bB _ ZB bz)).le)
  have Transport (z) (m : z ∈ Roots) :
      z ≤ f' z ∧ (z < f' z → PinnedFrom d z (f' z)) ∧ SourceRow (o) d (f' z) t κ := by
    have O := Origin _ m
    have ZB := PL (Finset.mem_filter.mp m).1
    have Map := (O.pin.choose_spec.pull (reach_refl _) O.lt K).map Pos ZB uB kB
    have Cof := Map.cofinal (Pos.mono _ ZB _ uB O.lt)
    have Az := O.above hreg Mu
    have fD := D.low.trans_lt Fb
    have FM := (ChainActive.before hreg (.inr Mv) R fD.le).resolve_left fD.ne'
    have T' : z ≤ f z ∧ (z < f z → PinnedFrom d z (f z)) ∧ AnyMotion (o) d (f z) := by
      rcases lt_trichotomy z b with zb|rfl|bz
      · have zL : z ∈ Low := Finset.mem_filter.mpr ⟨m,zb⟩
        have Rzb : Reach z b := O.reach.lower zb.le bu.le
        have FRzb : Reach (f z) (f b) := Pos.keep _ _ _ Rzb (fun _ _ => ⟨ZB,bB⟩)
        have I : Tests z ⊆ Set' := fun _ m =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,zL,m⟩)
        have Fzp := (TestSpec _ zL).2 (Copy.restrict_left I) (reach_trans FRzb (reach_trans R V))
        have zp := zb.trans_le BP
        have Op := O.trim hreg zp PU
        have Kp := (Op.pin.choose_spec.pull (reach_refl _) Op.lt K₀).map Pos ZB pB k₀B
        have Mid := Kp.reach.lower Fzp Copy.anchor
        have fz := Copy.origins _ (BC ZB) (Compatible.origin hreg Op) Az
        exact ⟨fz,fun L => Op.trim hreg L Mid,
          (ChainActive.before hreg D Mid (O.low.trans_le fz).le).resolve_left
            (O.low.trans_le fz).ne'⟩
      · have F := Inherit _ O
        have Rise : PinnedFrom d z (f z) := by
          rcases (reach_le R).eq_or_lt with e|e
          · exact e.symm ▸ F
          exact F.trim hreg (BP.trans_lt Fb) R
        exact ⟨(BP.trans_lt Fb).le,fun _ => Rise,FM⟩
      have Vz := reach_trans O.reach Ru
      have Old := Pbv.trim hreg bz Vz
      have zs : succ z ∈ Base := by simp [Base,Finset.mem_image_of_mem succ m]
      have bF := (Old.pin.choose_spec.pull (reach_refl _) Old.lt (SU z)).map Pos bB ZB zs
      have Hf : f b < f z := Pos.mono _ bB _ ZB bz
      have First : PinnedFrom d z (f b) := by
        rcases (reach_le R).eq_or_lt with e|e
        · exact e.symm ▸ Inherit _ O
        exact (Inherit _ O).trim hreg (O.lt.trans fu) R
      have Second : PinnedFrom d (f b) (f z) := ⟨fD,Hf,_,bF⟩
      exact ⟨(O.lt.trans (fu.trans Hf)).le,fun _ => pinned_trans hreg First Second,Second.active hreg FM⟩
    have L := Fold _ O.low
    refine ⟨T'.1.trans_eq L.symm,?_,?_⟩
    · intro E
      exact L.symm ▸ T'.2.1 (E.trans_eq L)
    have fZ := (FL _ ZB).trans_lt lj
    exact L.symm ▸ Rows _ fZ Cof.no_step T'.2.2
  let g := restoreThrough k f'
  have Copy' : PosCopy s u H g := by
    refine ⟨fun _ m _ r => restore_order Norm.mono kB Fk _ (PL (Pack.contains m)) _ (PL (Pack.contains r)),
      fun _ _ e => if_pos (e.le.trans K.le),?_,?_⟩
    · intro z m
      rcases le_or_gt z k with L|L
      · exact (show g z = z from if_pos L).trans_lt (L.trans_lt (Fk.trans_lt (Norm.bound _ kB)))
      exact (show g z = f' z from if_neg L.not_ge).trans_lt (Norm.bound _ (PL (Pack.contains m)))
    intro n x y e On
    refine Pack.preserve (Norm.restrict PL) ?_ (if_pos le_rfl) Control ?_ ?_ e On ((HL _ (On _ le_rfl).2).trans_lt Kroof.lt)
    · intro z m
      unfold restoreThrough
      split
      exacts [BL _ (PL m),FL _ (PL m)]
    · intro z m N
      have T := Transport _ (Finset.mem_filter.mpr ⟨m,N⟩)
      exact ⟨T.1,T.2.1⟩
    · intro z m N
      exact (Transport _ (Finset.mem_filter.mpr ⟨m,N⟩)).2.2
  have Lf := HT _ (fun _ m => m) _ _ _ Copy' (fun _ _ L => if_pos (L.trans K.le))
  have Lk := kv.trans_le vl
  have Eq : g l = f l := (show g l = f' l from if_neg Lk.not_ge).trans (Fold _ (du.trans (K.lt.trans Lk)))
  exact Ftop.not_ge (Lf.trans_eq Eq)

theorem local_origin_stops_from_rows_only (U : QuietObstruction q d t δ) (Jκ : j < κ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (C : j ≤ c) (N : j < c ∨ ¬Step j)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
    (PJ : p ≤ r) (RJ : r < j) (BP : b ≤ p) (P : PinnedFrom d b r) :
    OriginStop (o) d p b r c := by
  classical
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_contra F
    obtain ⟨v,⟨PV,V,Fail⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
      {v | p ≤ v ∧ Reach v r ∧ ¬OriginStop (o) d p b v c} ⟨r,PJ,reach_refl _,F⟩
    have G := PV.lt_of_ne (fun e => Fail (e ▸ (origin_stop_at_anchor : OriginStop (o) d p b p c)))
    have Stops (a) (L : a < v) (Pa : p ≤ a) (R : Reach a r) : OriginStop (o) d p b a c :=
      of_not_not fun F => Min _ ⟨Pa,R,F⟩ L
    exact local_first_origin_stop_impossible_from_rows hreg U Jκ A D B C N BP P RJ G V Rows ih Stops Fail

#print axioms local_first_origin_stop_impossible_from_rows
#print axioms local_origin_stops_from_rows_only

end LogicUnity.CrossRepo.JointPinsClosure
