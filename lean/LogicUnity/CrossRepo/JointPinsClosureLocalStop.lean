import LogicUnity.CrossRepo.JointPinsClosureLocalLevel

/-!
# Stops below a child only use source rows below it

Localizes Dot’s GeometryStopRepair and GeometryOriginCap. The full
ambient quiet obstruction is used at the old height. Every repair
horizon lies strictly before j by the parent gap.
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

theorem local_normalize_stop_base (U : QuietObstruction q d t δ)
    (Lκ : l < κ) (Top : Reach d l) (T : l ≤ t) (P : PosCopy s d F f)
    (_O : o ∈ F) (D : d ∈ F) (L : ∀ z ∈ F, z ≤ l) (V : ∀ z ∈ F, f z ≤ l)
    (M : AnyMotion (o) d (f d)) (R : SourceRow (o) d (f d) t κ) :
    PosCopy s d F (restoreThrough d f) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Rise : d < f d := M.choose_spec.1
  have No : ¬AnyMotion (o) d d := fun e => lt_irrefl _ e.choose_spec.1
  have J := (RowGuard.base U).restrict le_rfl Top (T.trans_lt U.base.bound) T (.inl rfl)
    No
  obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder l
  have Fix := J.fix_below hreg U T c (fun _ L => Cc.le_of_lt L)
  refine ⟨restore_order P.mono D Rise.le,fun _ _ p => if_pos p.le,?_,?_⟩
  · intro z m
    rcases le_or_gt z d with E|E
    · exact (show restoreThrough d f z = z from if_pos E).trans_lt
        (E.trans_lt (Rise.trans (P.bound _ D)))
    exact (show restoreThrough d f z = f z from if_neg E.not_ge).trans_lt (P.bound _ m)
  intro n x y e m
  have V' := (m _ le_rfl).2
  exact local_keep_at_plain_root hreg U J T e m P Lκ D D D Rise.le
    M R (L _ V') (V _ V') ((L _ V').trans_lt Cc.lt) Fix

theorem local_normalize_bottom_of_anchor_copy
    {F : Finset Ω} {s : Ω} {f : Ω → Ω}
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d v) (V : v ≤ l) (Lκ : l < κ)
    (T : l ≤ t) (R : Reach (f d) v) (D : f d < v)
    (Rows : SourceRowsBefore (o) d v t κ)
    (P : PosCopy s d F f) (O : o ∈ F) (DF : d ∈ F)
    (L : ∀ z ∈ F, z ≤ l) (FL : ∀ z ∈ F, f z ≤ l) :
    ∃ g, PosCopy s d F g ∧ g d ≤ d ∧
      (∀ z ∈ F, g z ≤ l) ∧ (∀ z, d < z → g z = f z) := by
  classical
  rcases le_or_gt (f d) d with q|q
  · exact ⟨f,P,q,FL,fun _ _ => rfl⟩
  have M' := (ChainActive.before hreg (.inr M) R q.le).resolve_left q.ne'
  have Norm := local_normalize_stop_base hreg U Lκ
    ((U.limit.reach hreg U.lt.le).2.lower (M.choose_spec.1.le.trans V) T)
    T P O DF L FL M' (Rows D M' R)
  refine ⟨restoreThrough d f,Norm,(if_pos le_rfl : restoreThrough d f d = d).le,?_,
    fun _ L => if_neg L.not_ge⟩
  intro z m
  unfold restoreThrough
  split
  exacts [L _ m,FL _ m]

theorem local_source_relative (U : QuietObstruction q d t δ)
    (D : SourceGeometry (o) d p j t κ l) (Lκ : l < κ) (G : d ≤ p)
    (N : ¬AnyMotion (o) d j) : RelativeBlock j l l := by
  have h := G.trans_lt D.parent.lt
  have T := D.row.ordinary hreg N h
  exact (T.local_control hreg U h N D.top.1 D.bound Lκ).last_test hreg
    ((botElem_le hreg _).trans_lt h) D.longer.le D.top

theorem local_first_geometry_stop_failure_is_moving (U : QuietObstruction q d t δ) (Jκ : j < κ)
    (A : ReachParent p j) (D : ChainActive (o) d p) (pv : p < v) (V : v < j) (B : j ≤ t)
    (C : j ≤ c) (N : j < c ∨ ¬Step j) (E : EarlierSourceGeometry (o) d j t κ)
    (Fail : ¬ChainStop d p v c) (Earlier : ∀ a < v, p ≤ a → ChainStop d p a c) :
    AnyMotion (o) d v := by
  classical
  by_contra H
  have dv := D.low.trans_lt pv
  have R := A.reach.lower pv.le V.le
  have L := (U.limit.reach hreg U.lt.le).2.lower dv.le (V.le.trans B)
  have nz : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨u,M⟩ := moving_maximum hreg nz L
  have Y : p ≤ u := D.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := (reach_le M.reaches).lt_of_ne fun e => H
    (e ▸ M.moves (dv.trans_eq e.symm))
  obtain ⟨b,G,F,T⟩ := first_reaching X
  have AU : ReachParent u b := ⟨G,M.reaches.lower G.le (reach_le T),F⟩
  have Uu : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  have Nb : ¬AnyMotion (o) d b := fun Q => G.not_ge (M.greatest _ T Q)
  have Vb := (reach_le T).trans_lt V
  have SU := Earlier _ X Y
  by_cases Sb : Step b
  · have Bv := (reach_le T).eq_or_lt.resolve_right fun H => no_step_of_reach T H Sb
    subst v
    exact Fail (SU.step hreg U Uu.low AU Sb V B C N)
  obtain ⟨l,Child⟩ := E _ Vb Sb _ Uu AU
  have lj : l < j := lt_of_not_ge fun X => A.gap _ (Y.trans_lt AU.lt) Vb ((show Reach b l from Child.top.1).lower Vb.le X)
  have Rel := local_source_relative hreg U Child (lj.trans Jκ) Uu.low Nb
  exact Fail (SU.branch hreg U Uu.low AU T Child.top lj B C N
    (.of_relative (Uu.low.trans_lt AU.lt) Child.longer.le Rel))

theorem local_no_first_geometry_stop_of_nonstep_rows
    (U : QuietObstruction q d t δ) (Jκ : j < κ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (pv : p < v) (V : v < j) (B : j ≤ t)
    (C : j ≤ c) (N : j < c ∨ ¬Step j) (Earlier : EarlierSourceGeometry (o) d j t κ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
    (Fail : ¬ChainStop d p v c) (Stops : ∀ a < v, p ≤ a → ChainStop d p a c)
    (T : IsGreatest {z | Reach v z} l) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have M := local_first_geometry_stop_failure_is_moving hreg U Jκ A D pv V B C N Earlier Fail Stops
  have Q := first_moving_stop_failure_is_cofinal hreg U A pv V B C N M Fail Stops
  obtain ⟨L,_,Lj,Room⟩ := A.room pv V
  have lj := (Room v pv le_rfl l T.1).trans_lt Lj
  have lt : l ≤ t := lj.le.trans B
  have Rvl : Reach v l := T.1
  have vl := reach_le Rvl
  obtain ⟨cut,_,cv,Tail⟩ := final_top_class hreg T
    (fun x g H w R => (Room _ g H _ R).trans Lj.le) pv
  obtain ⟨u,g,uv,Ru,NC,Inherit⟩ := compatible_child_cofinal hreg U (V.le.trans B) M Q
    _ (max_lt cv pv)
  have cu := (le_max_left _ _).trans_lt g
  have pu := (le_max_right _ _).trans_lt g
  have du := D.low.trans_lt pu
  have Mu := (ChainActive.before hreg (.inr M) Ru du.le).resolve_left du.ne'
  have uTop := Tail _ cu Ru
  have Ul : Reach u l := uTop.1
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder u
  have kv : k < v := (le_of_not_gt (K.2 uv)).lt_of_ne fun e => Q.no_step ⟨_,e ▸ K⟩
  obtain ⟨roof,Kroof⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨H,HL,HT⟩ := max_level hreg ((botElem_le hreg _).trans_lt du) uTop
  obtain ⟨Pack⟩ := local_repair_from_rows_only hreg U Mu K (kv.le.trans vl) Ul lt (lj.trans Jκ) (Rows _ (uv.trans V) (no_step_of_reach Ru uv) Mu)
    (fun _ h => Rows _ (h.trans (uv.trans V)))
    (c:=roof) H HL
  let Origins := Pack.test.filter (NeedsPin d u)
  have Origin (z) (m : z ∈ Origins) : PinnedFrom d z u :=
    ((Finset.mem_filter.mp m).2).elim id (fun h => (NC h.2).elim)
  have MA (z) (m : z ∈ Origins) : AnyMotion (o) d z := (Origin _ m).above hreg Mu
  let succ (z : Ω) : Ω := (exists_covBy_of_noMaxOrder z).choose
  have SU (z) : z ⋖ succ z := (exists_covBy_of_noMaxOrder z).choose_spec
  have su (z) (m : z ∈ Origins) := le_of_not_gt ((SU z).2 (Origin _ m).lt)
  let Base := {o,d,u,k,l} ∪ (Pack.test ∪ Origins.image succ)
  have BL (z) (m : z ∈ Base) : z ≤ l := by
    simp only [Base,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [botElem_le hreg _,du.le.trans (reach_le Ul),reach_le Ul,kv.le.trans vl,le_rfl,
      (Pack.test_range _ m).elim (HL _) (fun w => w.trans (kv.le.trans vl)),
      (Finset.mem_image.mp m).elim (fun z ⟨m,e⟩ => e ▸ (su z m).trans (reach_le Ul))]
  have PL : Pack.test ⊆ Base := fun _ m => by simp [Base,m]
  have LL (z) (m : z ∈ Base) : z < c := (BL _ m).trans_lt (lj.trans_le C)
  obtain ⟨G,s,f,FB,P,PD,fa,R,Top,Ftop⟩ := first_failed_stop_lowers_own_top hreg U A D.low pv V B C N
    Fail Stops T LL uv
  have uB : u ∈ Base := by simp [Base]
  have kB : k ∈ Base := by simp [Base]
  have dB : d ∈ Base := by simp [Base]
  have lB : l ∈ Base := by simp [Base]
  have Pos := P.restrict FB
  have FL (z) (m : z ∈ Base) : f z ≤ l := (BL _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans Ftop.le) (fun e => (Pos.mono _ m _ lB e).le.trans Ftop.le)
  have df := D.low.trans_lt PD
  have Mf := (ChainActive.before hreg (.inr M) R df.le).resolve_left df.ne'
  have fNC := ((QuietObstruction.direct hreg U (Mu.choose_spec.trim K) (kv.le.trans (vl.trans lt))).map
    Pos dB uB kB).cofinal (Pos.mono _ dB _ uB du)
  have Norm := local_normalize_stop_base hreg U (lj.trans Jκ) ((U.limit.reach hreg U.lt.le).2.lower (D.low.trans (pv.le.trans vl)) lt)
    lt Pos (by simp [Base]) dB BL FL Mf (Rows _ ((reach_le R).trans_lt V) fNC.no_step Mf)
  let f' := restoreThrough d f
  have Same (z) (L : d < z) : f' z = f z := if_neg L.not_ge
  have Fc : u ≤ f' u := (fa.trans (Pos.mono _ dB _ uB du)).le.trans_eq (Same _ du).symm
  have Guard : ∀ z ∈ Pack.guard, z ≤ f' z := by
    intro z m
    have H := Pack.guard_sound _ m
    rw [Same _ H.2.choose_spec.1]
    exact H.1.le.trans (fa.trans (Pos.mono _ dB _ (PL (Pack.guard_mem m)) H.2.choose_spec.1)).le
  have Propagate (z) (Z : z ∈ Origins) :
      z ≤ f' z ∧ PinnedFrom d z (f' z) := by
    have E := Origin _ Z
    have za := (Finset.mem_filter.mp Z).1
    have zB := PL za
    have ds : d < f z := df.trans (Pos.mono _ dB _ zB E.low)
    have za' := E.lt.trans fa
    have Fz := Pos.mono _ dB _ zB E.low
    have Bz := za'.trans Fz
    have zs : succ z ∈ Base := by simp [Base,Finset.mem_image_of_mem succ Z]
    have Pin := (QuietObstruction.direct hreg U ((MA _ Z).choose_spec.trim (SU z))
      ((su _ Z).trans ((reach_le Ul).trans lt))).map Pos dB zB zs
    have First : PinnedFrom d z (f d) := by
      rcases (reach_le R).eq_or_lt with E'|E'
      · exact E'.symm ▸ Inherit _ E
      exact (Inherit _ E).trim hreg za' R
    have Second : PinnedFrom d (f d) (f z) := ⟨df,Fz,_,Pin⟩
    have Rise := pinned_trans hreg First Second
    exact ⟨Bz.le.trans_eq (Same _ E.low).symm,(Same _ E.low).symm ▸ Rise⟩
  have OM : OriginMoves d u Pack.test f' := by
    intro z m H
    have E := Propagate _ (Finset.mem_filter.mpr ⟨m,H⟩)
    exact ⟨E.1,fun _ => E.2⟩
  have RI : RowsAtImages (o) d u t κ Pack.test f' := by
    intro z m H
    have E := Propagate _ (Finset.mem_filter.mpr ⟨m,H⟩)
    have Bz := E.2.low.trans E.2.lt
    have Fz : f' z ≤ l := by
      rw [Same _ E.2.low]
      exact FL _ (PL m)
    have A := Origin _ (Finset.mem_filter.mpr ⟨m,H⟩)
    have G := (A.pin.choose_spec.pull (reach_refl _) A.lt K).map Pos (PL m) uB kB
    have C := G.cofinal (Pos.mono _ (PL m) _ uB A.lt)
    exact Rows _ (Fz.trans_lt lj) ((Same _ A.low).symm ▸ C.no_step) (E.2.active hreg (A.above hreg Mu))
  have F'L (z) (m : z ∈ Pack.test) : f' z ≤ l := by
    unfold f' restoreThrough
    split
    exacts [BL _ (PL m),FL _ (PL m)]
  have Fk : k ≤ f' k := le_of_not_gt (K.2 (Fc.trans_lt (Norm.mono _ uB _ kB K.lt)))
  let g' := restoreThrough k f'
  have Copy : PosCopy s u H g' := by
    refine ⟨fun _ m _ r => restore_order Norm.mono kB Fk _ (PL (Pack.contains m)) _ (PL (Pack.contains r)),
      fun _ _ p => if_pos (p.le.trans K.le),?_,?_⟩
    · intro z m
      rcases le_or_gt z k with L|L
      · exact (show g' z = z from if_pos L).trans_lt (L.trans_lt (Fk.trans_lt (Norm.bound _ kB)))
      exact (show g' z = f' z from if_neg L.not_ge).trans_lt (Norm.bound _ (PL (Pack.contains m)))
    intro n x y e On
    exact Pack.preserve (Norm.restrict PL) F'L (if_pos le_rfl) Guard OM RI e On ((HL _ (On _ le_rfl).2).trans_lt Kroof.lt)
  have Rl := HT _ (fun _ m => m) _ _ _ Copy (fun _ _ L => if_pos (L.trans K.le))
  have Lk := kv.trans_le vl
  have Eq : g' l = f l := (show g' l = f' l from if_neg Lk.not_ge).trans (Same _ (du.trans (K.lt.trans Lk)))
  exact Ftop.not_ge (Rl.trans_eq Eq)

theorem local_geometry_stops_at_every_earlier_output (U : QuietObstruction q d t δ) (Jκ : j < κ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceGeometry (o) d j t κ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
    (P : p ≤ v) (V : v < j) (C : j ≤ c) (N : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  classical
  by_contra Fail
  obtain ⟨v,⟨pv,V,Fail⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | p ≤ v ∧ v < j ∧ ¬ChainStop d p v c} ⟨v,P,V,Fail⟩
  have pv' := pv.lt_of_ne fun e => Fail (e ▸ ChainStop.base d p c)
  have Stops (a) (L : a < v) (H : p ≤ a) : ChainStop d p a c :=
    of_not_not fun F => Min _ ⟨H,L.trans V,F⟩ L
  obtain ⟨L,_,_,Room⟩ := A.room pv' V
  obtain ⟨l,T⟩ := bounded_reach_top (Room v pv' le_rfl)
  exact local_no_first_geometry_stop_of_nonstep_rows hreg U Jκ A D pv' V B C N Earlier Rows Fail Stops T

#print axioms local_normalize_stop_base
#print axioms local_normalize_bottom_of_anchor_copy
#print axioms local_source_relative
#print axioms local_first_geometry_stop_failure_is_moving
#print axioms local_no_first_geometry_stop_of_nonstep_rows
#print axioms local_geometry_stops_at_every_earlier_output

end LogicUnity.CrossRepo.JointPinsClosure
