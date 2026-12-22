import LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorCompress
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitWeakBandRepair DotJointPinsReachLimitWeakBandLower
open DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitPivot DotJointPinsReachLimitStopFrontier
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p r j q t δ v l c w : Ω}

include hreg in
theorem compress_before_first_cluster_bound
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (B : j ≤ t)
    (D : d ≤ p) (Pivot : SourcePivot d p c r) (CJ : c ≤ j) (rv : r < v) (VC : v < c)
    (M : AnyMotion (o) d v) (Q : ReachCofinal v v)
    (Top : IsGreatest {z | Reach v z} l) (R : Reach v w) (VW : v < w)
    (Earlier : EarlierSourceTests (o) d v t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Old : ∀ a, r < a → a < v → Reach a v → AnyMotion (o) d a → AnchoredBefore d r a j)
    (Y : ClusterBound d r v w j)
    (N : ∀ z, v ≤ z → z < w → ¬ClusterBound d r v z j)
    {F : Finset Ω} (L : ∀ z ∈ F, z ≤ w) :
    ∃ s f, PosCopy s v F f ∧ v ≤ f w ∧ f w ≤ l ∧ ∀ z ∈ F, z < w → f z < v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have vj := VC.trans_le CJ
  have pv := Pivot.low.trans_lt rv
  obtain ⟨l₀,_,LJ,Room⟩ := A.room pv vj
  have lj := (Room v pv le_rfl l Top.1).trans_lt LJ
  have lt := lj.le.trans B
  have Rvl : Reach v l := Top.1
  have WL := Top.2 R
  have vl := reach_le Rvl
  obtain ⟨cut,_,cv,Tail⟩ := final_top_class hreg Top
    (fun a g H w T => (Room _ g H _ T).trans LJ.le) pv
  let S := insert (max r cut) (F.filter (· < v))
  have SNon := Finset.insert_nonempty (max r cut) (F.filter (· < v))
  have Ls : S.max' SNon < v := (Finset.mem_insert.mp (S.max'_mem SNon)).elim
    (fun e => e.trans_lt (max_lt rv cv)) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨u,gu,uv,Ru,NC,Inherit⟩ := compatible_child_cofinal hreg U (vj.le.trans B) M Q _ Ls
  have Su := (S.le_max' _ (Finset.mem_insert_self _ _)).trans_lt gu
  have ru := (le_max_left _ _).trans_lt Su
  have cu := (le_max_right _ _).trans_lt Su
  have dr := D.trans Pivot.low
  have du := dr.trans_lt ru
  have Mu := (ChainActive.before hreg (.inr M) Ru du.le).resolve_left du.ne'
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder u
  have kv : k < v := (le_of_not_gt (K.2 uv)).lt_of_ne fun e => Q.no_step ⟨_,e ▸ K⟩
  have UTop := Tail _ cu Ru
  have Ul : Reach u l := UTop.1
  obtain ⟨roof,Kroof⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨Pack,PG⟩ := pivot_band_repair_from_rows hreg Pivot U ru (uv.trans VC) Mu K (kv.le.trans vl)
    Ul lt (Rows _ (uv.trans vj) (no_step_of_reach Ru uv) Mu) (fun _ L => Rows _ (L.trans (uv.trans vj)))
    (fun _ L => Earlier _ (L.trans uv)) (c:=roof) F (fun _ m => (L _ m).trans WL)
  let O := Pack.test.filter (NeedsPin d u)
  have Orig (a) (m : a ∈ O) : PinnedFrom d a u :=
    ((Finset.mem_filter.mp m).2).elim id (fun E => (NC E.2).elim)
  let Land := insert u (Pack.guard ∪ O)
  have LM (a) (m : a ∈ Land) : AnchoredBefore d r a j := by
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Old _ ru uv Ru Mu
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨G,A⟩ := Pack.guard_sound _ m
      exact Old _ (PG _ m) (G.le.trans_lt uv) (reach_trans G.reach Ru) A
    have P := Orig _ m
    exact Old _ (pivot_later_source hreg Pivot P ru (uv.trans VC)) (P.lt.trans uv)
      (reach_trans P.reach Ru) (P.above hreg Mu)
  obtain ⟨H,HL,HT⟩ := simultaneous_anchors_before Land LM
  obtain ⟨G₀,BoundG,GT⟩ := Y
  let T := insert v (F.filter (· < w))
  have TN := Finset.insert_nonempty v (F.filter (· < w))
  let z := T.max' TN
  have vz : v ≤ z := T.le_max' _ (Finset.mem_insert_self _ _)
  have zw : z < w := (Finset.mem_insert.mp (T.max'_mem TN)).elim
    (fun e => e.trans_lt VW) (fun h => (Finset.mem_filter.mp h).2)
  let Base := {o,d,u,k,v,z,w} ∪ Pack.test
  have BL (a) (m : a ∈ Base) : a ≤ w := by
    simp only [Base,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,du.le.trans (uv.le.trans VW.le),uv.le.trans VW.le,
      kv.le.trans VW.le,VW.le,zw.le,le_rfl,(Pack.test_range _ m).elim (L _) (fun g => g.trans (kv.le.trans VW.le))]
  let Set' := Base ∪ (H ∪ G₀)
  have LL (a) (m : a ∈ Set') : a < j := by
    simp only [Set',Finset.mem_union] at m
    rcases m with m|m|m
    exacts [(BL _ m).trans_lt (WL.trans_lt lj),HL _ m,BoundG _ m]
  obtain ⟨s,f,Pos,FD,FR,Fz⟩ := no_clusterBound (N _ vz zw) LL
  have BC : Base ⊆ Set' := Finset.subset_union_left
  have PB : Pack.test ⊆ Base := Finset.subset_union_right
  have FB := Pack.contains.trans PB
  have Pos₀ := Pos.restrict BC
  have fw := GT (fun _ m => by simp [Set',m]) Pos FD FR
  have Mark (a) (m : a ∈ Land) := HT (fun _ m => by simp [Set',m]) Pos FD FR a m
  have dB : d ∈ Base := by simp [Base]
  have uB : u ∈ Base := by simp [Base]
  have kB : k ∈ Base := by simp [Base]
  have vB : v ∈ Base := by simp [Base]
  have zB : z ∈ Base := by simp [Base]
  have wB : w ∈ Base := by simp [Base]
  have fu := Mark _ (Finset.mem_insert_self _ _)
  have fv : f v < v := vz.eq_or_lt.elim (fun e => (congrArg f e).trans_lt Fz)
    (fun e => (Pos₀.mono _ vB _ zB e).trans Fz)
  have Rf : Reach (f v) (f w) := Pos₀.keep _ _ _ R (fun _ _ => ⟨vB,wB⟩)
  have Fv := Tail _ (cu.trans_le fu |>.trans (Pos₀.mono _ uB _ vB uv)) (Rf.lower fv.le fw)
  have FW := Fv.2 Rf
  have FL (a) (m : a ∈ Base) : f a ≤ l := ((BL _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le) (fun e => (Pos₀.mono _ m _ wB e).le)).trans FW
  have FDv : f d < v := FD.trans_lt rv
  have RD : Reach (f d) v := (show Reach (f d) (f w) from Pos₀.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (dr.trans (rv.le.trans VW.le)) (WL.trans lt))
    (fun _ _ => ⟨dB,wB⟩)).lower FDv.le fw
  obtain ⟨g,Norm,Gd,GB,Eq⟩ := normalize_bottom_of_anchor_copy hreg U M vl lt RD FDv
    (fun _ L A R => Rows _ (L.trans vj) (no_step_of_reach R L) A)
    Pos₀ (by simp [Base]) dB (fun _ m => (BL _ m).trans WL) FL
  have wEq := Eq _ (dr.trans_lt (rv.trans VW))
  have Fu := fu.trans_eq (Eq _ du).symm
  have Fk := le_of_not_gt (K.2 (Fu.trans_lt (Norm.mono _ uB _ kB K.lt)))
  have Guard (a) (m : a ∈ Pack.guard) : a ≤ g a :=
    (Mark _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Eq _ (Pack.guard_sound _ m).2.choose_spec.1).symm
  have Origins (a) (m : a ∈ O) :
      a ≤ g a ∧ (a < g a → PinnedFrom d a (g a)) ∧ SourceRow (o) d (g a) t δ := by
    have Pin := Orig _ m
    have aB := PB (Finset.mem_filter.mp m).1
    have aF := (Mark _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ m))).trans_eq (Eq _ Pin.low).symm
    have Av := (Eq _ Pin.low).trans_lt ((Pos₀.mono _ aB _ vB (Pin.lt.trans uv)).trans fv)
    have Ta : Reach (g a) (g w) := Norm.keep _ _ _ (reach_trans (reach_trans Pin.reach Ru) R)
      (fun _ _ => ⟨aB,wB⟩)
    have Ra := Ta.lower Av.le (fw.trans_eq wEq.symm)
    have df := Pin.low.trans_le aF
    exact ⟨aF,fun h => (Inherit _ Pin).trim hreg h Ra,
      Rows _ (Av.trans vj) (no_step_of_reach Ra Av)
        ((ChainActive.before hreg (.inr M) Ra df.le).resolve_left df.ne')⟩
  let g' := restoreThrough k g
  have KEq : g' w = f w := (show g' w = g w from if_neg (kv.trans VW).not_ge).trans wEq
  refine ⟨s,g',⟨fun _ m _ p h => restore_order Norm.mono kB Fk _ (FB m) _ (FB p) h,?_,?_,?_⟩,
    fw.trans_eq KEq.symm,KEq.le.trans FW,?_⟩
  · intro a m h
    exact if_pos ((S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,h⟩))).trans (gu.le.trans K.le))
  · intro a m
    rcases le_or_gt a k with h|h
    · exact (show g' a = a from if_pos h).trans_lt (h.trans_lt (Fk.trans_lt (Norm.bound _ kB)))
    exact (show g' a = g a from if_neg h.not_ge).trans_lt (Norm.bound _ (FB m))
  · intro n x y e On
    exact Pack.preserve (Norm.restrict PB) (fun _ m => GB _ (PB m)) Gd Guard
      (fun a m Need => let T := Origins a (Finset.mem_filter.mpr ⟨m,Need⟩); ⟨T.1,T.2.1⟩)
      (fun a m Need => (Origins a (Finset.mem_filter.mpr ⟨m,Need⟩)).2.2)
      e On (((L _ (On _ le_rfl).2).trans WL).trans_lt Kroof.lt)
  intro a m aw
  rcases le_or_gt a k with h|h
  · exact (show g' a = a from if_pos h).trans_lt (h.trans_lt kv)
  have Az : a ≤ z := T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,aw⟩))
  have E : g' a = f a := (show g' a = g a from if_neg h.not_ge).trans
    (Eq _ (du.trans (K.lt.trans h)))
  exact E.trans_lt (Az.eq_or_lt.elim (fun e => (congrArg f e).trans_lt Fz)
    (fun e => (Pos₀.mono _ (FB m) _ zB e).trans Fz))

#print axioms compress_before_first_cluster_bound
end LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorCompress
