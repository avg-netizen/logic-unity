import LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitFirstClassAnchor
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitWeakBasePlan
open DotJointPinsReachLimitWeakBandRepair DotJointPinsReachLimitWeakBandLower DotJointPinsReachLimitPivot
open DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p r j q t δ v l c : Ω}

include hreg in
/-- Once the first root of a reach class is anchored, its full
horizon anchors as well, using the earlier origins' strictly higher
horizons. Later roots with the same horizon inherit it. -/
theorem first_class_horizon_anchor
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (B : j ≤ t)
    (Pivot : SourcePivot d p c r) (CJ : c ≤ j) (rv : r < v) (VC : v < c)
    (M : AnyMotion (o) d v) (NC : ¬ReachCofinal v v)
    (Top : IsGreatest {z | Reach v z} l) (V : v < l)
    (First : ∀ a, r < a → a < v → Reach a v → ¬IsGreatest {z | Reach a z} l)
    (Root : AnchoredBefore d r v j) (Earlier : EarlierSourceTests (o) d v t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Old : ∀ a, r < a → a < v → Reach a v → AnyMotion (o) d a →
      AnchoredBefore d r a j ∧ ∀ l, IsGreatest {z | Reach a z} l → AnchoredBefore d r l j) :
    AnchoredBefore d r l j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have vj := VC.trans_le CJ
  have pv := Pivot.low.trans_lt rv
  obtain ⟨L,_,LJ,Room⟩ := A.room pv vj
  have lj := (Room v pv le_rfl l Top.1).trans_lt LJ
  have lt := lj.le.trans B
  have Rvl : Reach v l := Top.1
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have KL := le_of_not_gt (K.2 V)
  obtain ⟨roof,Kroof⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨F,FL,FT⟩ := max_level hreg ((botElem_le hreg _).trans_lt M.choose_spec.1) Top
  obtain ⟨Pack,PG⟩ := pivot_band_repair_from_rows hreg Pivot U rv VC M K KL Rvl lt
    (Rows _ vj (no_step_of_reach Rvl V) M) (fun _ L => Rows _ (L.trans vj))
    Earlier (c:=roof) F FL
  let O := Pack.test.filter (NeedsPin d v)
  have Orig (a) (m : a ∈ O) : PinnedFrom d a v :=
    ((Finset.mem_filter.mp m).2).elim id (fun R => (NC R.2).elim)
  have Ra (a) (m : a ∈ O) := pivot_later_source hreg Pivot (Orig _ m) rv VC
  have ProofTop (a) (m : a ∈ O) : ∃ l, IsGreatest {z | Reach a z} l :=
    bounded_reach_top (Room a (Pivot.low.trans_lt (Ra _ m)) (Orig _ m).lt.le)
  let Tl := fun a => if h : a ∈ O then (ProofTop _ h).choose else l
  have TT (a) (m : a ∈ O) : IsGreatest {z | Reach a z} (Tl a) := by
    simpa only [Tl,dif_pos m] using (ProofTop _ m).choose_spec
  have Lt (a) (m : a ∈ O) : l < Tl a :=
    ((TT _ m).2 (reach_trans (Orig _ m).reach Rvl)).lt_of_ne (fun E =>
      First _ (Ra _ m) (Orig _ m).lt (Orig _ m).reach (E.symm ▸ TT _ m))
  have Tj (a) (m : a ∈ O) : Tl a < j :=
    (Room _ (Pivot.low.trans_lt (Ra _ m)) (Orig _ m).lt.le _ (TT _ m).1).trans_lt LJ
  let Marks := insert v (Pack.guard ∪ (O ∪ O.image Tl))
  have Mk (a) (m : a ∈ Marks) : AnchoredBefore d r a j := by
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Root
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨G,Act⟩ := Pack.guard_sound _ m
      rcases G.le.eq_or_lt with rfl|g
      · exact Root
      exact (Old _ (PG _ m) g G.reach Act).1
    rcases Finset.mem_union.mp m with m|m
    · have P := Orig _ m
      exact (Old _ (Ra _ m) P.lt P.reach (P.above hreg M)).1
    obtain ⟨x,mx,eq⟩ := Finset.mem_image.mp m
    have P := Orig _ mx
    exact eq ▸ (Old _ (Ra _ mx) P.lt P.reach (P.above hreg M)).2 _ (TT _ mx)
  obtain ⟨A₀,AL,AT⟩ := simultaneous_anchors_before Marks Mk
  let Test := {o,d,v,k,l} ∪ Pack.test
  have PL (z) (m : z ∈ Test) : z ≤ l := by
    simp only [Test,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,M.choose_spec.1.le.trans V.le,V.le,KL,le_rfl,
      (Pack.test_range _ m).elim (FL _) (fun h => h.trans KL)]
  let G₀ := Test ∪ (A₀ ∪ O.image Tl)
  have GJ (z) (m : z ∈ G₀) : z < j := by
    simp only [G₀,Finset.mem_union] at m
    rcases m with m|m|m
    · exact (PL _ m).trans_lt lj
    · exact AL _ m
    obtain ⟨a,ma,ea⟩ := Finset.mem_image.mp m
    exact ea ▸ Tj _ ma
  have Ne : G₀.Nonempty := ⟨l,Finset.mem_union_left _ (by simp [Test])⟩
  refine ⟨G₀.max' Ne,GJ _ (G₀.max'_mem Ne),G₀,fun _ m => G₀.le_max' _ m,?_⟩
  intro G s f I P FD FR
  apply le_of_not_gt
  intro D
  have TG : Test ⊆ G := Finset.subset_union_left.trans I
  have TP : Pack.test ⊆ Test := Finset.subset_union_right
  have FG : F ⊆ Test := Pack.contains.trans TP
  have Pos := P.restrict TG
  have lT : l ∈ Test := by simp [Test]
  have vT : v ∈ Test := by simp [Test]
  have dT : d ∈ Test := by simp [Test]
  have kT : k ∈ Test := by simp [Test]
  have FH (z) (m : z ∈ Test) : f z ≤ l := ((PL _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le) (fun e => (Pos.mono _ m _ lT e).le)).trans D.le
  have Marks' (a) (m : a ∈ Marks) := AT (fun _ m => I (by simp [G₀,m])) P FD FR a m
  have Fv := Marks' _ (Finset.mem_insert_self _ _)
  have dv := FD.trans_lt rv
  have RD : Reach (f d) v := (show Reach (f d) (f v) from Pos.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower M.choose_spec.1.le (vj.le.trans B))
    (fun _ _ => ⟨dT,vT⟩)).lower dv.le Fv
  obtain ⟨g,Norm,Gd,GB,Eq⟩ := normalize_bottom_of_anchor_copy hreg U M V.le lt RD dv
    (fun _ L A R => Rows _ (L.trans vj) (no_step_of_reach R L) A) Pos (by simp [Test]) dT PL FH
  have Gv := Fv.trans_eq (Eq _ M.choose_spec.1).symm
  have Gk := le_of_not_gt (K.2 (Gv.trans_lt (Norm.mono _ vT _ kT K.lt)))
  have Guard (a) (m : a ∈ Pack.guard) : a ≤ g a :=
    (Marks' _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Eq _ (Pack.guard_sound _ m).2.choose_spec.1).symm
  have Origins (a) (m : a ∈ O) :
      a ≤ g a ∧ (a < g a → PinnedFrom d a (g a)) ∧ SourceRow (o) d (g a) t δ := by
    have Pin := Orig _ m
    have aT := TP (Finset.mem_filter.mp m).1
    have A' := Marks' _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ m)))
    have L' := Marks' _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Tl m))))
    have Ra : Reach (f a) (f (Tl a)) := P.keep _ _ _
      (show Reach a (Tl a) from (TT _ m).1)
      (fun _ _ => ⟨TG aT,I (by simp [G₀,Finset.mem_image_of_mem Tl m])⟩)
    have Fa : f a < v := by
      apply lt_of_not_ge
      intro H
      exact (Lt _ m).not_ge (Top.2 (reach_trans (Rvl.lower H (FH _ aT))
        (Ra.lower ((FH _ aT).trans (Lt _ m).le) L')))
    have Rv := Ra.lower Fa.le (V.le.trans ((Lt _ m).le.trans L'))
    have Ga := A'.trans_eq (Eq _ Pin.low).symm
    have E := Eq _ Pin.low
    have Rg : Reach (g a) v := E.symm ▸ Rv
    have dl := Pin.low.trans_le Ga
    exact ⟨Ga,fun h => Pin.trim hreg h Rg,
      Rows _ ((E.trans_lt Fa).trans vj) (no_step_of_reach Rg (E.trans_lt Fa))
        ((ChainActive.before hreg (.inr M) Rg dl.le).resolve_left dl.ne')⟩
  let f' := restoreThrough k g
  have Z : PosCopy s v F f' := by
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

#print axioms first_class_horizon_anchor
end LogicUnity.CrossRepo.DotJointPinsReachLimitFirstClassAnchor
