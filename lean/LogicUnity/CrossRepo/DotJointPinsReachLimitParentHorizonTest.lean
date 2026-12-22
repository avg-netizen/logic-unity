import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryRemoteHorizonCore
import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteHorizonCore
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakRepair
import LogicUnity.CrossRepo.DotJointPinsReachLimitHorizonCover
import LogicUnity.CrossRepo.DotJointPinsReachLimitPastStabilizes

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitParentHorizonTest
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanFixed
open DotJointPinsReachLimitWeakBandRepair DotJointPinsReachLimitWeakBandLower DotJointPinsReachLimitWeakBasePlan
open DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitPlainRows DotJointPinsReachLimitPivot
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitLocalFixedStamp
open DotJointPinsReachLimitRemoteHorizonCore
open DotJointPinsReachLimitRowsOnlyWeakRepair
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d p q t δ j r v l : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- A row-specific finite condition on positive replies
that fix the original parent exactly. -/
def ParentTest (d p : Ω) (n : ℕ) (x y : ℕ → Ω) (Q : (Ω → Ω) → Prop) :=
  ∃ F : Finset Ω, (∀ z ∈ F, z < y n) ∧
    ∀ ⦃G f⦄, Response n x y E E G f → PosCopy (x n) d G f →
      F ⊆ G → f p = p → Q f

theorem ParentTest.and {Q₁ Q₂ : (Ω → Ω) → Prop}
    (H : ParentTest d p n x y Q₁) (J : ParentTest d p n x y Q₂) :
    ParentTest d p n x y (fun f => Q₁ f ∧ Q₂ f) := by
  classical
  obtain ⟨F,FL,FT⟩ := H
  obtain ⟨G,LowG,GT⟩ := J
  exact ⟨F ∪ G,fun _ m => (Finset.mem_union.mp m).elim (FL _) (LowG _),
    fun {_ _} R Pos S Eq => ⟨FT R Pos (Finset.subset_union_left.trans S) Eq,
      GT R Pos (Finset.subset_union_right.trans S) Eq⟩⟩

theorem ParentTest.of_local (M : LocalMarker d v n x y) :
    ParentTest d p n x y (fun f => v ≤ f v) := by
  obtain ⟨F,FL,FT⟩ := M
  exact ⟨F,FL,fun {_ _} R P I _ => FT R P I⟩

theorem simultaneous_parent_tests {S : Finset Ω} {P : Ω → (Ω → Ω) → Prop}
    (H : ∀ a ∈ S, ParentTest d p n x y (P a)) :
    ParentTest d p n x y (fun f => ∀ a ∈ S, P a f) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert b S Not ih =>
    obtain ⟨F,FL,FT⟩ := (H b (Finset.mem_insert_self _ _)).and
      (ih (fun _ m => H _ (Finset.mem_insert_of_mem m)))
    exact ⟨F,FL,fun {_ _} R Pos I Eq a m => (Finset.mem_insert.mp m).elim
      (fun E => E.symm ▸ (FT R Pos I Eq).1) ((FT R Pos I Eq).2 _)⟩

theorem parent_exact_first_class_horizon
    (U : QuietObstruction q d t δ) (e : E n x y) (Yroof : j ≤ y n)
    (Pv : p < v) (Vj : v < j) (Bv : b < v)
    (M : AnyMotion (o) d v) (NC : ¬ReachCofinal v v)
    (Top : IsGreatest {z | Reach v z} l) (V : v < l) (Lj : l < j) (Lt : l ≤ t)
    (Room : ∀ z, p < z → z ≤ v → ∀ w, Reach z w → w < j)
    (First : ∀ a, p < a → PinnedFrom d a v → ¬IsGreatest {z | Reach a z} l)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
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
  obtain ⟨Pack,_⟩ := weak_repair_from_rows_only hreg U M K KL Rvl Lt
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
  obtain ⟨g,Norm,Gd,GB,Eq⟩ := normalize_bottom_of_anchor_copy hreg U M V.le Lt RD dv
    (fun _ L A R => Rows _ (L.trans Vj) (no_step_of_reach R L) A) Pos (by simp [Test]) dT TL FH
  have Gv := Fv.trans_eq (Eq _ M.choose_spec.1).symm
  have Gk := le_of_not_gt (K.2 (Gv.trans_lt (Norm.mono _ vT _ kT K.lt)))
  have Guard (a) (m : a ∈ Pack.guard) : a ≤ g a :=
    (Marks' _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Eq _ (Pack.guard_sound _ m).2.choose_spec.1).symm
  have Origins (a) (m : a ∈ O) :
      a ≤ g a ∧ (a < g a → PinnedFrom d a (g a)) ∧ SourceRow (o) d (g a) t δ := by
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

#print axioms parent_exact_first_class_horizon
end LogicUnity.CrossRepo.DotJointPinsReachLimitParentHorizonTest
