import LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleOutput
import LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitFixedChildResponse
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitNonstepRepair
open DotJointPinsReachLimitWeakBandRepair DotJointPinsReachLimitWeakBandLower DotJointPinsReachLimitWeakBasePlan
open DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitFlexibleOutput DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ a c k u h l : Ω} {n i : ℕ} {x y : ℕ → Ω}
variable {F : Finset Ω}

include hreg in
/-- Within the shared horizon, a long row with a proper output
at either hinge point admits full responses fixing the earlier
hinge. It is not necessary to assume a universal stamp at the
original input. -/
theorem fixed_child_response_at_hinge_output
    (U : QuietObstruction q d t δ) (Ma : AnyMotion (o) d a) (Mu : AnyMotion (o) d u)
    (G : Compatible d u a) (H : u ⋖ h) (HA : h < a)
    (Origin : ∀ z, NeedsPin d u z → PinnedFrom d z a)
    (K : a ⋖ k) (Na : ¬Step a) (KL : k ≤ l) (T : l ≤ t) (Rl : Reach u l)
    (Child : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Y : y i = a ∨ y i = k)
    (KY : k < y n) (YL : y n ≤ l)
    (LF : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, z ≤ h → f z = z := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have ua := H.lt.trans HA
  have da := Ma.choose_spec.1
  have AT := K.le.trans (KL.trans T)
  have KT := KL.trans T
  have Rk := QuietObstruction.next hreg U Ma AT Na K
  have AY : a ≤ y i := Y.elim Eq.ge (fun E => K.le.trans_eq E.symm)
  have YT := (e.shape.right _ _ s le_rfl).le.trans (YL.trans T)
  have R : Reach a (y i) := Y.elim (fun E => E.symm ▸ reach_refl _) (fun E => E.symm ▸ Rk)
  have Safe := QuietObstruction.safe_succ hreg U Ma K KT
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra X
    have Ex := QuietObstruction.exceptional hreg U e V s (da.le.trans AY) YT X
    rcases Y with E|E
    · exact (U.immediate hreg Ex.motion).2 (E.trans_lt K.lt) KY
    exact Safe ⟨_,E ▸ Ex.motion⟩
  have No (z) (Ex : SourceEscape (o) d z n x y i) : False := Y.elim
    (fun E => Ex.step.2 (E.trans_lt K.lt) KY) (fun E => Safe (E ▸ Ex.active))
  have Agree : ∀ m ≤ n, x m ≤ y i → x m = y m := by
    rcases Y with E|E
    · intro m r L
      exact long_row_agrees_through_input_output hreg U Ma AT Child Ac Na Rows K KY e V s E
        _ r (L.trans_eq E)
    intro m r L
    exact row_agrees_through_safe_successor_output hreg U Ma KT Child Ac Na Rows K e V s E
      _ r (L.trans_eq E)
  have XI := Agree _ s.le (e.shape.le _ s.le)
  have HX := HA.trans_le (AY.trans_eq XI.symm) |>.trans (e.shape.left _ _ s le_rfl)
  obtain ⟨roof,Kroof⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨Pack,_⟩ := weak_repair_from_rows hreg U Mu H (HA.le.trans (K.le.trans KL)) Rl T
    (Rows _ ua (no_step_of_reach G.reach ua) Mu) (fun _ q => Rows _ (q.trans ua))
    (fun _ q => Child _ (q.trans (ua.trans Ac))) (c:=roof) F (fun _ m => (LF _ m).le.trans YL)
  let Need := Pack.test.filter (NeedsPin d u)
  let S := insert u (Pack.guard ∪ Need)
  have Mark (z) (m : z ∈ S) : Marked (Response n x y E E) (y n) z z := by
    have A : Compatible d z u ∧ AnyMotion (o) d z := by
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨Compatible.refl _ _,Mu⟩
      rcases Finset.mem_union.mp m with m|m
      · exact Pack.guard_sound _ m
      rcases (Finset.mem_filter.mp m).2 with P|⟨rfl,_⟩
      · exact ⟨Compatible.origin hreg P,P.above hreg Mu⟩
      exact ⟨Compatible.refl _ _,Mu⟩
    have za := A.1.le.trans_lt ua
    have Ra := reach_trans A.1.reach G.reach
    have RY := reach_trans Ra R
    obtain ⟨Mk,_⟩ := (Rows _ za (no_step_of_reach Ra za) A.2 e V s
      (reach_le RY) YT RY Md).resolve_right (No _)
    exact Mk.here
  obtain ⟨J,JL,JT⟩ := simultaneous_mark_support S Mark
  let B₀ := {o,d,u,h,y i} ∪ Pack.test
  have BL (z) (m : z ∈ B₀) : z < y n := by
    simp only [B₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [(botElem_le hreg _).trans_lt (da.trans (AY.trans_lt (e.shape.right _ _ s le_rfl))),
      da.trans (AY.trans_lt (e.shape.right _ _ s le_rfl)),ua.trans (AY.trans_lt (e.shape.right _ _ s le_rfl)),
      HA.trans (AY.trans_lt (e.shape.right _ _ s le_rfl)),e.shape.right _ _ s le_rfl,
      (Pack.test_range _ m).elim (LF _) (fun h => h.trans_lt (HA.trans (K.lt.trans KY)))]
  let B' := B₀ ∪ J
  have LB' (z) (m : z ∈ B') : z < y n := (Finset.mem_union.mp m).elim (BL _) (JL _)
  obtain ⟨f,Resp,Pos,_⟩ := U.local_respond e V s (da.le.trans AY) YT Md B' LB'
  have BC : B₀ ⊆ B' := Finset.subset_union_left
  have PB : Pack.test ⊆ B₀ := Finset.subset_union_right
  have FB := Pack.contains.trans PB
  have Pos₀ := Pos.restrict BC
  have mD : d ∈ B₀ := by simp [B₀]
  have mU : u ∈ B₀ := by simp [B₀]
  have mH : h ∈ B₀ := by simp [B₀]
  have mY : y i ∈ B₀ := by simp [B₀]
  have FY := (Resp.pin _ s.le (BC mY)).trans XI
  have fh := (Pos₀.mono _ mH _ mY (HA.trans_le AY)).trans_eq FY
  have fha := K.le_of_lt (fh.trans_le (Y.elim (fun E => E.trans_le K.le) Eq.le))
  have fua := (Pos₀.mono _ mU _ mH H.lt).trans_le fha
  have FL (z) (m : z ∈ B₀) : f z ≤ l :=
    (Pos₀.bound _ m).le.trans ((e.shape.le _ le_rfl).trans YL)
  have fDa := (Pos₀.mono _ mD _ mU Mu.choose_spec.1).trans fua
  have FDr : Reach (f d) a := (show Reach (f d) (f (y i)) from Pos₀.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (da.le.trans AY) YT)
    (fun _ _ => ⟨mD,mY⟩)).lower fDa.le (AY.trans_eq FY.symm)
  obtain ⟨g,Norm,Gd,GB,Eq⟩ := normalize_bottom_of_anchor_copy hreg U Ma (K.le.trans KL) T FDr fDa
    (fun _ L A R => Rows _ L (no_step_of_reach R L) A)
    Pos₀ (by simp [B₀]) mD (fun _ m => (BL _ m).le.trans YL) FL
  have Mk (a) (m : a ∈ S) := JT _ _ Resp Finset.subset_union_right a m
  have Gu := (Mk _ (Finset.mem_insert_self _ _)).trans_eq (Eq _ Mu.choose_spec.1).symm
  have Gh := le_of_not_gt (H.2 (Gu.trans_lt (Norm.mono _ mU _ mH H.lt)))
  have Guard (a) (m : a ∈ Pack.guard) : a ≤ g a :=
    (Mk _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Eq _ (Pack.guard_sound _ m).2.choose_spec.1).symm
  have Controls (z) (m : z ∈ Pack.test) (Need : NeedsPin d u z) :
      z ≤ g z ∧ (z < g z → PinnedFrom d z (g z)) ∧ SourceRow (o) d (g z) t δ := by
    have P := Origin _ Need
    have zU := Need.elim (fun A => A.lt.le) (fun E => E.1.le)
    have fzu : f z ≤ f u := zU.eq_or_lt.elim (fun E => (congrArg f E).le)
      (fun L => (Pos₀.mono _ (PB m) _ mU L).le)
    have ga := (Eq _ P.low).trans_lt (fzu.trans_lt fua)
    have gz := (Mk _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨m,Need⟩)))).trans_eq (Eq _ P.low).symm
    have RZ : Reach (g z) (g (y i)) := Norm.keep _ _ _
      (reach_trans P.reach R) (fun _ _ => ⟨PB m,mY⟩)
    have Z := RZ.lower ga.le (AY.trans_eq ((Eq _ (da.trans_le AY)).trans FY).symm)
    have Ld := P.low.trans_le gz
    exact ⟨gz,fun h => P.trim hreg h Z,
      Rows _ ga (no_step_of_reach Z ga)
        ((ChainActive.before hreg (.inr Ma) Z Ld.le).resolve_left Ld.ne')⟩
  let f' := restoreThrough h g
  refine ⟨f',⟨fun _ m _ n L => restore_order Norm.mono mH Gh _ (FB m) _ (FB n) L,?_,?_,?_,?_⟩,
    fun _ _ L => if_pos L⟩
  · intro z m L
    rcases le_or_gt z h with H|H
    · exact if_pos H
    exact (show f' z = g z from if_neg H.not_ge).trans
      ((Eq _ (Mu.choose_spec.1.trans (‹u ⋖ h›.lt.trans H))).trans (Resp.fix _ (BC (FB m)) L))
  · intro z m L
    rcases le_or_gt (y z) h with H|H
    · exact (show f' (y z) = y z from if_pos H).trans
        (Agree _ m ((e.shape.le _ m).trans (H.trans (HA.le.trans AY)))).symm
    exact (show f' (y z) = g (y z) from if_neg H.not_ge).trans
      ((Eq _ (Mu.choose_spec.1.trans (‹u ⋖ h›.lt.trans H))).trans (Resp.pin _ m (BC (FB L))))
  · intro z m
    rcases le_or_gt z h with H|H
    · exact (show f' z = z from if_pos H).trans_lt (H.trans_lt HX)
    exact (show f' z = g z from if_neg H.not_ge).trans_lt (Norm.bound _ (FB m))
  intro n x' y' E On
  exact Pack.preserve (Norm.restrict PB) (fun _ m => GB _ (PB m)) Gd Guard
    (fun z m Need => let T := Controls _ m Need; ⟨T.1,T.2.1⟩)
    (fun z m Need => (Controls _ m Need).2.2)
    E On (((LF _ (On _ le_rfl).2).le.trans YL).trans_lt Kroof.lt)

#print axioms fixed_child_response_at_hinge_output
end LogicUnity.CrossRepo.DotJointPinsReachLimitFixedChildResponse
