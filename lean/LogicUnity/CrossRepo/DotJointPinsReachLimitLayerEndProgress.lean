import LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
import LogicUnity.CrossRepo.DotJointPinsReachLimitPathTrap
import LogicUnity.CrossRepo.JointPinsClosureLayerEnd
import LogicUnity.CrossRepo.JointPinsClosureShorten

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLayerEndProgress
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPathTrap
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d q t δ p r ℓ : Ω}

include hreg in
/-- At the first end of a finite layer in a proper band,
the existing row at its base rules out arbitrary proper
movement above q. Below the base, quietness descends along
the same reach. -/
theorem proper_band_first_layer_end_quiet
    (U : QuietObstruction q d t δ) (B : ProperBand (o) d a p c t δ)
    (M : Motion (o) p d a) (Row : SourceRow (o) d a t δ)
    (End : LayerEnd a ℓ) (LC : ℓ ≤ c) : QuietRoof q ℓ := by
  have Qa := U.quiet_at hreg M B.first.bound.le
  have AL := End.lt
  have Lt := LC.trans B.high
  have Ld := Lt.trans_lt U.base.bound
  have R : Reach a ℓ := (show Reach a c from B.top.1).lower AL.le LC
  have NS := End.not_step hreg
  intro n x y e Eq i s G
  have Y := (e.shape.right _ _ s le_rfl).trans_eq Eq
  by_cases L : y i < a
  · rcases (e.shape.le _ s.le).eq_or_lt with E|Move
    · exact E
    have Mo := descend hreg e (show Reach a (y n) from Eq.symm ▸ R) s L Move
    exact (Move.ne (Qa _ _ _ Mo.2 rfl 1 (by decide) G)).elim
  have A := le_of_not_gt L
  have V := Eq.trans_lt Ld
  have Yt := Y.le.trans Lt
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra N
    have T := QuietObstruction.exceptional hreg U e V s (M.1.le.trans A) Yt N
    exact NS ⟨_,Eq ▸ U.immediate hreg T.motion⟩
  obtain ⟨Mk,Fix⟩ := (Row e V s A Yt (R.lower A Y.le) Md).resolve_right
    (fun E => NS ⟨_,Eq ▸ E.step⟩)
  have X : a ≤ x i := le_of_not_gt fun L => L.not_ge (A.trans_eq (Fix _ s.le L.le).symm)
  have Xl := (e.shape.le _ s.le).trans_lt Y
  exact marked_finite e Mk.here s.le ((End.all _ Xl).resolve_left X.not_gt)

include hreg in
/-- At a quiet roof, a chart with equal roofs and a proper
regional coordinate is diagonal. Otherwise all its proper
coordinates are below q and reach transports the equal
roofs back to d. -/
theorem equal_quiet_roof_can_restore_or_shorten
    (U : QuietObstruction q d t δ) (Quiet : QuietRoof q ℓ)
    (DL : d < ℓ) (LT : ℓ ≤ t)
    {n : ℕ} {x y : ℕ → Ω} (e : E n x y) (X : x n = ℓ) (Y : y n = ℓ) :
    (∀ j ≤ n, x j = y j) ∨
      ((∀ j < n, y j < q) ∧ At n x y d d) := by
  classical
  by_cases H : ∃ i < n, q ≤ y i
  · obtain ⟨i,s,P⟩ := H
    left
    intro j m
    rcases m.eq_or_lt with rfl|J
    · exact X.trans Y.symm
    by_cases Z : q ≤ x j
    · exact Quiet _ _ _ e Y j J Z
    have XQ := lt_of_not_ge Z
    have V := Y.trans_lt (LT.trans_lt U.base.bound)
    have yiT := ((e.shape.right _ _ s le_rfl).trans_eq Y).le.trans LT
    have yjT := ((e.shape.right _ _ J le_rfl).trans_eq Y).le.trans LT
    have YQ : y j ≤ q := le_of_not_gt fun G => Z (U.base.over e V J G yjT).le
    obtain ⟨f,T,Fix⟩ := U.base.fixed _ _ _ e V i s P yiT {y j} (by
      intro z m
      obtain rfl := Finset.mem_singleton.mp m
      exact e.shape.right _ _ J le_rfl)
    exact ((T.pin _ J.le (Finset.mem_singleton_self _)).symm.trans
      (Fix _ (Finset.mem_singleton_self _) YQ))
  have All (i) (I : i < n) : y i < q := lt_of_not_ge (fun P => H ⟨i,I,P⟩)
  rcases Nat.eq_zero_or_pos n with rfl|N
  · left
    intro j J
    have J' : j = 0 := by omega
    subst j
    exact X.trans Y.symm
  exact .inr ⟨All,shorten_terminal e N
    (Y.symm ▸ Reach.lower U.base.top.1 (U.limit.1.le.trans DL.le) LT)
    (U.limit.1.le.trans (DL.le.trans_eq X.symm)) All U.limit.1.le le_rfl (DL.le.trans_eq Y.symm)⟩

include hreg in
/-- A quiet roof approached by active inputs is active even
if those inputs do not themselves reach the roof. The
only synthetic change is the quiet terminal position; all
other finite test points come from a genuine earlier motion. -/
theorem quiet_regional_limit_of_active_sources_is_active
    (U : QuietObstruction q d t δ) (Quiet : QuietRoof q ℓ)
    (DL : d < ℓ) (LT : ℓ ≤ t)
    (Cof : ∀ z < ℓ, ∃ r, z < r ∧ r < ℓ ∧ AnyMotion (o) d r)
    (K : ℓ ⋖ b) : Motion (o) b d ℓ := by
  classical
  have qd := U.limit.1
  have Od := (botElem_le hreg _).trans_lt qd
  refine ⟨DL,unfold_E.mpr ⟨trip_shape Od DL.le K.lt,?_⟩⟩
  intro F FL
  let D := insert d (F.filter (· < ℓ))
  have NE : D.Nonempty := Finset.insert_nonempty _ _
  have Max : D.max' NE < ℓ := (Finset.mem_insert.mp (D.max'_mem NE)).elim
    (fun E => E.trans_lt DL) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨r,L,RL,Act⟩ := Cof _ Max
  have FL' (z) (m : z ∈ F) : z ≤ ℓ := K.le_of_lt (FL _ m)
  have Small (z) (m : z ∈ F) (Z : z < ℓ) : z < r :=
    (D.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,Z⟩))).trans_lt L
  obtain ⟨s,Mv⟩ := Act
  have W := U.immediate hreg Mv
  have Rt := RL.le.trans LT
  let G := insert r D
  have rG : r ∈ G := Finset.mem_insert_self _ _
  have DG : D ⊆ G := Finset.subset_insert _ _
  have F' (z) (m : z ∈ F) (Z : z < ℓ) : z ∈ G :=
    DG (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,Z⟩))
  obtain ⟨f,Resp,Fix⟩ := U.base.fixed _ _ _ Mv.2 (U.room Rt W) 1 (by decide)
    (qd.le.trans Mv.1.le) Rt G (by
      intro z m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact W.lt
      exact ((D.le_max' _ m).trans_lt L).trans W.lt)
  have FR := Resp.pin 1 (by decide) rG
  let g := Function.update f ℓ d
  have Z (z) (h : z < ℓ) : g z = f z := Function.update_of_ne h.ne _ _
  have EndFixed : g ℓ = d := Function.update_self ..
  have O : OrderOn F g := by
    intro z m u y zu
    have ZL := zu.trans_le (FL' _ y)
    rw [Z _ ZL]
    rcases (FL' _ y).eq_or_lt with rfl|uL
    · rw [EndFixed]
      exact (Resp.mono _ (F' _ m ZL) _ rG (Small _ m ZL)).trans_eq FR
    rw [Z _ uL]
    exact Resp.mono _ (F' _ m ZL) _ (F' _ y uL) zu
  refine ⟨g,O,fun z _ m => (no_bottom hreg z m).elim,?_,?_,?_⟩
  · intro j J m
    interval_cases j
    · exact (Z _ (Od.trans DL)).trans (Fix _ (F' _ m (Od.trans DL)) (botElem_le hreg _))
    · exact EndFixed
    · exact (lt_irrefl _ (FL _ m)).elim
  · intro z m
    rcases (FL' _ m).eq_or_lt with rfl|ZL
    · exact EndFixed.trans_lt (DL.trans K.lt)
    exact ((Z _ ZL).trans_lt ((Resp.mono _ (F' _ m ZL) _ rG (Small _ m ZL)).trans_eq FR)).trans (DL.trans K.lt)
  intro n x y e Om
  have Y := FL' _ (Om _ le_rfl).2
  have X := (e.shape.le _ le_rfl).trans Y
  rcases Y.eq_or_lt with Y|Y
  · rcases X.eq_or_lt with X|X
    · rcases equal_quiet_roof_can_restore_or_shorten hreg U Quiet DL LT e X Y with Id|⟨Below,Short⟩
      · exact (E.refl (image_shape e.shape O Om).left).congr (fun _ _ => rfl)
          (fun _ L => congrArg g (Id _ L))
      apply Short.congr
      · intro i m
        rcases m.eq_or_lt with rfl|m
        · exact (Function.update_self ..).trans ((congrArg g X).trans EndFixed).symm
        have H := (e.shape.le _ m.le).trans_lt (Below _ m)
        have J := H.trans (qd.trans DL)
        exact (Function.update_of_ne m.ne _ _).trans
          (((Z _ J).trans (Fix _ (F' _ (Om _ m.le).1 J) H.le)).symm)
      · intro i m
        rcases m.eq_or_lt with rfl|m
        · exact (Function.update_self ..).trans ((congrArg g Y).trans EndFixed).symm
        have H := Below _ m
        have J := H.trans (qd.trans DL)
        exact (Function.update_of_ne m.ne _ _).trans
          (((Z _ J).trans (Fix _ (F' _ (Om _ m.le).2 J) H.le)).symm)
    · have XR := Small _ (Om _ le_rfl).1 X
      have E := e.weaken le_rfl XR.le (RL.le.trans_eq Y.symm)
        (fun u U => (Small _ (Om _ U.le).2 ((e.shape.right _ _ U le_rfl).trans_eq Y))) (.inr rfl)
      have GOn : On G n (Function.update x n (x n)) (Function.update y n r) := by
        intro j J
        rcases J.eq_or_lt with rfl|J
        · rw [Function.update_self,Function.update_self]
          exact ⟨F' _ (Om _ le_rfl).1 X,rG⟩
        have H := (e.shape.right _ _ J le_rfl).trans_eq Y
        rw [Function.update_of_ne J.ne,Function.update_of_ne J.ne]
        exact ⟨F' _ (Om _ J.le).1 ((e.shape.le _ J.le).trans_lt H),F' _ (Om _ J.le).2 H⟩
      apply (Resp.keep _ _ _ E GOn).congr
      · intro j J
        rw [Function.update_eq_self]
        exact (Z _ ((J.eq_or_lt.elim (fun U => (congrArg x U).le) (fun U => (e.shape.left _ _ U le_rfl).le)).trans_lt X)).symm
      · intro j J
        rcases J.eq_or_lt with rfl|J
        · exact ((congrArg f (Function.update_self ..)).trans FR).trans ((congrArg g Y).trans EndFixed).symm
        change f (Function.update y n r j) = g (y j)
        rw [Function.update_of_ne J.ne]
        exact (Z _ ((e.shape.right _ _ J le_rfl).trans_eq Y)).symm
  · have Hlo (j) (J : j ≤ n) : y j < ℓ :=
      J.eq_or_lt.elim (fun U => (congrArg y U).trans_lt Y)
        (fun U => (e.shape.right _ _ U le_rfl).trans Y)
    have GOn : On G n x y := fun j J =>
      let H := Hlo j J
      ⟨F' _ (Om _ J).1 ((e.shape.le _ J).trans_lt H),F' _ (Om _ J).2 H⟩
    exact (Resp.keep _ _ _ e GOn).congr
      (fun j J => (Z _ ((e.shape.le _ J).trans_lt (Hlo j J))).symm)
      (fun j J => (Z _ (Hlo j J)).symm)

include hreg in
theorem proper_band_cofinal_ladder_moves_its_layer_end
    (U : QuietObstruction q d t δ) (B : ProperBand (o) d a p c t δ)
    (M : Motion (o) p d a) (Row : SourceRow (o) d a t δ)
    (End : LayerEnd a ℓ) (LC : ℓ ≤ c)
    (Cof : ∀ z < ℓ, ∃ r, z < r ∧ r < ℓ ∧ AnyMotion (o) d r)
    (K : ℓ ⋖ b) : Motion (o) b d ℓ :=
  quiet_regional_limit_of_active_sources_is_active hreg U
    (proper_band_first_layer_end_quiet hreg U B M Row End LC)
    (M.1.trans End.lt) (LC.trans B.high) Cof K

include hreg in
/-- At the first failed path, the first nonfinite layer end
either moves or is bypassed by a genuinely separate active
class. In the latter case the new active class has a true
last reach parent in the original finite layer. -/
theorem first_unpassed_band_first_nonfinite_exit
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PathRigid (o) d) (Fail : ¬PathSuccess (o) q d t δ)
    (B : ProperBand (o) d a p c t δ)
    (M : Motion (o) p d a) (Row : SourceRow (o) d a t δ) :
    ∃ ℓ ≤ c, LayerEnd a ℓ ∧ ReachParent a ℓ ∧
      (AnyMotion (o) d ℓ ∨
      (¬AnyMotion (o) d ℓ ∧ ∃ r m, ℓ < r ∧ r ≤ c ∧ AnyMotion (o) d r ∧
        (∀ z, ℓ ≤ z → z < r → ¬AnyMotion (o) d z) ∧ ¬Reach ℓ r ∧
        FiniteLayer a m ∧ ReachParent m r ∧ AnyMotion (o) d m)) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have NC : ¬NearLayer a c := fun N =>
    N.elim (B.step.lt.le.trans B.low).not_gt (B.infinite hreg U)
  obtain ⟨ℓ,LC,End⟩ := layer_end NC
  have Al := End.lt
  have Rl : Reach a ℓ := (show Reach a c from B.top.1).lower Al.le LC
  have AL : ReachParent a ℓ := ⟨Al,Rl,fun z A L R =>
    no_step_of_reach R L
      (finite_layer_above_base_is_step ((End.all _ L).resolve_left A.not_gt) A)⟩
  refine ⟨ℓ,LC,End,AL,?_⟩
  by_cases Move : AnyMotion (o) d ℓ
  · exact .inl Move
  right
  refine ⟨Move,?_⟩
  have NCof : ¬∀ z < ℓ, ∃ r, z < r ∧ r < ℓ ∧ AnyMotion (o) d r := by
    intro Cof
    obtain ⟨b,K⟩ := exists_covBy_of_noMaxOrder ℓ
    exact Move ⟨_,proper_band_cofinal_ladder_moves_its_layer_end hreg U B M Row End LC Cof K⟩
  push Not at NCof
  obtain ⟨z,Z,No⟩ := NCof
  have E := max_lt Al Z
  have Layer := (End.all _ E).resolve_left (le_max_left _ _).not_gt
  obtain ⟨r,L,RC,Rm⟩ := unpassed_proper_band_outruns_every_finite_layer hreg U J I Fail B M Layer
  have LR : ℓ < r := lt_of_not_ge fun Rl =>
    Rl.eq_or_lt.elim (fun Eq => Move (Eq ▸ Rm))
      (fun Rl => No _ ((le_max_right _ _).trans_lt L) Rl Rm)
  let W := {r | ℓ < r ∧ r ≤ c ∧ AnyMotion (o) d r}
  obtain ⟨r,⟨LR,RC,Rm⟩,First⟩ := (@wellFounded_lt Ω _ _).has_min W ⟨r,LR,RC,Rm⟩
  have Clear (z) (L : ℓ ≤ z) (Z : z < r) : ¬AnyMotion (o) d z := by
    rcases L.eq_or_lt with rfl|L
    · exact Move
    exact fun M => First _ ⟨L,Z.le.trans RC,M⟩ Z
  have RL : ¬Reach ℓ r := fun R =>
    Move ((ChainActive.before hreg (.inr Rm) R (M.1.le.trans Al.le)).resolve_left (M.1.trans Al).ne')
  have RAr : Reach a r := (show Reach a c from B.top.1).lower (Al.trans LR).le RC
  have NoCof : ¬ReachCofinal r r := by
    intro Q
    obtain ⟨z,Z,LT,Rz⟩ := Q _ LR
    exact Clear _ Z.le LT
      ((ChainActive.before hreg (.inr Rm) Rz (M.1.le.trans (Al.le.trans Z.le))).resolve_left
        (M.1.trans (Al.trans Z)).ne')
  obtain ⟨m,AM,MR⟩ := reach_parent_of_gap hreg RAr (Al.trans LR) NoCof
  have ML : m < ℓ := lt_of_not_ge fun L =>
    Clear _ L MR.lt ((ChainActive.before hreg (.inr Rm) MR.reach (M.1.le.trans AM)).resolve_left
      (M.1.trans_le AM).ne')
  exact ⟨r,m,LR,RC,Rm,Clear,RL,(End.all _ ML).resolve_left AM.not_gt,MR,
    (ChainActive.before hreg (.inr Rm) MR.reach (M.1.le.trans AM)).resolve_left (M.1.trans_le AM).ne'⟩

include hreg in
theorem earlier_inactive_child_has_final_quiet_activity_band
    (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (Geo : SourceGeometry (o) d p ℓ t δ b)
    (No : ¬AnyMotion (o) d ℓ) :
    ∃ c < ℓ, ∀ z, c < z → z < ℓ → ¬AnyMotion (o) d z := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra N
  push Not at N
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder ℓ
  have L := Geo.longer.le.trans Geo.bound
  have Q := Geo.flat.quiet hreg Geo.parent.reach (D.quiet hreg U (Geo.parent.lt.le.trans L))
  exact No ⟨_,quiet_regional_limit_of_active_sources_is_active hreg U Q
    (D.low.trans_lt Geo.parent.lt) L N K⟩

#print axioms proper_band_first_layer_end_quiet
#print axioms equal_quiet_roof_can_restore_or_shorten
#print axioms quiet_regional_limit_of_active_sources_is_active
#print axioms proper_band_cofinal_ladder_moves_its_layer_end
#print axioms first_unpassed_band_first_nonfinite_exit
#print axioms earlier_inactive_child_has_final_quiet_activity_band
end LogicUnity.CrossRepo.DotJointPinsReachLimitLayerEndProgress
