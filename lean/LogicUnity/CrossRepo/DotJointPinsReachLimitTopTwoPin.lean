import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyHighInterior
import LogicUnity.CrossRepo.DotJointPinsReachLimitImageSpectrum
import LogicUnity.CrossRepo.DotJointPinsReachLimitBoundedInteriorClip
import LogicUnity.CrossRepo.DotJointPinsReachLimitRelativeInteriorLift
import LogicUnity.CrossRepo.JointPinsClosureReflectInterval
import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorExact
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitTopTwoPin
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitInteriorTop DotJointPinsReachLimitPlainRows DotJointPinsReachLimitSingleOrigin
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitNormalizeCeiling
open DotJointPinsReachLimitBoundedInteriorClip DotJointPinsReachLimitRelativeInteriorLift
open DotJointPinsReachLimitImageSpectrum
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

open DotJointPinsReachLimitInteriorExact DotJointPinsReachLimitAllOriginFloor
variable {c : Ω}

open DotJointPinsReachLimitRowsOnlyHighInterior
include hreg in
/-- An exact drop under a left-roof bound gives normalized
responses on the complete finite test at any intervening clip. -/
theorem normalized_variable_on_region_support
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (AW : a < w) (WY : w ≤ y i)
    (RF : ∀ z < y n, z ≤ t) (XF : ∀ z < x n, z ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    {B : Ω → Prop} (Image : UniformImage a w n x y B)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ H f g, Response n x y E E H f ∧ F ⊆ H ∧ PosCopy (x n) d F g ∧
      g d = d ∧ g a < a ∧ a ≤ f w ∧ B (f w) ∧
      (∀ z ∈ F, z < w → f z < a) ∧ ∀ z, d < z → g z = f z := by
  classical
  have da := M.choose_spec.1
  have WY' := WY.trans_lt (e.shape.right _ _ s le_rfl)
  have Yt := RF _ (e.shape.right _ _ s le_rfl)
  have dY := da.le.trans (reach_le R)
  have Md' := Md
  obtain ⟨E,EL,ET⟩ := Md'
  obtain ⟨r,Reg,nz,rd,Fn,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e V s dY Yt F
  let G₀ := {o,r,d,a,w,y i} ∪ F
  let G₁ := G₀ ∪ (A ∪ E)
  have BL (z) (m : z ∈ G₀) : z ≤ t := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,rd.le.trans (da.le.trans (AW.le.trans (RF _ WY'))),
      da.le.trans (AW.le.trans (RF _ WY')),AW.le.trans (RF _ WY'),RF _ WY',Yt,
      RF _ (FL _ m)]
  have BL' (z) (m : z ∈ G₁) : z < y n := by
    simp only [G₁,Finset.mem_union] at m
    rcases m with m|m|m
    · simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
      exacts [(botElem_le hreg d).trans_lt (da.trans (AW.trans WY')),
        rd.le.trans_lt (da.trans (AW.trans WY')),da.trans (AW.trans WY'),AW.trans WY',WY',
        e.shape.right _ _ s le_rfl,FL _ m]
    exacts [AL _ m,EL _ m]
  obtain ⟨G,f,Resp,I,FA,Fw,Small⟩ := Image G₁ BL'
  have Fa := Small a (by simp [G₁,G₀]) AW
  have Gm : G₀ ⊆ G := Finset.subset_union_left.trans I
  have Pos : PosCopy (x n) (x 0) G₀ f :=
    (show PosCopy (x n) (x 0) G f from ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩).restrict Gm
  have lG : y i ∈ G₀ := by simp [G₀]
  have aG : a ∈ G₀ := by simp [G₀]
  have dG : d ∈ G₀ := by simp [G₀]
  have wG : w ∈ G₀ := by simp [G₀]
  have Fd := ET _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Fr := AT _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Bounds (z) (m : z ∈ G₀) : f z ≤ t := XF _ (Pos.bound _ m)
  have Low (z) (m : z ∈ G₀) (H : z < d) : z ≤ r := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ H).elim,da.not_gt H |>.elim,
      (da.trans AW).not_gt H |>.elim,(dY).not_gt H |>.elim,Fn _ m H]
  have AJ : SourceRowsBefore (o) d a t δ :=
    fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have Norm := normalize_before_ordered_ceiling hreg U da AJ M Pos
    (by simp [G₀]) dG (AW.le.trans (RF _ WY')) le_rfl BL Bounds Reg nz rd (by simp [G₀]) Low Fr lG (reach_le R) Fd
    ((Pos.mono _ dG _ aG da).trans Fa) ((all_origin_floor hreg Q U M AJ e V s R Yt Md Marks).1.trans_eq
    (Resp.pin _ s.le (Gm lG)).symm)
  let g := restoreThrough d f
  have Eq (z) (H : d < z) : g z = f z := if_neg H.not_ge
  exact ⟨G,f,g,Resp,Finset.subset_union_right.trans Gm,Norm.restrict Finset.subset_union_right,
    if_pos le_rfl,(Eq _ da).trans_lt Fa,FA,Fw,fun z m L => Small _ (by simp [G₁,G₀,m]) L,Eq⟩




include hreg in
theorem region_top_is_inactive
    (U : QuietObstruction q d t δ) : ¬AnyMotion (o) d t := by
  rintro ⟨_,T⟩
  obtain ⟨n,x,y,i,e,H,V,s,G,M,Y⟩ := QuietObstruction.high_witness U
  exact (U.minimal.above_quiet hreg U.base e H V s (U.limit.1.trans G) M Y
    (U.quiet_at hreg T le_rfl) (reach_refl _)).not_ge (M.le.trans Y)

include hreg in
/-- In the first high roof, even a genuinely nonliteral
marker failure has a width-two witness. The finite-support
problem remains arbitrary-width; only the failing queried
row is compressed. -/
theorem high_interior_marker_failure_has_top_two_pin_witness
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (J : LeastObstructionBound δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (Y : y i ≤ t) (High : t < x n)
    (AW : a < w) (WY : w ≤ y i)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (First : ∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z) :
    ∃ L, t ⋖ L ∧
      E 2 (triple d (x i) L) (triple d (y i) L) ∧
      Marked (Response 2 (triple d (x i) L) (triple d (y i) L) E E) L d d ∧
      ¬Marked (Response 2 (triple d (x i) L) (triple d (y i) L) E E) L a a ∧
      ¬SourceEscape (o) d a 2 (triple d (x i) L) (triple d (y i) L) 1 := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨L,K⟩ := exists_covBy_of_noMaxOrder t
  have LD := (finite_end_bound hreg U J).2 _ K
  have xL : x n = L := (LD.le_of_lt ((e.shape.le _ le_rfl).trans_lt V)).antisymm (le_of_not_gt (K.2 High))
  have yL : y n = L := (LD.le_of_lt V).antisymm (xL ▸ e.shape.le _ le_rfl)
  obtain ⟨β,AB,BI,Img,_⟩ := first_marked_image_spectrum s AW WY (e.shape.right _ _ s le_rfl) Wm First
  have DX := M.choose_spec.1.trans_le (AB.trans BI)
  have Work (F : Finset Ω) (FL : ∀ z ∈ F, z < L) :
      ∃ f, Response 2 (triple d (x i) L) (triple d (y i) L) E E F f ∧ f a < a := by
    obtain ⟨G,f,g,T,FG,Pos,FD,FA,_,_,_,Eq⟩ := normalized_variable_on_region_support hreg U M Q Rows e V s R
      AW WY (fun _ Z => K.le_of_lt (Z.trans_eq yL)) (fun _ Z => K.le_of_lt (Z.trans_eq xL))
      Md Marks Img F (fun _ m => (FL _ m).trans_eq yL.symm)
    refine ⟨g,⟨Pos.mono,Pos.fix,?_,fun _ m => (Pos.bound _ m).trans_eq xL,Pos.keep⟩,FA⟩
    intro j J mem
    interval_cases j
    · exact FD
    · exact (Eq _ (DX.trans_le (e.shape.le _ s.le))).trans (T.pin _ s.le (FG mem))
    · exact (lt_irrefl _ (FL _ mem)).elim
  have Canon : E 2 (triple d (x i) L) (triple d (y i) L) :=
    unfold_E.mpr ⟨trip_shape DX (e.shape.le _ s.le) (Y.trans_lt K.lt),fun F FL => by
      obtain ⟨f,R,_⟩ := Work F FL
      exact ⟨f,R⟩⟩
  refine ⟨L,K,Canon,⟨{d},by simpa using DX.trans ((e.shape.le _ s.le).trans_lt (Y.trans_lt K.lt)),
    fun _ _ R I => (R.pin 0 (by decide) (I (Finset.mem_singleton_self _))).ge⟩,?_,?_⟩
  · rintro ⟨F,FL,Test⟩
    obtain ⟨f,R,FA⟩ := Work F FL
    exact FA.not_ge (Test _ _ R (Finset.Subset.refl _))
  intro Esc
  have Yt := Y.eq_or_lt.resolve_right fun C => Esc.step.2 C K.lt
  exact region_top_is_inactive hreg U (Yt ▸ Esc.active)

/-- Lowering the interior parameter while fixing both
existing endpoints, on an unrestricted finite test. -/
def TopSqueeze (d a t L : Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z ≤ t) →
    ∃ f, PosCopy L d F f ∧ f d = d ∧ f t = t ∧ f a < a

include hreg in
/-- The high marker obstruction transfers to a diagonal
two-pin chart at the first high roof. If the source also
reaches t, the diagonal row alone refutes the full source
rule: the terminal escape is impossible at the inactive top. -/
theorem high_interior_failure_transfers_to_top_squeeze
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (J : LeastObstructionBound δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (Y : y i ≤ t) (High : t < x n)
    (AW : a < w) (WY : w ≤ y i)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (First : ∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z) :
    ∃ L, t ⋖ L ∧ TopSqueeze d a t L ∧
      (Reach a t → ¬SourceRow (o) d a t δ) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨L,K⟩ := exists_covBy_of_noMaxOrder t
  have LD := (finite_end_bound hreg U J).2 _ K
  have xL : x n = L := (LD.le_of_lt ((e.shape.le _ le_rfl).trans_lt V)).antisymm (le_of_not_gt (K.2 High))
  have yL : y n = L := (LD.le_of_lt V).antisymm (xL ▸ e.shape.le _ le_rfl)
  obtain ⟨β,AB,BI,Img,_⟩ := first_marked_image_spectrum s AW WY (e.shape.right _ _ s le_rfl) Wm First
  have DA := M.choose_spec.1
  have AT := AW.le.trans (WY.trans Y)
  have DT := DA.trans_le AT
  have Move : ¬FixedBetween q t δ := fun F => U.moving
    (fun n x y H V W i s G Y => F _ _ _ H V W _ s (U.limit.1.trans G) Y)
  obtain ⟨W,WL,WT⟩ := U.base.restart.local_level hreg Move
  have Squeeze : TopSqueeze d a t L := by
    intro F FL
    let G := insert t (W ∪ F)
    have FG : F ⊆ G := fun _ m => by simp [G,m]
    have tG : t ∈ G := by simp [G]
    have WL' : W ⊆ G := fun _ m => by simp [G,m]
    obtain ⟨_,f,g,_,_,Pos,FD,FA,_,_,_,_⟩ := normalized_variable_on_region_support hreg U M Q Rows e V s R
      AW WY (fun _ Z => K.le_of_lt (Z.trans_eq yL)) (fun _ Z => K.le_of_lt (Z.trans_eq xL))
      Md Marks Img G (by
        intro z m
        rcases Finset.mem_insert.mp m with rfl|m
        · exact K.lt.trans_eq yL.symm
        exact ((Finset.mem_union.mp m).elim (WL _) (FL _)).trans_lt (K.lt.trans_eq yL.symm))
    have Bound := K.le_of_lt ((Pos.bound _ tG).trans_eq xL)
    have MarkT := WT _ WL' _ _ _ Pos (fun _ m Q => Pos.fix _ m (Q.trans_lt U.limit.1))
    have TT := Bound.antisymm MarkT
    have Small := Pos.restrict FG
    exact ⟨g,⟨Small.mono,Small.fix,fun _ m => (Small.bound _ m).trans_eq xL,Small.keep⟩,FD,TT,FA⟩
  refine ⟨L,K,Squeeze,?_⟩
  intro Rat Row
  have Canon : E 2 (triple d t L) (triple d t L) := E.refl (trip_shape DT le_rfl K.lt).left
  have Md' : Marked (Response 2 (triple d t L) (triple d t L) E E) L d d :=
    ⟨{d},by simpa using DT.trans K.lt,fun _ _ R I => (R.pin 0 (by decide) (I (Finset.mem_singleton_self _))).ge⟩
  rcases Row Canon LD.lt (i:=1) (by decide) AT le_rfl Rat Md' with ⟨Mk,_⟩|Esc
  · obtain ⟨F,FL,Test⟩ := Mk.here
    obtain ⟨f,Pos,FD,FT,FA⟩ := Squeeze F (fun _ m => K.le_of_lt (FL _ m))
    have Resp : Response 2 (triple d t L) (triple d t L) E E F f := by
      refine ⟨Pos.mono,Pos.fix,?_,Pos.bound,Pos.keep⟩
      intro j J m
      interval_cases j
      exacts [FD,FT,(lt_irrefl _ (FL _ m)).elim]
    exact FA.not_ge (Test _ _ Resp (Finset.Subset.refl _))
  · exact region_top_is_inactive hreg U Esc.active

#print axioms normalized_variable_on_region_support
#print axioms region_top_is_inactive
#print axioms high_interior_marker_failure_has_top_two_pin_witness
#print axioms high_interior_failure_transfers_to_top_squeeze
end LogicUnity.CrossRepo.DotJointPinsReachLimitTopTwoPin
