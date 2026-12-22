import LogicUnity.CrossRepo.DotJointPinsReachLimitBoundedInteriorClip
import LogicUnity.CrossRepo.DotJointPinsReachLimitRelativeInteriorLift
import LogicUnity.CrossRepo.JointPinsClosureReflectInterval
import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorExact
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLowExactClip
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitInteriorTop DotJointPinsReachLimitPlainRows DotJointPinsReachLimitSingleOrigin
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitNormalizeCeiling
open DotJointPinsReachLimitBoundedInteriorClip DotJointPinsReachLimitRelativeInteriorLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

open DotJointPinsReachLimitInteriorExact DotJointPinsReachLimitAllOriginFloor
variable {c : Ω}

include hreg in
/-- An exact drop under a left-roof bound gives normalized
responses on the complete finite test at any intervening clip. -/
theorem normalized_lowering_below_low_roof
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (AW : a < w) (WY : w ≤ y i) (Ct : y n ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : ExactDrop a w n x y)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ f, PosCopy (x n) d F f ∧ f d = d ∧ f a < a ∧ f w = a := by
  classical
  have da := M.choose_spec.1
  have WY' := WY.trans_lt (e.shape.right _ _ s le_rfl)
  have Yt := (e.shape.right _ _ s le_rfl).le.trans Ct
  have dY := da.le.trans (reach_le R)
  have Md' := Md
  obtain ⟨E,EL,ET⟩ := Md'
  obtain ⟨r,Reg,nz,rd,Fn,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e V s dY Yt F
  let G₀ := {o,r,d,a,w,y i} ∪ F
  let G₁ := G₀ ∪ (A ∪ E)
  have BL (z) (m : z ∈ G₀) : z ≤ t := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,rd.le.trans (da.le.trans (AW.le.trans (WY'.le.trans Ct))),
      da.le.trans (AW.le.trans (WY'.le.trans Ct)),AW.le.trans (WY'.le.trans Ct),WY'.le.trans Ct,Yt,
      (FL _ m).le.trans Ct]
  have BL' (z) (m : z ∈ G₁) : z < y n := by
    simp only [G₁,Finset.mem_union] at m
    rcases m with m|m|m
    · simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
      exacts [(botElem_le hreg d).trans_lt (da.trans (AW.trans WY')),
        rd.le.trans_lt (da.trans (AW.trans WY')),da.trans (AW.trans WY'),AW.trans WY',WY',
        e.shape.right _ _ s le_rfl,FL _ m]
    exacts [AL _ m,EL _ m]
  obtain ⟨G,f,Resp,I,Fa,Fw⟩ := Exact G₁ BL'
  have Gm : G₀ ⊆ G := Finset.subset_union_left.trans I
  have Pos : PosCopy (x n) (x 0) G₀ f :=
    (show PosCopy (x n) (x 0) G f from ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩).restrict Gm
  have lG : y i ∈ G₀ := by simp [G₀]
  have aG : a ∈ G₀ := by simp [G₀]
  have dG : d ∈ G₀ := by simp [G₀]
  have wG : w ∈ G₀ := by simp [G₀]
  have Fd := ET _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Fr := AT _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Bounds (z) (m : z ∈ G₀) : f z ≤ t := (Pos.bound _ m).le.trans ((e.shape.le _ le_rfl).trans Ct)
  have Low (z) (m : z ∈ G₀) (H : z < d) : z ≤ r := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ H).elim,da.not_gt H |>.elim,
      (da.trans AW).not_gt H |>.elim,(dY).not_gt H |>.elim,Fn _ m H]
  have AJ : SourceRowsBefore (o) d a t δ :=
    fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have Norm := normalize_before_ordered_ceiling hreg U da AJ M Pos
    (by simp [G₀]) dG (AW.le.trans (WY'.le.trans Ct)) le_rfl BL Bounds Reg nz rd (by simp [G₀]) Low Fr lG (reach_le R) Fd
    ((Pos.mono _ dG _ aG da).trans Fa) ((all_origin_floor hreg Q U M AJ e V s R Yt Md Marks).1.trans_eq
    (Resp.pin _ s.le (Gm lG)).symm)
  let g := restoreThrough d f
  have Eq (z) (H : d < z) : g z = f z := if_neg H.not_ge
  refine ⟨g,Norm.restrict Finset.subset_union_right,if_pos le_rfl,
    (Eq _ da).trans_lt Fa,(Eq _ (da.trans AW)).trans Fw⟩


include hreg in
/-- An exact drop under a left-roof bound gives normalized
responses on the complete finite test at any intervening clip. -/
theorem normalized_lowering_below_low_roof_with_pin
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (AW : a < w) (WY : w ≤ y i) (Ct : y n ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : ExactDrop a w n x y)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ f, PosCopy (x n) d F f ∧ f d = d ∧ f a < a ∧ f w = a ∧
      ∀ j < n, y j ∈ F → d < y j → f (y j) = x j := by
  classical
  have da := M.choose_spec.1
  have WY' := WY.trans_lt (e.shape.right _ _ s le_rfl)
  have Yt := (e.shape.right _ _ s le_rfl).le.trans Ct
  have dY := da.le.trans (reach_le R)
  have Md' := Md
  obtain ⟨E,EL,ET⟩ := Md'
  obtain ⟨r,Reg,nz,rd,Fn,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e V s dY Yt F
  let G₀ := {o,r,d,a,w,y i} ∪ F
  let G₁ := G₀ ∪ (A ∪ E)
  have BL (z) (m : z ∈ G₀) : z ≤ t := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,rd.le.trans (da.le.trans (AW.le.trans (WY'.le.trans Ct))),
      da.le.trans (AW.le.trans (WY'.le.trans Ct)),AW.le.trans (WY'.le.trans Ct),WY'.le.trans Ct,Yt,
      (FL _ m).le.trans Ct]
  have BL' (z) (m : z ∈ G₁) : z < y n := by
    simp only [G₁,Finset.mem_union] at m
    rcases m with m|m|m
    · simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
      exacts [(botElem_le hreg d).trans_lt (da.trans (AW.trans WY')),
        rd.le.trans_lt (da.trans (AW.trans WY')),da.trans (AW.trans WY'),AW.trans WY',WY',
        e.shape.right _ _ s le_rfl,FL _ m]
    exacts [AL _ m,EL _ m]
  obtain ⟨G,f,Resp,I,Fa,Fw⟩ := Exact G₁ BL'
  have Gm : G₀ ⊆ G := Finset.subset_union_left.trans I
  have Pos : PosCopy (x n) (x 0) G₀ f :=
    (show PosCopy (x n) (x 0) G f from ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩).restrict Gm
  have lG : y i ∈ G₀ := by simp [G₀]
  have aG : a ∈ G₀ := by simp [G₀]
  have dG : d ∈ G₀ := by simp [G₀]
  have wG : w ∈ G₀ := by simp [G₀]
  have Fd := ET _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Fr := AT _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Bounds (z) (m : z ∈ G₀) : f z ≤ t := (Pos.bound _ m).le.trans ((e.shape.le _ le_rfl).trans Ct)
  have Low (z) (m : z ∈ G₀) (H : z < d) : z ≤ r := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ H).elim,da.not_gt H |>.elim,
      (da.trans AW).not_gt H |>.elim,(dY).not_gt H |>.elim,Fn _ m H]
  have AJ : SourceRowsBefore (o) d a t δ :=
    fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have Norm := normalize_before_ordered_ceiling hreg U da AJ M Pos
    (by simp [G₀]) dG (AW.le.trans (WY'.le.trans Ct)) le_rfl BL Bounds Reg nz rd (by simp [G₀]) Low Fr lG (reach_le R) Fd
    ((Pos.mono _ dG _ aG da).trans Fa) ((all_origin_floor hreg Q U M AJ e V s R Yt Md Marks).1.trans_eq
    (Resp.pin _ s.le (Gm lG)).symm)
  let g := restoreThrough d f
  have Eq (z) (H : d < z) : g z = f z := if_neg H.not_ge
  refine ⟨g,Norm.restrict Finset.subset_union_right,if_pos le_rfl,
    (Eq _ da).trans_lt Fa,(Eq _ (da.trans AW)).trans Fw,?_⟩
  intro j J mem L
  exact (Eq _ L).trans (Resp.pin _ J.le (Gm (Finset.mem_union_right _ mem)))


include hreg in
/-- Width-free reduction: a low exact interior failure can
be read as a literal two-pin row with the same two roofs.
No other proper output has to be retained. -/
theorem low_exact_interior_canonical_row
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (AW : a < w) (WY : w ≤ y i) (Ct : y n ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : ExactDrop a w n x y) :
    E 2 (triple d a (x n)) (triple d w (y n)) ∧
      ExactDrop a w 2 (triple d a (x n)) (triple d w (y n)) := by
  classical
  have da := M.choose_spec.1
  have WY' := WY.trans_lt (e.shape.right _ _ s le_rfl)
  have AJ : SourceRowsBefore (o) d a t δ :=
    fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have AX := (all_origin_floor hreg Q U M AJ e V s R ((e.shape.right _ _ s le_rfl).le.trans Ct) Md Marks).1
  have Work (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
      ∃ f, Response 2 (triple d a (x n)) (triple d w (y n)) E E F f ∧ f a < a ∧ f w = a := by
    obtain ⟨f,P,Fd,Fa,Fw⟩ := normalized_lowering_below_low_roof hreg U M Q Rows e V s
      R AW WY Ct Md Marks Exact F FL
    refine ⟨f,⟨P.mono,P.fix,?_,P.bound,P.keep⟩,Fa,Fw⟩
    intro z h m
    interval_cases z
    · exact Fd
    · exact Fw
    · exact (lt_irrefl _ (FL _ m)).elim
  refine ⟨unfold_E.mpr ⟨⟨(trip_shape da le_rfl (AX.trans_lt (e.shape.left _ _ s le_rfl))).left,
    (trip_shape da AW.le WY').right,?_⟩,?_⟩,?_⟩
  · intro z h
    interval_cases z
    · exact le_rfl
    · exact AW.le
    · exact e.shape.le _ le_rfl
  · intro F FL
    obtain ⟨f,R,_,_⟩ := Work F FL
    exact ⟨f,R⟩
  · intro F FL
    obtain ⟨f,R,Fa,Fw⟩ := Work F FL
    exact ⟨F,f,R,Finset.Subset.refl _,Fa,Fw⟩

include hreg in
theorem low_exact_successor_image_is_paired
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (AW : a < w) (WY : w ≤ y i) (Ct : y n ≤ t)
    (K : w ⋖ k) (KY : k < y n) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : ExactDrop a w n x y)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ f, PosCopy (x n) d F f ∧ f d = d ∧ f a < a ∧ f w = a ∧ a ⋖ f k := by
  classical
  let G := {d,a,w,k} ∪ F
  have da := M.choose_spec.1
  have FG : F ⊆ G := Finset.subset_union_right
  have dG : d ∈ G := by simp [G]
  have aG : a ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  obtain ⟨f,Pos,FD,FA,FW⟩ := normalized_lowering_below_low_roof hreg U M Q Rows e V s R
    AW WY Ct Md Marks Exact G (by
      intro z m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl)|m
      exacts [da.trans (AW.trans (K.lt.trans KY)),AW.trans (K.lt.trans KY),K.lt.trans KY,KY,FL _ m])
  have Mo := P.motion da AW
  have R' := P.map Pos aG wG kG
  have Ro : Reach (f a) a := FW ▸ R'.reach
  have D' := FD.symm.trans_lt (Pos.mono _ dG _ aG da)
  have Act := (ChainActive.before hreg (.inr M) Ro D'.le).resolve_left D'.ne'
  have Move : Motion d (f k) (f a) a := by
    have T := Mo.map Pos dG aG wG kG
    rwa [FD,FW] at T
  have Start : Marked (Response 2 (triple d (f a) (f k)) (triple d a (f k)) E E) (f k) d d :=
    ⟨{d},by simpa using D'.trans (FA.trans Move.hi),
      fun _ _ P I => (P.pin 0 (by decide) (I (Finset.mem_singleton_self _))).ge⟩
  rcases Rows _ FA (no_step_of_reach Ro FA) Act Move.2
    ((Pos.bound _ kG).trans_le (e.shape.le _ le_rfl) |>.trans V) (i:=1) (by decide) FA.le
    (AW.le.trans (WY.trans ((e.shape.right _ _ s le_rfl).le.trans Ct))) Ro Start with ⟨_,E⟩|Esc
  · exact (FA.ne (E 1 (by decide) le_rfl)).elim
  exact ⟨f,Pos.restrict FG,FD,FA,FW,Esc.step⟩

#print axioms normalized_lowering_below_low_roof
#print axioms normalized_lowering_below_low_roof_with_pin
#print axioms low_exact_interior_canonical_row
#print axioms low_exact_successor_image_is_paired
end LogicUnity.CrossRepo.DotJointPinsReachLimitLowExactClip
