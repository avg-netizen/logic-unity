import LogicUnity.CrossRepo.DotJointPinsReachLimitImageSpectrum
import LogicUnity.CrossRepo.DotJointPinsReachLimitBoundedInteriorClip
import LogicUnity.CrossRepo.DotJointPinsReachLimitRelativeInteriorLift
import LogicUnity.CrossRepo.JointPinsClosureReflectInterval
import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorExact
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLowVariableImage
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

include hreg in
/-- An exact drop under a left-roof bound gives normalized
responses on the complete finite test at any intervening clip. -/
theorem normalized_variable_below_low_roof
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (AW : a < w) (WY : w ≤ y i) (Ct : y n ≤ t)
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
  exact ⟨G,f,g,Resp,Finset.subset_union_right.trans Gm,Norm.restrict Finset.subset_union_right,
    if_pos le_rfl,(Eq _ da).trans_lt Fa,FA,Fw,fun z m L => Small _ (by simp [G₁,G₀,m]) L,Eq⟩



include hreg in
/-- Even varying right images must carry the successor as
their actual immediate successor on the same finite reply. -/
theorem low_variable_successor_images_are_paired
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (AW : a < w) (WY : w ≤ y i) (Ct : y n ≤ t)
    (K : w ⋖ k) (KY : k < y n) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    {B : Ω → Prop} (Image : UniformImage a w n x y B)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ G f, Response n x y E E G f ∧ insert k (insert w F) ⊆ G ∧
      a ≤ f w ∧ B (f w) ∧ (∀ z ∈ F, z < w → f z < a) ∧ f w ⋖ f k := by
  classical
  let F₀ := {d,a,w,k} ∪ F
  have da := M.choose_spec.1
  have FG : F ⊆ F₀ := Finset.subset_union_right
  have d0 : d ∈ F₀ := by simp [F₀]
  have a0 : a ∈ F₀ := by simp [F₀]
  have w0 : w ∈ F₀ := by simp [F₀]
  have k0 : k ∈ F₀ := by simp [F₀]
  obtain ⟨G,f,g,Resp,I,Pos,FD,FA,FW,FB,Small,Eq⟩ := normalized_variable_below_low_roof hreg U M Q Rows e V s R
    AW WY Ct Md Marks Image F₀ (by
      intro z m
      simp only [F₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl)|m
      exacts [da.trans (AW.trans (K.lt.trans KY)),AW.trans (K.lt.trans KY),K.lt.trans KY,KY,FL _ m])
  have Mo := P.motion da AW
  have R' := P.map Pos a0 w0 k0
  have GW := Eq _ (da.trans AW)
  have GK := Eq _ (da.trans (AW.trans K.lt))
  have Ro : Reach (g a) a := R'.reach.lower FA.le (FW.trans_eq GW.symm)
  have D' := FD.symm.trans_lt (Pos.mono _ d0 _ a0 da)
  have Act := (ChainActive.before hreg (.inr M) Ro D'.le).resolve_left D'.ne'
  have Move : Motion d (g k) (g a) (g w) := by
    have T := Mo.map Pos d0 a0 w0 k0
    rwa [FD] at T
  have Start : Marked (Response 2 (triple d (g a) (g k)) (triple d (g w) (g k)) E E) (g k) d d :=
    ⟨{d},by simpa using D'.trans (Move.1.trans Move.hi),
      fun _ _ P I => (P.pin 0 (by decide) (I (Finset.mem_singleton_self _))).ge⟩
  have WT : g w ≤ t := (Pos.bound _ w0).le.trans ((e.shape.le _ le_rfl).trans Ct)
  have Non : ¬Step (g a) := no_step_of_reach Ro FA
  rcases Rows _ FA Non Act Move.2
    ((Pos.bound _ k0).trans_le (e.shape.le _ le_rfl) |>.trans V) (i:=1) (by decide) Move.1.le
    WT R'.reach Start with ⟨_,E⟩|Esc
  · exact (Move.1.ne (E 1 (by decide) le_rfl)).elim
  refine ⟨G,f,Resp,?_,FW,FB,fun z m => Small _ (FG m),GW ▸ GK ▸ Esc.step⟩
  intro z m
  simp only [Finset.mem_insert] at m
  rcases m with rfl|rfl|m
  exacts [I k0,I w0,I (FG m)]

include hreg in
/-- With a literal output at the pin successor, adjacency
forces one and the same exact image for the hinge on every
finite support. A genuinely cofinal image branch must avoid
both coordinates of the pair. -/
theorem low_literal_successor_forces_exact_image
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (AW : a < w) (WY : w ≤ y i) (Ct : y n ≤ t)
    (K : w ⋖ k) (KY : k < y n) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    {B : Ω → Prop} (Image : UniformImage a w n x y B)
    {j : ℕ} (J : j < n) (YK : y j = k) :
    ∃ b, b ⋖ x j ∧ a ≤ b ∧ B b ∧ UniformImage a w n x y (· = b) := by
  have Build := low_variable_successor_images_are_paired hreg U M Q Rows e V s R AW WY Ct
    K KY P Md Marks Image
  obtain ⟨G,f,Resp,I,FW,BW,_,Pair⟩ := Build ∅ (by simp)
  have Kimg := (congrArg f YK).symm.trans (Resp.pin _ J.le (YK.symm ▸ I (Finset.mem_insert_self _ _)))
  refine ⟨f w,Kimg ▸ Pair,FW,BW,?_⟩
  intro F FL
  obtain ⟨G',g,S,I',GW,_,Small,Gap⟩ := Build F FL
  have K' := (congrArg g YK).symm.trans (S.pin _ J.le (YK.symm ▸ I' (Finset.mem_insert_self _ _)))
  have Pair' : g w ⋖ x j := K' ▸ Gap
  have P' : f w ⋖ x j := Kimg ▸ Pair
  have Eq : g w = f w := le_antisymm
    (le_of_not_gt fun L => P'.2 L Pair'.lt)
    (le_of_not_gt fun L => Pair'.2 L P'.lt)
  exact ⟨G',g,S,fun _ m => I' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)),GW,Eq,Small⟩

#print axioms normalized_variable_below_low_roof
#print axioms low_variable_successor_images_are_paired
#print axioms low_literal_successor_forces_exact_image
end LogicUnity.CrossRepo.DotJointPinsReachLimitLowVariableImage
