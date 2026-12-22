import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyInteriorTop
import LogicUnity.CrossRepo.DotJointPinsReachLimitImageSpectrum
import LogicUnity.CrossRepo.DotJointPinsReachLimitSuccessorClip
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitVariableImage
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitInteriorTop DotJointPinsReachLimitPlainRows DotJointPinsReachLimitSingleOrigin
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitNormalizeCeiling
open DotJointPinsReachLimitRowsOnlyInteriorTop
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

open DotJointPinsReachLimitImageSpectrum DotJointPinsReachLimitOutgoingHorizon
variable {b c : Ω}

include hreg in
/-- Below the complete reach horizon, an arbitrarily requested
finite support admits a lowering response normalized at d that
fixes the horizon and takes the literal output w exactly to a. -/
theorem normalized_compression_at_variable_image
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (Yt : y i ≤ t) (AW : a ≤ w) (WL : w ≤ l) (L : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (AW' : a < w) {P : Ω → Prop}
    (Image : UniformImage a w n x y P)
    (F : Finset Ω) (FL : ∀ z ∈ F, z ≤ l) :
    ∃ f, PosCopy (x n) d F f ∧ f d = d ∧ a ≤ f w ∧ P (f w) ∧ f l = l ∧
      ∀ z ∈ F, z < w → f z < a := by
  classical
  have da := M.choose_spec.1
  have al := reach_le (show Reach a l from Top.1)
  have dY := da.le.trans (reach_le R)
  obtain ⟨T,TL,TT⟩ := lowering_cofinal_root_fixes_horizon_from_rows hreg U M Q Top Lt
    Rows e V s R Yt L AW WL Md Wm Marks
  obtain ⟨E,EL,ET⟩ := Md
  obtain ⟨r,Reg,nz,rd,Fn,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e V s dY Yt F
  let G₀ := {o,r,d,a,w,l} ∪ F
  let G₁ := G₀ ∪ (A ∪ (E ∪ T))
  have BL (z) (m : z ∈ G₀) : z ≤ l := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,rd.le.trans (da.le.trans al),da.le.trans al,al,WL,le_rfl,FL _ m]
  have BL' (z) (m : z ∈ G₁) : z < y n := by
    simp only [G₁,Finset.mem_union] at m
    rcases m with m|m|m|m
    exacts [(BL _ m).trans_lt L,AL _ m,EL _ m,TL _ m]
  obtain ⟨G,f,Resp,I,FA,Fw,Fsmall⟩ := Image G₁ BL'
  have Fa := Fsmall a (by simp [G₁,G₀]) AW'
  have Gm : G₀ ⊆ G := Finset.subset_union_left.trans I
  have Pos : PosCopy (x n) (x 0) G₀ f :=
    (show PosCopy (x n) (x 0) G f from ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩).restrict Gm
  have lG : l ∈ G₀ := by simp [G₀]
  have aG : a ∈ G₀ := by simp [G₀]
  have dG : d ∈ G₀ := by simp [G₀]
  have wG : w ∈ G₀ := by simp [G₀]
  have Fl := TT _ _ Resp (fun _ m => I (by simp [G₁,m])) Fa
  have Fd := ET _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Fr := AT _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Bounds (z) (m : z ∈ G₀) : f z ≤ l :=
    ((BL _ m).eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun e => (Pos.mono _ m _ lG e).le)).trans_eq Fl
  have Low (z) (m : z ∈ G₀) (H : z < d) : z ≤ r := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ H).elim,da.not_gt H |>.elim,
      (da.trans_le AW).not_gt H |>.elim,
      (da.le.trans al).not_gt H |>.elim,Fn _ m H]
  have AJ : SourceRowsBefore (o) d a t δ :=
    fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have Norm := normalize_before_later_origin hreg U da AJ M Pos
    (by simp [G₀]) dG Top.1 Lt BL Bounds Reg nz rd (by simp [G₀]) Low Fr lG al Fd
    ((Pos.mono _ dG _ aG da).trans Fa) (al.trans_eq Fl.symm)
  let g := restoreThrough d f
  have Eq (z) (H : d < z) : g z = f z := if_neg H.not_ge
  refine ⟨g,Norm.restrict Finset.subset_union_right,if_pos le_rfl,
    FA.trans_eq (Eq _ (da.trans_le AW)).symm,?_,(Eq _ (da.trans_le al)).trans Fl,?_⟩
  · simpa only [Eq _ (da.trans_le AW)] using Fw
  intro z m Z
  rcases le_or_gt z d with L|L
  · exact ((if_pos L : g z = z).trans_lt (L.trans_lt da))
  · exact (Eq _ L).trans_lt (Fsmall _ (by simp [G₁,G₀,m]) Z)

#print axioms normalized_compression_at_variable_image
end LogicUnity.CrossRepo.DotJointPinsReachLimitVariableImage
