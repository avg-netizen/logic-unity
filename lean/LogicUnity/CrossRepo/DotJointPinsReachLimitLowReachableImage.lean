import LogicUnity.CrossRepo.DotJointPinsReachLimitLowVariableImage
import LogicUnity.CrossRepo.DotJointPinsReachLimitLowRoofSeam

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLowReachableImage
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitLowRoofSeam DotJointPinsReachLimitLowExactClip
open DotJointPinsReachLimitInteriorExact
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d q t δ w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

open DotJointPinsReachLimitImageSpectrum DotJointPinsReachLimitLowVariableImage
def ImageClip (d a β w c L R : Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < R) →
    ∃ f, PosCopy L d (insert c F) f ∧ f d = d ∧ f β < a ∧ f w = β ∧ f c ≤ c

include hreg in
/-- A normalized family with even one available nonraising
clip above the hinge yields a genuine motion at that clip
and then contradicts the smaller source row. The original
left roof need not lie below the clip. -/
theorem nonraising_exact_reachable_image_clip_impossible
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    {β : Ω} (DA : d < a) (AB : a ≤ β) (BW : β < w) (K : w ⋖ k) (P : Reach β w)
    (KC : k < c) (CR : c < y n) (CT : c ≤ t) (XL : x n < δ) :
    ¬ImageClip d a β w c (x n) (y n) := by
  classical
  intro Norm
  have WC := K.lt.trans KC
  have DB := DA.trans_le AB
  have Move : Motion d c β w := by
    refine ⟨BW,unfold_E.mpr ⟨trip_shape DB BW.le WC,?_⟩⟩
    intro F FL
    obtain ⟨f,C,Fd,_,Fw,Fc⟩ := Norm F (fun _ m => (FL _ m).trans CR)
    have I : F ⊆ insert c F := Finset.subset_insert _ _
    have G := C.restrict I
    refine ⟨f,G.mono,G.fix,?_,fun z m =>
      (C.mono _ (I m) _ (Finset.mem_insert_self _ _) (FL _ m)).trans_le Fc,G.keep⟩
    intro z H m
    interval_cases z
    exacts [Fd,Fw,(lt_irrefl _ (FL _ m)).elim]
  let F : Finset Ω := {d,β,w,k}
  obtain ⟨f,Pos,FD,FA,FW,FC⟩ := Norm F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [DB.trans (BW.trans (WC.trans CR)),BW.trans (WC.trans CR),WC.trans CR,KC.trans CR])
  have dG : d ∈ insert c F := by simp [F]
  have aG : β ∈ insert c F := by simp [F]
  have wG : w ∈ insert c F := by simp [F]
  have kG : k ∈ insert c F := by simp [F]
  have cG : c ∈ insert c F := by simp
  have Mo : Motion d (f c) (f β) β := by
    have T := Move.map Pos dG aG wG cG
    rwa [FD,FW] at T
  have FR' : Reach (f β) (f w) := Pos.keep _ _ _ P (fun _ _ => ⟨aG,wG⟩)
  have FR : Reach (f β) β := FW ▸ FR'
  have DF := FD.symm.trans_lt (Pos.mono _ dG _ aG DB)
  have FRa := FR.lower FA.le AB
  have Act := (ChainActive.before hreg (.inr M) FRa DF.le).resolve_left DF.ne'
  have Start : Marked (Response 2 (triple d (f β) (f c)) (triple d β (f c)) E E) (f c) d d :=
    ⟨{d},by simpa using DF.trans ((FA.trans_le AB).trans Mo.hi),
      fun _ _ P I => (P.pin 0 (by decide) (I (Finset.mem_singleton_self _))).ge⟩
  rcases Rows _ FA (no_step_of_reach FRa FA) Act Mo.2 ((Pos.bound _ cG).trans XL)
      (i:=1) (by decide) (FA.le.trans AB) (BW.le.trans (WC.le.trans CT)) FR Start with ⟨_,E⟩|Esc
  · exact (FA.trans_le AB).ne (E 1 (by decide) le_rfl)
  exact Esc.step.2 (FW.symm.trans_lt (Pos.mono _ wG _ kG K.lt))
    (Pos.mono _ kG _ cG KC)


include hreg in
/-- The low exclusion of late literal pins extends to any
exact compression image below w which reaches w, not just
the bottom image a. -/
theorem low_exact_reachable_image_excludes_late_literal_pins
    {β : Ω} (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (ReachY : Reach a (y i))
    (XL : y n ≤ t) (AW : a < w) (WY : w ≤ y i)
    (K : w ⋖ k) (AB : a ≤ β) (BW : β < w) (P : Reach β w)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : UniformImage a w n x y (· = β)) :
    ∀ j < n, y j ≤ k := by
  classical
  intro j J
  apply le_of_not_gt
  intro KY
  have CY := e.shape.right _ _ J le_rfl
  apply nonraising_exact_reachable_image_clip_impossible (n:=n) (x:=x) (y:=y)
    hreg U M Rows M.choose_spec.1 AB BW K P KY CY (CY.le.trans XL)
    ((e.shape.le _ le_rfl).trans_lt V)
  intro F FL
  let F₀ := insert (y j) F
  let G := insert β F₀
  have I : F₀ ⊆ G := Finset.subset_insert _ _
  have Y0 : y j ∈ F₀ := Finset.mem_insert_self _ _
  have B0 : β ∈ G := Finset.mem_insert_self _ _
  obtain ⟨A,f,g,Resp,Sub,Pos,FD,_,_,FW,Small,Eq⟩ := normalized_variable_below_low_roof hreg U M Q Rows e V s
    ReachY AW WY XL Md Marks Exact G (by
      intro z m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact BW.trans (WY.trans_lt (e.shape.right _ _ s le_rfl))
      exact (Finset.mem_insert.mp m).elim (fun E => E.trans_lt CY) (FL _))
  refine ⟨g,Pos.restrict I,FD,(Eq _ (M.choose_spec.1.trans_le AB)).trans_lt (Small _ B0 BW),
    (Eq _ (M.choose_spec.1.trans AW)).trans FW,?_⟩
  exact ((Eq _ (M.choose_spec.1.trans (AW.trans (K.lt.trans KY)))).trans
    (Resp.pin _ J.le (Sub (I Y0)))).trans_le (e.shape.le _ J.le)

#print axioms nonraising_exact_reachable_image_clip_impossible
#print axioms low_exact_reachable_image_excludes_late_literal_pins
end LogicUnity.CrossRepo.DotJointPinsReachLimitLowReachableImage
