import LogicUnity.CrossRepo.DotJointPinsReachLimitLowRoofSeam

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLowForcedRise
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

def NormalizedClip (d a w c L R : Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < R) →
    ∃ f, PosCopy L d (insert c F) f ∧ f d = d ∧ f a < a ∧ f w = a ∧ f c ≤ c

include hreg in
/-- A normalized family with even one available nonraising
clip above the hinge yields a genuine motion at that clip
and then contradicts the smaller source row. The original
left roof need not lie below the clip. -/
theorem nonraising_low_interior_clip_impossible
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (DA : d < a) (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k)
    (KC : k < c) (CR : c < y n) (CT : c ≤ t) (XL : x n < δ) :
    ¬NormalizedClip d a w c (x n) (y n) := by
  classical
  intro Norm
  have WC := K.lt.trans KC
  have Move : Motion d c a w := by
    refine ⟨AW,unfold_E.mpr ⟨trip_shape DA AW.le WC,?_⟩⟩
    intro F FL
    obtain ⟨f,C,Fd,_,Fw,Fc⟩ := Norm F (fun _ m => (FL _ m).trans CR)
    have I : F ⊆ insert c F := Finset.subset_insert _ _
    have G := C.restrict I
    refine ⟨f,G.mono,G.fix,?_,fun z m =>
      (C.mono _ (I m) _ (Finset.mem_insert_self _ _) (FL _ m)).trans_le Fc,G.keep⟩
    intro z H m
    interval_cases z
    exacts [Fd,Fw,(lt_irrefl _ (FL _ m)).elim]
  let F : Finset Ω := {d,a,w,k}
  obtain ⟨f,Pos,FD,FA,FW,FC⟩ := Norm F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [DA.trans (AW.trans (WC.trans CR)),AW.trans (WC.trans CR),WC.trans CR,KC.trans CR])
  have dG : d ∈ insert c F := by simp [F]
  have aG : a ∈ insert c F := by simp [F]
  have wG : w ∈ insert c F := by simp [F]
  have kG : k ∈ insert c F := by simp [F]
  have cG : c ∈ insert c F := by simp
  have Mo : Motion d (f c) (f a) a := by
    have T := Move.map Pos dG aG wG cG
    rwa [FD,FW] at T
  have FR : Reach (f a) a := FW ▸ (P.map Pos aG wG kG).reach
  have DF := FD.symm.trans_lt (Pos.mono _ dG _ aG DA)
  have Act := (ChainActive.before hreg (.inr M) FR DF.le).resolve_left DF.ne'
  have Start : Marked (Response 2 (triple d (f a) (f c)) (triple d a (f c)) E E) (f c) d d :=
    ⟨{d},by simpa using DF.trans (FA.trans Mo.hi),
      fun _ _ P I => (P.pin 0 (by decide) (I (Finset.mem_singleton_self _))).ge⟩
  rcases Rows _ FA (no_step_of_reach FR FA) Act Mo.2 ((Pos.bound _ cG).trans XL)
      (i:=1) (by decide) FA.le (AW.le.trans (WC.le.trans CT)) FR Start with ⟨_,E⟩|Esc
  · exact FA.ne (E 1 (by decide) le_rfl)
  exact Esc.step.2 (FW.symm.trans_lt (Pos.mono _ wG _ kG K.lt))
    (Pos.mono _ kG _ cG KC)

include hreg in
/-- In the low exact branch with a successor right roof, the
roof is necessarily the next point after the pin successor.
Otherwise its predecessor gives an automatic nonraising clip. -/
theorem low_exact_successor_roof_is_adjacent_to_hinge
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (ReachY : Reach a (y i))
    (XL : y n ≤ t) (AW : a < w) (WY : w ≤ y i)
    (K : w ⋖ k) (KY : k < y n) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : ExactDrop a w n x y) (Y : Step (y n)) : k ⋖ y n := by
  classical
  obtain ⟨c,C⟩ := Y
  rcases (C.le_of_lt KY).eq_or_lt with rfl|KC
  · exact C
  exfalso
  apply nonraising_low_interior_clip_impossible (n:=n) (x:=x) (y:=y)
    hreg U M Rows M.choose_spec.1 AW K P KC C.lt (C.le.trans XL)
    ((e.shape.le _ le_rfl).trans_lt V)
  intro F FL
  obtain ⟨f,Pos,FD,FA,FW⟩ := normalized_lowering_below_low_roof hreg U M Q Rows e V s ReachY AW
    WY XL Md Marks Exact (insert c F) (by
      intro z m
      exact (Finset.mem_insert.mp m).elim (fun E => E.trans_lt C.lt) (FL _))
  exact ⟨f,Pos,FD,FA,FW,C.le_of_lt
    ((Pos.bound _ (Finset.mem_insert_self _ _)).trans_le (e.shape.le _ le_rfl))⟩

include hreg in
theorem each_inner_clip_has_finite_forced_rise_test
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k)
    (KC : k < c) (CR : c < y n) (CT : c ≤ t) (XL : x n < δ) :
    ∃ F : Finset Ω, (∀ z ∈ F, z < y n) ∧
      ∀ f, PosCopy (x n) d (insert c F) f → f d = d → f a < a → f w = a → c < f c := by
  classical
  have N := nonraising_low_interior_clip_impossible hreg U M Rows M.choose_spec.1 AW K P KC CR CT XL
  unfold NormalizedClip at N
  push Not at N
  obtain ⟨F,FL,No⟩ := N
  exact ⟨F,FL,No⟩

include hreg in
/-- The low exact branch cannot have *any* proper output
strictly beyond the hinge successor: its prescribed pin
would give an available nonraising clip. -/
theorem low_exact_every_proper_output_at_or_below_hinge_successor
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (ReachY : Reach a (y i))
    (XL : y n ≤ t) (AW : a < w) (WY : w ≤ y i)
    (K : w ⋖ k) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : ExactDrop a w n x y) :
    ∀ j < n, y j ≤ k := by
  classical
  intro j J
  apply le_of_not_gt
  intro KY
  have CY := e.shape.right _ _ J le_rfl
  apply nonraising_low_interior_clip_impossible (n:=n) (x:=x) (y:=y)
    hreg U M Rows M.choose_spec.1 AW K P KY CY (CY.le.trans XL)
    ((e.shape.le _ le_rfl).trans_lt V)
  intro F FL
  let F₀ := insert (y j) F
  have I : F ⊆ F₀ := Finset.subset_insert _ _
  have Y0 : y j ∈ F₀ := Finset.mem_insert_self _ _
  -- Normalize at d on the very same support; the normalization
  -- agrees with the response above d, so the proper pin survives.
  obtain ⟨g,Pos,FD,FA,FW,Pin⟩ := normalized_lowering_below_low_roof_with_pin hreg U M Q Rows e V s
    ReachY AW WY XL Md Marks Exact F₀ (by
      intro z m
      exact (Finset.mem_insert.mp m).elim (fun E => E.trans_lt CY) (FL _))
  exact ⟨g,Pos,FD,FA,FW,(Pin _ J Y0 (M.choose_spec.1.trans (AW.trans (K.lt.trans KY)))).trans_le
    (e.shape.le _ J.le)⟩

#print axioms nonraising_low_interior_clip_impossible
#print axioms low_exact_successor_roof_is_adjacent_to_hinge
#print axioms each_inner_clip_has_finite_forced_rise_test
#print axioms low_exact_every_proper_output_at_or_below_hinge_successor
end LogicUnity.CrossRepo.DotJointPinsReachLimitLowForcedRise
