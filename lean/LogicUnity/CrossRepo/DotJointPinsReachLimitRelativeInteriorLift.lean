import LogicUnity.CrossRepo.DotJointPinsReachLimitTerminalHorizon

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRelativeInteriorLift
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitInteriorExact DotJointPinsReachLimitBoundedInteriorClip
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d q t δ w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- A relative age above all the proper outputs lifts the
whole row and its exact lowering relation; the first input
need not be equal to the age parameter. -/
theorem lift_exact_drop_through_age
    (e : E n x y) (N : 0 < n) (AW : a < w)
    (P : ∀ j < n, y j ≤ w) (T : Age w (y n) c)
    (X : ExactDrop a w n x y) :
    E n x (Function.update y n c) ∧ ExactDrop a w n x (Function.update y n c) := by
  classical
  have X0 := (e.shape.le 0 (Nat.zero_le _)).trans (P _ N)
  have YY (i : ℕ) (I : i < n) : Function.update y n c i = y i :=
    Function.update_of_ne I.ne _ _
  have YN : Function.update y n c n = c := Function.update_self ..
  have Shape' : Shape n x (Function.update y n c) := by
    refine ⟨e.shape.left,?_,?_⟩
    · intro i j H J
      rw [YY _ (H.trans_le J)]
      rcases J.eq_or_lt with rfl|J
      · rw [YN]
        exact (e.shape.right _ _ H le_rfl).trans_le T.le
      rw [YY _ J]
      exact e.shape.right _ _ H J.le
    · intro i I
      rcases I.eq_or_lt with rfl|I
      · rw [YN]
        exact (e.shape.le _ le_rfl).trans T.le
      rw [YY _ I]
      exact e.shape.le _ I.le
  have Work : ExactDrop a w n x (Function.update y n c) := by
    intro F FL
    let H := insert a (insert w F)
    have Hlow (z) (m : z ∈ H) : z < c := by
      simp only [H,Finset.mem_insert] at m
      rcases m with rfl|rfl|m
      exacts [AW.trans (T.lo.trans_le T.le),T.lo.trans_le T.le,(FL _ m).trans_eq YN]
    obtain ⟨g,G⟩ := JointPins.E.respond T H Hlow
    have I : F ⊆ H := fun _ m => by simp [H,m]
    have wH : w ∈ H := by simp [H]
    have aH : a ∈ H := by simp [H]
    have GW : g w = w := G.pin 0 (by decide) wH
    have GA := G.fix _ aH AW
    have Eq (z) (m : z ∈ H) (L : z ≤ w) : g z = z := L.eq_or_lt.elim
      (fun E => E.symm ▸ GW) (G.fix _ m)
    let H' := H.image g
    have Low (z) (m : z ∈ H') : z < y n := by
      obtain ⟨v,L,rfl⟩ := Finset.mem_image.mp m
      exact G.bound _ L
    obtain ⟨B,f,Resp,J,Fa,Fw⟩ := X H' Low
    have W (z) (m : z ∈ H) : g z ∈ B := J (Finset.mem_image_of_mem _ m)
    refine ⟨F,f ∘ g,⟨?_,?_,?_,?_,?_⟩,Finset.Subset.refl _,?_,?_⟩
    · intro z m w h L
      exact Resp.mono _ (W _ (I m)) _ (W _ (I h)) (G.mono _ (I m) _ (I h) L)
    · intro z m L
      have A' := Eq _ (I m) (L.le.trans X0)
      exact (congrArg f A').trans (Resp.fix _ (A' ▸ W _ (I m)) L)
    · intro j J m
      rcases J.eq_or_lt with rfl|J
      · exact (lt_irrefl _ (FL _ m)).elim
      have R := YY _ J
      have M : y j ∈ F := R ▸ m
      have A' := Eq _ (I M) (P _ J)
      exact (congrArg (f ∘ g) R).trans ((congrArg f A').trans
        (Resp.pin _ J.le (A' ▸ W _ (I M))))
    · intro z m
      exact Resp.bound _ (W _ (I m))
    · intro n x y E On
      exact Resp.keep _ _ _ (G.keep _ _ _ E (fun j K => ⟨I (On _ K).1,I (On _ K).2⟩))
        (fun j K => ⟨W _ (I (On _ K).1),W _ (I (On _ K).2)⟩)
    · exact (congrArg f GA).trans_lt Fa
    exact (congrArg f GW).trans Fw
  exact ⟨unfold_E.mpr ⟨Shape',fun F L =>
    (Work F L).elim (fun G ⟨f,P,I,_,_⟩ => ⟨f,⟨fun _ m _ n => P.mono _ (I m) _ (I n),
      fun _ m => P.fix _ (I m),fun j J m => P.pin j J (I m),
      fun _ m => P.bound _ (I m),
      fun n x y e On => P.keep _ _ _ e (fun j J => ⟨I (On _ J).1,I (On _ J).2⟩)⟩⟩)⟩,Work⟩

theorem lift_mark_at_larger_roof (C : y n ≤ c)
    (M : Marked (Response n x y E E) (y n) a b) :
    Marked (Response n x (Function.update y n c) E E) (Function.update y n c n) a b := by
  classical
  obtain ⟨A,L,T⟩ := M
  refine ⟨A,fun z m => (L _ m).trans_le C |>.trans_eq (Function.update_self n c y).symm,?_⟩
  intro G f R I
  let G₀ := G.filter (· < y n)
  have J : G₀ ⊆ G := fun _ m => (Finset.mem_filter.mp m).1
  have R' : Response n x y E E G₀ f := by
    refine ⟨fun _ m _ h => R.mono _ (J m) _ (J h),fun _ m => R.fix _ (J m),?_,
      fun _ m => R.bound _ (J m),?_⟩
    · intro j H m
      rcases H.eq_or_lt with rfl|H
      · exact (lt_irrefl _ (Finset.mem_filter.mp m).2).elim
      have Edit : Function.update y n c j = y j := Function.update_of_ne H.ne c y
      have Pin := R.pin j H.le (Edit.symm ▸ J m)
      exact (congrArg f Edit).symm.trans Pin
    · intro n x y E On
      exact R.keep _ _ _ E (fun j H => ⟨J (On _ H).1,J (On _ H).2⟩)
  exact T _ _ R' (fun z m => Finset.mem_filter.mpr ⟨I m,L _ m⟩)

include hreg in
/-- For a bounded exact interior row, a relative age lift
past the old roof would create the room needed to clip and
descend. Consequently its roof is a real parameter level when
the successor roof is available. -/
theorem bounded_exact_interior_forces_prefix_level
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (AW : a < w) (K : w ⋖ k) (Pin : DirectPin a w k)
    (P : ∀ j < n, y j ≤ w)
    (L : k < y n) (B : y n ≤ t) (Succ : y n ⋖ c) (Cd : c < δ)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : ExactDrop a w n x y) :
    PrefixLevel w (y n) := by
  have WR := K.lt.trans L
  apply (prefix_level_iff WR Succ).mpr
  intro Age
  obtain ⟨E,X⟩ := lift_exact_drop_through_age e (Nat.zero_lt_of_lt s) AW P Age Exact
  have Eq : Function.update y n c i = y i := Function.update_of_ne s.ne _ _
  have Roof : Function.update y n c n = c := Function.update_self ..
  exact no_exact_interior_pin_below_earlier_clip hreg U M Q Rows E (Roof.trans_lt Cd)
    s (Eq.symm ▸ R) (Eq.trans_le Yt) AW K Pin L (Succ.lt.trans_eq Roof.symm) (e.shape.le _ le_rfl) B
    (lift_mark_at_larger_roof Succ.le Md)
    (fun _ H => lift_mark_at_larger_roof Succ.le (Marks _ H)) X

#print axioms lift_exact_drop_through_age
#print axioms lift_mark_at_larger_roof
#print axioms bounded_exact_interior_forces_prefix_level
end LogicUnity.CrossRepo.DotJointPinsReachLimitRelativeInteriorLift
