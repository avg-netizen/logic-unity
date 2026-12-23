import LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationNestedResidual
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsRoom (Age)
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationNestedGlue DotJointPinsAccumulationRelativeBoundary
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l : Ω}

/-- An endpoint drop in the original component must retain a genuine
parameter below the enclosing root. When the first source coordinate is
already at or above r, the same responses witness the forbidden relative age. -/
theorem endpoint_drop_requires_lower_parameter
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (rl : r < l) (Lev : PrefixLevel r l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (X : x i = l) (Y : l < y i) (yh : y i ≤ h)
    (Md : Marked (Response n x y E E) (y n) d d) : x 0 < r := by
  classical
  by_contra! H
  have ry := rl.trans Y
  have Ry := (show Reach r h from G.top.1).lower ry.le yh
  obtain ⟨_, Agree⟩ := (G.row.plain hreg PB.no_incoming PB.no_cofinal) e V si ry.le
    (yh.trans G.bound) Ry Md
  have A : Age r l (y i) := by
    refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
    · intro a b u v
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 1 := by omega
      exact rl
    · intro a b u v
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 1 := by omega
      exact ry
    · intro a u
      interval_cases a
      exacts [le_rfl,Y.le]
    intro F low
    let T := insert r (insert (y i) F)
    have Sub : F ⊆ T := fun _ m => by simp [T,m]
    have rT : r ∈ T := by simp [T]
    have yT : y i ∈ T := by simp [T]
    have yy := e.shape.right _ _ si le_rfl
    obtain ⟨f, P⟩ := e.respond T (by
      intro z m
      simp only [T, Finset.mem_insert] at m
      rcases m with rfl | rfl | m
      exacts [ry.trans yy, yy, (low _ m).trans yy])
    have Fy := (P.pin _ si.le yT).trans X
    have Fr : f r = r := by
      rcases H.eq_or_lt with E | E
      · have Yr : y 0 = r := (Agree 0 (Nat.zero_le _) E.ge).symm.trans E.symm
        exact (Yr ▸ P.pin 0 (Nat.zero_le _) (Yr.symm ▸ rT)).trans E.symm
      exact P.fix _ rT E
    refine ⟨f, fun _ u _ v z => P.mono _ (Sub u) _ (Sub v) z,
      fun _ u z => P.fix _ (Sub u) (z.trans_le H), ?_,
      fun _ u => (P.mono _ (Sub u) _ yT (low _ u)).trans_eq Fy,
      fun _ _ _ e On => P.keep _ _ _ e (fun _ i => ⟨Sub (On _ i).1, Sub (On _ i).2⟩)⟩
    intro a b m
    interval_cases a
    exacts [Fr,(lt_irrefl _ (low _ m)).elim]
  exact Y.not_ge (Lev.blocks A le_rfl)

/-- Endpoint restoration through r would itself settle the endpoint:
it gives an Age row contradicting the exact relative level. -/
theorem endpoint_drop_no_fix_through_root
    (rl : r < l) (Lev : PrefixLevel r l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (si : i < n)
    (X : x i = l) (Y : l < y i) : ¬FixThrough r n x y := by
  intro Fix
  have ry := rl.trans Y
  have A : Age r l (y i) := by
    refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
    · intro a b u v
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 1 := by omega
      exact rl
    · intro a b u v
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 1 := by omega
      exact ry
    · intro a u
      interval_cases a
      exacts [le_rfl,Y.le]
    intro F low
    let T := insert r (insert (y i) F)
    have Sub : F ⊆ T := fun _ m => by simp [T,m]
    have rT : r ∈ T := by simp [T]
    have yT : y i ∈ T := by simp [T]
    have yy := e.shape.right _ _ si le_rfl
    obtain ⟨f, P, Fix'⟩ := Fix T (by
      intro z m
      simp only [T, Finset.mem_insert] at m
      rcases m with rfl | rfl | m
      exacts [ry.trans yy, yy, (low _ m).trans yy])
    have Fy := (P.pin _ si.le yT).trans X
    have Fr := Fix' r rT le_rfl
    refine ⟨f, fun _ u _ v z => P.mono _ (Sub u) _ (Sub v) z,
      fun _ u z => Fix' _ (Sub u) z.le, ?_,
      fun _ u => (P.mono _ (Sub u) _ yT (low _ u)).trans_eq Fy,
      fun _ _ _ e On => P.keep _ _ _ e (fun _ i => ⟨Sub (On _ i).1, Sub (On _ i).2⟩)⟩
    intro a b m
    interval_cases a
    exacts [Fr,(lt_irrefl _ (low _ m)).elim]
  exact Y.not_ge (Lev.blocks A le_rfl)

theorem maximal_nested_residual (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (Mr : AnyMotion (o) d r) (P : PocketBelow d r s h δ)
    (Max : ∀ b, PocketBelow d r b h δ → b ≤ s)
    (S : SourceGeometry (o) d r s t δ l)
    (Q : PocketBelow d s l l δ) (lh : l < h) (Lev : PrefixLevel r l) (Outer : PrefixLevel d h) :
    ∃ (n i : ℕ) (x y : ℕ → Ω), E n x y ∧ y n < δ ∧ i < n ∧
      x i = l ∧ l < y i ∧ y i < h ∧ x 0 < r ∧
      Marked (Response n x y E E) (y n) d d ∧ FixThrough d n x y ∧ ¬FixThrough r n x y := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have PS := relative_cut_plain hreg U PB G P (S.longer.trans lh)
  have Seed : ∃ p, p ≤ s ∧ AnyMotion (o) d p := ⟨r,P.low.le,Mr⟩
  have F : ¬FixedAtEndpoint d l δ := by
    intro Fix
    have T := nested_through_of_endpoint hreg U PB G P S PS Seed Q lh Lev Fix
    obtain ⟨z,K⟩ := exists_covBy_of_noMaxOrder l
    exact (S.longer.trans K.lt).not_ge (Max _ (PocketBelow.of_through T K))
  unfold FixedAtEndpoint at F
  push Not at F
  obtain ⟨n,i,x,y,e,V,_,Md,si,X,D⟩ := F
  have Y : l < y i := X.symm.trans_lt ((e.shape.le _ si.le).lt_of_ne D)
  have Fix := nested_endpoint_fixes_base hreg U PB G P S PS Seed Mr Q lh e V si X Y Md
  have pos := nested_endpoint_position hreg U PB G P S PS Seed Mr Q lh Outer e V si X Y Md
  exact ⟨n,i,x,y,e,V,si,X,Y,pos.1,endpoint_drop_requires_lower_parameter hreg PB G (P.low.trans S.longer) Lev e V si X Y pos.1.le Md,Md,Fix,endpoint_drop_no_fix_through_root (P.low.trans S.longer) Lev e si X Y⟩

#print axioms endpoint_drop_requires_lower_parameter
#print axioms endpoint_drop_no_fix_through_root
#print axioms maximal_nested_residual
end LogicUnity.CrossRepo.DotJointPinsAccumulationNestedResidual
