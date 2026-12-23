import LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationResidualInterface
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsFiniteGapRigidity JointPinsRoom
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationGlue DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeObstruction
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l : Ω}

def ImmediateMarker (d s l δ : Ω) : Prop :=
  ∃ (n i : ℕ) (x y : ℕ → Ω), E n x y ∧ y n < δ ∧ l ⋖ y n ∧ i < n ∧
    s ≤ x i ∧ x i < y i ∧ y i ≤ l ∧
    Marked (Response n x y E E) (y n) d d

/-- Standalone residual, on the proper-horizon branch. No hypothesis
about a previous active-level test or nested cover is required. -/
theorem proper_cut_residual (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (Ms : AnyMotion (o) d s) (Mr : AnyMotion (o) d r) (lh : l < h)
    (Lev : PrefixLevel r l) (Outer : PrefixLevel d h)
    (Max : ∀ z, PocketBelow d r z h δ → z ≤ s) :
    (∃ k b c v, s ⋖ k ∧ l ⋖ b ∧ b ⋖ c ∧ k < v ∧ v ≤ l ∧ JumpsAfter d k v c) ∨
    ImmediateMarker d s l δ ∨
    ∃ u v, s ≤ u ∧ Motion q l u v ∧ ¬AnyMotion (o) d l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,B⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨c,C⟩ := exists_covBy_of_noMaxOrder b
  by_cases Stop : RelativeHorizonStops d r s l
  · right
    have F : ¬RelativeHorizonFixed d s l δ := fun Fix =>
      (S.longer.trans B.lt).not_ge (Max _ (PocketBelow.of_through
        (relative_through_of_controls hreg P S lh Lev Stop Fix) B))
    unfold RelativeHorizonFixed at F
    push Not at F
    obtain ⟨n,i,x,y,e,V,ly,Md,si,sx,xl,N⟩ := F
    have M := (e.shape.le _ si.le).lt_of_ne N
    have byn := le_of_not_gt (B.2 ly)
    rcases byn.eq_or_lt with E | byN
    · exact .inl ⟨n,i,x,y,e,V,E ▸ B,si,sx,M,B.le_of_lt
        ((e.shape.right _ _ si le_rfl).trans_eq E.symm),Md⟩
    obtain ⟨M',Inactive⟩ := high_marker_failure_motion_at_cap hreg U PB G P S Ms Mr
      lh.le Lev Outer Stop e V si sx xl B byN Md M
    exact .inr ⟨x i,y i,sx,M',Inactive⟩
  left
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  rw [stop_floor B C] at Stop
  push Not at Stop
  obtain ⟨v,sv,vl,F⟩ := Stop
  have H := failed_relative_stop_jumps hreg U PB G P S Ms lh.le (lh.trans_le G.bound) K B C sv vl F
  obtain ⟨_,f,_,W,R⟩ := H ∅ (by simp)
  exact ⟨k,b,c,v,K,B,C,W.trans_le (JointPinsCoreHardWalls.reach_le R),vl,H⟩

theorem same_horizon_residual (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ h)
    (Ms : AnyMotion (o) d s) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel r h) (Outer : PrefixLevel d h)
    (Max : ∀ z, ThinProtectedBelow (o) d z t δ → z ≤ r) :
    (∃ k b c v, s ⋖ k ∧ h ⋖ b ∧ b ⋖ c ∧ k < v ∧ v ≤ h ∧ JumpsAfter d k v c) ∨
    ImmediateMarker d s h δ ∨
    ∃ u v, s ≤ u ∧ Motion q h u v ∧ ¬AnyMotion (o) d h := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,B⟩ := exists_covBy_of_noMaxOrder h
  obtain ⟨c,C⟩ := exists_covBy_of_noMaxOrder b
  have Ob := maximal_horizon_obstruction hreg U PB G Max Outer
  rcases G.bound.eq_or_lt with E | ht
  · subst h
    have N : ¬HorizonFixed d r t δ := by
      rcases Ob with F | F
      · exact F
      exact (lt_irrefl t F.1).elim
    unfold HorizonFixed at N
    push Not at N
    obtain ⟨n,i,x,y,e,V,ty,Md,si,rx,xt,M⟩ := N
    have sx := le_of_not_gt fun sx => M (P.fixed e V (S.longer.le.trans ty.le) Md si rx sx)
    have End := (finite_end_bound hreg U J).2 b B
    have eY := le_antisymm (End.le_of_lt V) (le_of_not_gt (B.2 ty))
    exact .inr (.inl ⟨n,i,x,y,e,V,eY ▸ B,si,sx,
      (e.shape.le _ si.le).lt_of_ne M,B.le_of_lt ((e.shape.right _ _ si le_rfl).trans_eq eY),Md⟩)
  by_cases Stop : RelativeHorizonStops d r s h
  · have HStop : HorizonStops d r h := by
      intro v j k rv vh hj jk
      obtain ⟨A, AL, AT⟩ := if H : s ≤ v then Stop H vh hj jk else
        P.stop rv (lt_of_not_ge H) (S.longer.le.trans hj.le) (.inl jk)
      obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
      have bt := le_of_not_gt (B.2 ht)
      have bk := (le_of_not_gt (B.2 hj)).trans_lt jk
      obtain ⟨T, TL, TT⟩ := no_lift_boundary hreg U PB G Mr K B.lt bt bk
      refine ⟨A ∪ T, fun z m => (Finset.mem_union.mp m).elim (AL z) (TL z), ?_⟩
      intro F a f I Q R
      by_contra! df
      exact TT (Finset.subset_union_right.trans I) Q
        (le_antisymm (AT (Finset.subset_union_left.trans I) Q R) (PB.source_above rv df R))
    have No := Ob.resolve_right (fun E => E.2 HStop)
    unfold HorizonFixed at No
    push Not at No
    obtain ⟨n,i,x,y,e,V,hy,Md,si,rx,xh,M⟩ := No
    have sx := le_of_not_gt fun sx => M (P.fixed e V (S.longer.le.trans hy.le) Md si rx sx)
    have M' := (e.shape.le _ si.le).lt_of_ne M
    rcases (le_of_not_gt (B.2 hy)).eq_or_lt with E | Y
    · exact .inr (.inl ⟨n,i,x,y,e,V,E ▸ B,si,sx,M',
        B.le_of_lt ((e.shape.right _ _ si le_rfl).trans_eq E.symm),Md⟩)
    obtain ⟨D,N⟩ := high_marker_failure_motion_at_cap hreg U PB G P S Ms Mr le_rfl Lev Outer
      Stop e V si sx xh B Y Md M'
    exact .inr (.inr ⟨x i,y i,sx,D,N⟩)
  left
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  rw [stop_floor B C] at Stop
  push Not at Stop
  obtain ⟨v,sv,vl,F⟩ := Stop
  have H := failed_relative_stop_jumps hreg U PB G P S Ms le_rfl ht K B C sv vl F
  obtain ⟨_,f,_,W,R⟩ := H ∅ (by simp)
  exact ⟨k,b,c,v,K,B,C,W.trans_le (JointPinsCoreHardWalls.reach_le R),vl,H⟩

#print axioms proper_cut_residual
#print axioms same_horizon_residual
end LogicUnity.CrossRepo.DotJointPinsAccumulationResidualInterface
