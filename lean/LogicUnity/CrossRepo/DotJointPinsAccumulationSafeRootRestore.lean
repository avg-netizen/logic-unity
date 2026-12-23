import LogicUnity.CrossRepo.DotJointPinsAccumulationRestoreRoot
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationSafeRootRestore
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationNestedGlue
open DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationInactiveComponent
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l : Ω}

/-- Restore through the safe successor of the enclosing root, not just
through the moving root. This handles the short pin at the root while
preserving every tested positive row. -/
theorem no_fixed_base_relative_cap_crossing (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (Mr : AnyMotion (o) d r) (rl : r < l) (lh : l ≤ h) (Lev : PrefixLevel r l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (rx : x i ≥ r) (xl : x i ≤ l) (ly : l < y i) (yh : y i ≤ h)
    (Md : Marked (Response n x y E E) (y n) d d) (Fix : FixThrough d n x y) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨b,B⟩ := exists_covBy_of_noMaxOrder h
  have kl := le_of_not_gt (K.2 rl)
  have kh := kl.trans lh
  have Safe := QuietObstruction.safe_succ hreg U Mr K (kh.trans G.bound)
  have Guard := (G.row.plain hreg PB.no_incoming PB.no_cofinal).restrict PB.low.le G.top.1
    (G.bound.trans_lt U.base.bound) G.bound (.inr K) Safe
  have Below := Guard.fix_below hreg U G.bound b (fun _ z => B.le_of_lt z)
  obtain ⟨A, AL, AT⟩ := Lev
  have ry := rl.trans ly
  have yY := e.shape.right _ _ si le_rfl
  have RY := (show Reach r h from G.top.1).lower ry.le yh
  obtain ⟨M, ML, MT⟩ := ((G.row.plain hreg PB.no_incoming PB.no_cofinal) e V si ry.le
    (yh.trans G.bound) RY Md).1
  let T := {o,d,r,k,l,y i} ∪ (M ∪ A)
  have Sub : A ⊆ T := fun _ z => by simp [T,z]
  have dT : d ∈ T := by simp [T]
  have rT : r ∈ T := by simp [T]
  have kT : k ∈ T := by simp [T]
  have lT : l ∈ T := by simp [T]
  have yT : y i ∈ T := by simp [T]
  obtain ⟨f,P,Z⟩ := Fix T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | m | m
    exacts [(botElem_le hreg _).trans_lt (ry.trans yY), PB.low.trans (ry.trans yY),
      ry.trans yY, kl.trans_lt (ly.trans yY), ly.trans yY, yY, ML _ m,
      (AL _ m).trans_lt (ly.trans yY)])
  have C : PosCopy (x n) d T f := ⟨P.mono, fun _ m z => Z _ m z.le, P.bound, P.keep⟩
  have Fr := MT _ _ P (fun _ z => by simp [T,z])
  have Fk := Guard.raise P.mono rT kT Fr
  have Fd : f d ≤ k := (Z _ dT le_rfl).le.trans (PB.low.le.trans K.le)
  have Fy := P.pin _ si.le yT
  have Fl := (C.mono _ lT _ yT ly).trans_eq Fy
  let g := restoreThrough k f
  have Q : PosCopy (x n) r A g := by
    refine ⟨fun _ z _ w u => restore_order P.mono kT Fk _ (Sub z) _ (Sub w) u,
      fun _ _ z => if_pos (z.le.trans K.le), ?_, ?_⟩
    · intro z m
      rcases le_or_gt z k with L | L
      · exact (show g z = z from if_pos L).trans_lt (L.trans_lt (Fk.trans_lt (C.bound _ kT)))
      exact (show g z = f z from if_neg L.not_ge).trans_lt (C.bound _ (Sub m))
    intro n x y e On
    have Ay := AL _ (On _ le_rfl).2
    have Fyh : f (y n) ≤ h := ((C.mono _ (Sub (On _ le_rfl).2) _ yT (Ay.trans_lt ly)).trans_eq Fy).le.trans
      (xl.trans lh)
    exact Guard.keep hreg U G.bound e (fun _ j => ⟨Sub (On _ j).1,Sub (On _ j).2⟩)
      C (by simp [T]) dT rT kT Fr Fd (Ay.trans lh) Fyh (Ay.trans_lt (lh.trans_lt B.lt)) Below
  have Gl := AT A (Finset.Subset.refl _) _ _ _ Q (fun _ _ z => if_pos (z.trans K.le))
  rcases kl.eq_or_lt with E | E
  · exact xl.not_gt ((E.symm.trans_le Fk).trans_lt (E.symm ▸ Fl))
  exact xl.not_gt (Gl.trans_lt ((show g l = f l from if_neg E.not_ge).trans_lt Fl))

theorem nested_proper_component_extends (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Mr : AnyMotion (o) d r)
    (Q : PocketBelow d s l l δ) (lh : l < h)
    (Lev : PrefixLevel r l) (Outer : PrefixLevel d h) : PocketThrough d r l h δ := by
  have Seed : ∃ p, p ≤ s ∧ AnyMotion (o) d p := ⟨r,P.low.le,Mr⟩
  apply nested_through_of_endpoint hreg U PB G P S PS Seed Q lh Lev
  intro n i x y e V ly Md si X
  by_contra neq
  have Y := X.symm.trans_lt ((e.shape.le _ si.le).lt_of_ne neq)
  have Pos := nested_endpoint_position hreg U PB G P S PS Seed Mr Q lh Outer e V si X Y Md
  have Fix := nested_endpoint_fixes_base hreg U PB G P S PS Seed Mr Q lh e V si X Y Md
  exact no_fixed_base_relative_cap_crossing hreg U PB G Mr (P.low.trans S.longer) lh.le Lev
    e V si ((P.low.trans S.longer).le.trans_eq X.symm) X.le Y Pos.1.le Md Fix

theorem inactive_proper_component_extends (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (N : ¬AnyMotion (o) d s) (lh : l < h) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel r l) (Outer : PrefixLevel d h) : PocketThrough d r l h δ := by
  refine ⟨P.low.trans S.longer, lh, Lev, ?_, ?_, ?_⟩
  · intro u z ru ul R
    rcases lt_or_ge u s with us | su
    · exact (P.closed ru us R).le.trans S.longer.le
    exact S.top.2 (reach_trans ((show Reach s l from S.top.1).lower su ul) R)
  · intro v j k rv vl lj jk
    exact inactive_component_stops hreg U PB P S N (lh.trans_le G.bound) rv vl lj jk
  · intro n i x y e V ly Md si rx xl
    rcases lt_or_ge (x i) s with X | X
    · exact P.fixed e V (S.longer.le.trans ly.le) Md si rx X
    refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    obtain ⟨L, H, F⟩ := inactive_component_marked_crossing hreg U J PB G P S N lh
      Mr Outer e V si X xl ly Md M
    exact no_fixed_base_relative_cap_crossing hreg U PB G Mr (P.low.trans S.longer)
      lh.le Lev e V si rx xl L H.le Md F

#print axioms no_fixed_base_relative_cap_crossing
#print axioms nested_proper_component_extends
#print axioms inactive_proper_component_extends
end LogicUnity.CrossRepo.DotJointPinsAccumulationSafeRootRestore
