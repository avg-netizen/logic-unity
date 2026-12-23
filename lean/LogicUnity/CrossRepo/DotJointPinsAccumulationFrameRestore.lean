import LogicUnity.CrossRepo.DotJointPinsAccumulationPlainFrameGeometry
import LogicUnity.CrossRepo.DotJointPinsAccumulationSafeRootRestore

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationFrameRestore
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

open DotJointPinsAccumulationPlainFrame
/-- Restore through the safe successor of the enclosing root, not just
through the moving root. This handles the short pin at the root while
preserving every tested positive row. -/
theorem frame_cap_crossing_impossible (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ)
    {p : Ω} (G : SourceGeometry (o) d p r t δ h)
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
  have Guard := Anchor.row.restrict dr.le G.top.1
    (G.bound.trans_lt U.base.bound) G.bound (.inr K) Safe
  have Below := Guard.fix_below hreg U G.bound b (fun _ z => B.le_of_lt z)
  obtain ⟨A, AL, AT⟩ := Lev
  have ry := rl.trans ly
  have yY := e.shape.right _ _ si le_rfl
  have RY := (show Reach r h from G.top.1).lower ry.le yh
  obtain ⟨M, ML, MT⟩ := (Anchor.row e V si ry.le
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
    exacts [(botElem_le hreg _).trans_lt (ry.trans yY), dr.trans (ry.trans yY),
      ry.trans yY, kl.trans_lt (ly.trans yY), ly.trans yY, yY, ML _ m,
      (AL _ m).trans_lt (ly.trans yY)])
  have C : PosCopy (x n) d T f := ⟨P.mono, fun _ m z => Z _ m z.le, P.bound, P.keep⟩
  have Fr := MT _ _ P (fun _ z => by simp [T,z])
  have Fk := Guard.raise P.mono rT kT Fr
  have Fd : f d ≤ k := (Z _ dT le_rfl).le.trans (dr.le.trans K.le)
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


/-- Scope contract for a frame. Children can inherit the outside
guard without requiring an absolute level at their own horizon. -/
def OutsideGuard (d r h δ : Ω) : Prop :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → i < n →
    r ≤ x i → x i ≤ h → h < y i →
    Marked (Response n x y E E) (y n) d d → FixThrough d n x y → False

theorem absolute_outside_guard (L : PrefixLevel d h) : OutsideGuard d r h δ := by
  classical
  intro n i x y e V si rx xh hy Md Fix
  obtain ⟨A, AL, AT⟩ := L
  let F := {h,y i} ∪ A
  have yY := e.shape.right _ _ si le_rfl
  obtain ⟨f,Q,Z⟩ := Fix F (by
    intro z b
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at b
    rcases b with (rfl | rfl) | b
    exacts [hy.trans yY,yY,(AL _ b).trans_lt (hy.trans yY)])
  have C : PosCopy (x n) d F f := ⟨Q.mono,fun _ m z => Z _ m z.le,Q.bound,Q.keep⟩
  have H := AT F Finset.subset_union_right _ _ _ C Z
  exact xh.not_gt (H.trans_lt ((C.mono _ (by simp [F]) _ (by simp [F]) hy).trans_eq
    (Q.pin _ si.le (by simp [F]))))

theorem child_outside_guard (U : QuietObstruction q d t δ)
    (dr : d < r) (A : PlainAnchor d r t δ) {p : Ω}
    (G : SourceGeometry (o) d p r t δ h) (Mr : AnyMotion (o) d r)
    (rs : r < s) (sl : s ≤ l) (lh : l ≤ h) (L : PrefixLevel r l)
    (Outer : OutsideGuard d r h δ) : OutsideGuard d s l δ := by
  intro n i x y e V si sx xl ly Md Fix
  rcases le_or_gt (y i) h with yh | hy
  · exact frame_cap_crossing_impossible hreg U dr A G Mr (rs.trans_le sl) lh L
      e V si (rs.le.trans sx) xl ly yh Md Fix
  exact Outer e V si (rs.le.trans sx) (xl.trans lh) hy Md Fix

#print axioms frame_cap_crossing_impossible
#print axioms absolute_outside_guard
#print axioms child_outside_guard
end LogicUnity.CrossRepo.DotJointPinsAccumulationFrameRestore
