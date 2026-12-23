import LogicUnity.CrossRepo.DotJointPinsAccumulationUltimatePin

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSidePins

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlainFrame
open DotJointPinsAccumulationUltimatePin

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r a h w k : Ω}

/-- Room above the short roof reflects the whole pin cofinally below the
limit, but not into its reach ancestry. Each image must lie in a side
component with a strictly lower exact reach horizon. -/
theorem high_plateau_pin_forces_side_pins (U : QuietObstruction q d t δ)
    (dr : d < r) (ra : r < a) (ht : h ≤ t)
    (aw : a < w) (K : w ⋖ k) (kh : k < h) (Pin : DirectPin a w k)
    (T : Reach a h) (M : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (Seg : PlateauSegments d r a h δ) :
    ∀ z < a, ∃ b v u l, z < b ∧ b < v ∧ v < u ∧ u < a ∧
      AnyMotion (o) d b ∧ DirectPin b v u ∧ ¬Reach b a ∧
      l < a ∧ IsGreatest {x | Reach b x} l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro z za
  let m := max z r
  have ma : m < a := max_lt za ra
  obtain ⟨s,S⟩ := exists_covBy_of_noMaxOrder a
  have sw := le_of_not_gt (S.2 aw)
  have D := QuietObstruction.direct hreg U (M.choose_spec.trim S) (sw.trans (K.lt.le.trans (kh.le.trans ht)))
  let F : Finset Ω := {d,m,a,s,w,k}
  have dF : d ∈ F := by simp [F]
  have mF : m ∈ F := by simp [F]
  have aF : a ∈ F := by simp [F]
  have sF : s ∈ F := by simp [F]
  have wF : w ∈ F := by simp [F]
  have kF : k ∈ F := by simp [F]
  obtain ⟨f,Q⟩ := T.respond F (by
    intro v mem
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at mem
    have ah := aw.trans (K.lt.trans kh)
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(dr.trans ra).trans ah,ma.trans ah,ah,sw.trans_lt (K.lt.trans kh),K.lt.trans kh,kh])
  have Pc : PosCopy a a F f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  have Fd := Pc.fix _ dF (dr.trans ra)
  have Fb := (Pc.fix _ mF ma).symm.trans_lt (Pc.mono _ mF _ aF ma)
  have Db := dr.trans (le_max_right _ _ |>.trans_lt Fb)
  have Bv := Pc.mono _ aF _ wF aw
  have Vu := Pc.mono _ wF _ kF K.lt
  have Ua := Pc.bound _ kF
  have BM := D.map Pc dF aF sF
  have Pm := Pin.map Pc aF wF kF
  have BM' : DirectPin d (f a) (f s) := Fd ▸ BM
  have Active : AnyMotion (o) d (f a) := ⟨_,BM'.motion ((botElem_le hreg _).trans_lt U.limit.1) Db⟩
  have Ba := Bv.trans (Vu.trans Ua)
  have Not : ¬Reach (f a) a := by
    intro R
    exact plain_root_has_no_outpin hreg U Db (Pr _ Db Ba R) Bv (Vu.trans Ua)
      ((reach_le T).trans ht) Pm.reach ⟨Db,Bv,_,Pm⟩
  obtain ⟨b,u,bv,vu,ua,P,Top⟩ := Seg (f a) ((le_max_right _ _).trans Fb.le) Ba
  have bv' := bv.lt_of_ne fun Eq =>
    Not (Eq ▸ (show Reach b h from Top.1).lower (bv.trans Ba.le) (reach_le T))
  have Bound (x) (L : Reach (f a) x) := (P.closed bv' vu L).trans_le ua
  obtain ⟨l,L⟩ := bounded_reach_top (fun x H => (Bound x H).le)
  exact ⟨_,_,_,l,(le_max_left _ _).trans_lt Fb,Bv,Vu,Ua,Active,Pm,Not,Bound _ L.1,L⟩

#print axioms high_plateau_pin_forces_side_pins
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSidePins
