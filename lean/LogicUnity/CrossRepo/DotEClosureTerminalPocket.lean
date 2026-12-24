import LogicUnity.CrossRepo.DotEClosureTerminalGuard

namespace LogicUnity.CrossRepo.DotEClosureTerminalGuard
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit (QuietObstruction)
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin
open LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
include hreg B U L T

variable {n i : ℕ} {x y : ℕ→Ω}

/-- In a higher marked row the successor roof of the terminal pin
cannot move from the pivot. The forced descent would make its
image strictly BELOW the pivot, contrary to the actual pin value. -/
theorem no_pivot_to_roof (e : E n x y) (V : y n<δ) (far : lv<y n)
    (s : i<n) (M : Marked (Response n x y E E) (y n) d d)
    (xi : x i=wv) (yi : y i=lv) : False := by
  have vl : Reach v lv := T.greatest.1
  obtain ⟨A,low,H⟩:=terminal_roof_row_descent hreg B U L T e V far s
    (xi.symm ▸ T.lt_w.le) (xi.symm ▸ T.step.le) yi.ge
    (yi.symm ▸ (T.le_l.trans B.top.bound)) (yi.symm ▸ vl) M
    (by rw [xi,yi];exact T.step.lt)
  let G := insert lv A
  obtain ⟨f,R⟩:=e.respond G (by
    intro a j
    exact (Finset.mem_insert.mp j).elim (fun z=>z.trans_lt far) (low _))
  have h := H G f R (Finset.subset_insert _ _)
  have pin := R.pin i s.le (show y i∈G by rw [yi];simp [G])
  rw [yi,xi] at pin
  exact (lt_irrefl wv) (pin.symm.trans_lt h.2.2.2.1)

/-- The entire terminal boundary is fixed by every higher marked
row, even when the corresponding lower index is not explicitly
declared to be v or w. -/
theorem terminal_boundary_fixed (e : E n x y) (V : y n<δ) (far : lv<y n)
    (s : i<n) (M : Marked (Response n x y E E) (y n) d d)
    (dx : d≤x i) (out : y i=wv ∨ y i=lv) (reach : Reach (x i) (y i)) : x i=y i := by
  by_contra n
  have move := (e.shape.le i s.le).lt_of_ne n
  rcases lt_trichotomy (x i) v with xv|xv|vx
  · exact n ((T.fixed_below v T.above_j.le le_rfl) e V
      ((T.lt_w.trans T.step.lt).trans far).le M s dx xv)
  · have yb : y i≤lv := out.elim (fun h=>h.trans_le T.step.le) Eq.le
    have vy : v≤y i := xv.symm.le.trans move.le
    have rz : Reach v (y i) := xv ▸ reach
    exact n ((T.row_ne e V far.ne' s vy (yb.trans (T.le_l.trans B.top.bound)) rz M).2 i s.le xv.le)
  rcases out with yw|yl
  · have xw : x i<wv := move.trans_eq yw
    exact (lt_irrefl wv) (yw ▸ T.closed_mid vx xw reach)
  have xl : x i<lv := move.trans_eq yl
  have xw := T.step.le_of_lt xl
  rcases xw.lt_or_eq with lt|eq
  · exact (T.step.lt.not_gt (yl ▸ (T.closed_mid vx lt reach)))
  exact no_pivot_to_roof hreg B U L T e V far s M eq yl

/-- Every remaining higher marked movement beginning inside the
terminal horizon is wholly inside its closed middle pocket. Its
source's greatest reach is strictly smaller than the terminal roof.
This excludes all crossings of the two exceptional boundary labels. -/
theorem terminal_pocket (e : E n x y) (V : y n<δ) (far : lv<y n)
    (s : i<n) (M : Marked (Response n x y E E) (y n) d d)
    (dx : d≤x i) (xl : x i≤lv) (move : x i<y i) (rx : Reach (x i) (y i)) :
    v<x i ∧ y i<wv ∧ ∃ m<wv,IsGreatest {z | Reach (x i) z} m := by
  have vl : Reach v lv := T.greatest.1
  have vx : v≤x i := le_of_not_gt fun xv=>move.ne
    ((T.fixed_below v T.above_j.le le_rfl) e V
      ((T.lt_w.trans T.step.lt).trans far).le M s dx xv)
  have vy : Reach v (y i) := reach_trans (vl.lower vx xl) rx
  have yl := T.greatest.2 vy
  have strict : v<x i := vx.lt_of_ne fun eq=>move.ne
    ((T.row_ne e V far.ne' s (reach_le vy) (yl.trans (T.le_l.trans B.top.bound)) vy M).2 i s.le eq.symm.le)
  have yw : y i<wv := by
    by_contra! wy
    rcases wy.eq_or_lt with h|h
    · exact move.ne (terminal_boundary_fixed hreg B U L T e V far s M dx (.inl h.symm) rx)
    have yy : y i=lv := yl.eq_of_not_lt fun k=>T.step.2 h k
    exact move.ne (terminal_boundary_fixed hreg B U L T e V far s M dx (.inr yy) rx)
  have xw := move.trans yw
  obtain ⟨m,H⟩:=bounded_reach_top (j:=x i) (l:=wv)
    (fun _ R=>(T.closed_mid strict xw R).le)
  exact ⟨strict,yw,m,T.closed_mid strict xw H.1,H⟩

/-- Unconditional alternative for an actual marked higher row that
moves one of the two terminal boundary labels. Its lower pin is
strictly inside the pocket. Every loaded response makes a smaller
genuine native pin whose pivot or roof is EXACTLY that lower label.
There is no assumption that each proper index of a row gives Reach. -/
theorem terminal_boundary_image (e : E n x y) (V : y n<δ) (far : lv<y n)
    (s : i<n) (M : Marked (Response n x y E E) (y n) d d)
    (dx : d≤x i) (out : y i=wv ∨ y i=lv) (move : x i<y i) :
    v<x i ∧ x i<wv ∧
      ∃ A : Finset Ω,(∀ a∈A,a<y n) ∧
        ∀ G f,Response n x y E E G f→A⊆G→
          v<f v ∧ f v<f wv ∧ f wv<f lv ∧ f lv<wv ∧
          DirectPin (f v) (f wv) (f lv) ∧
          ((y i=wv→f wv=x i) ∧ (y i=lv→f lv=x i)) := by
  classical
  have vl : Reach v lv := T.greatest.1
  have yb : y i≤lv := out.elim (fun e=>e.trans_le T.step.le) Eq.le
  have vy : v≤y i := (T.lt_w.le).trans (out.elim Eq.ge (fun e=>T.step.le.trans_eq e.symm))
  have ry := vl.lower vy yb
  have yt := yb.trans (T.le_l.trans B.top.bound)
  have vx : v≤x i := le_of_not_gt fun h=>move.ne
    ((T.fixed_below v T.above_j.le le_rfl) e V
      ((T.lt_w.trans T.step.lt).trans far).le M s dx h)
  have strict : v<x i := vx.lt_of_ne fun h=>move.ne
    ((T.row_ne e V far.ne' s vy yt ry M).2 i s.le h.symm.le)
  have xw : x i<wv := by
    rcases out with ew|el
    · exact move.trans_eq ew
    rcases (T.step.le_of_lt (move.trans_eq el)).lt_or_eq with h|h
    · exact h
    exact (no_pivot_to_roof hreg B U L T e V far s M h el).elim
  refine ⟨strict,xw,?_⟩
  obtain ⟨F,lo,desc⟩ : ∃ A : Finset Ω,(∀ a∈A,a<y n) ∧
      ∀ G f,Response n x y E E G f→A⊆G→
        v<f v ∧ f v<f wv ∧ f wv<f lv ∧ f lv<wv ∧ DirectPin (f v) (f wv) (f lv) := by
    rcases out with ew|el
    · exact terminal_row_descent hreg B U L T e V far s vx xw.le ew.ge yt ry M move
    exact terminal_roof_row_descent hreg B U L T e V far s vx (xw.le.trans T.step.le) el.ge yt ry M move
  let A:=insert (y i) F
  refine ⟨A,fun a j=>(Finset.mem_insert.mp j).elim
    (fun h=>h.trans_lt (e.shape.right _ _ s le_rfl)) (lo _),?_⟩
  intro G f R I
  obtain ⟨a,b,c,d,p⟩:=desc G f R (Finset.subset_insert _ _ |>.trans I)
  have pin := R.pin _ s.le (I (by simp [A]))
  exact ⟨a,b,c,d,p,fun h=>h.symm ▸ pin,fun h=>h.symm ▸ pin⟩

#print axioms terminal_boundary_image
#print axioms no_pivot_to_roof
#print axioms terminal_boundary_fixed
#print axioms terminal_pocket
end LogicUnity.CrossRepo.DotEClosureTerminalGuard
