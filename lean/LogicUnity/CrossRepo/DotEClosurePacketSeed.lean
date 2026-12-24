import LogicUnity.CrossRepo.DotEClosurePacketTerminal
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin (TerminalCofinalPin)



namespace LogicUnity.CrossRepo.DotEClosurePacketSeedGuard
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
open LogicUnity.CrossRepo.DotEClosurePacketTerminal
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin (TerminalCofinalPin)
open LogicUnity.CrossRepo.DotEClosurePacketNoJump
open LogicUnity.CrossRepo.DotEClosureSubcapCover
open LogicUnity.CrossRepo.DotEClosurePacketGeometry
open LogicUnity.CrossRepo.DotEClosurePacketLayer

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv s z : Ω}
variable {F : Finset Ω} {f : Ω→Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
include hreg B U L T

/-- A terminal pin is an EXACT pair of stamps under any positive
copy on a larger test whose root is fixed. No reliance on a
fictitious subhorizon pin. -/
theorem terminal_stamps (P : PosCopy s z F f)
    (V : v∈F) (W : wv∈F) (H : lv∈F) (fv : f v=v) :
    f wv=wv ∧ f lv=lv := by
  have vl : v≤l := (T.lt_w.trans T.step.lt).le.trans T.le_l
  have Rvl : Reach v lv := T.greatest.1
  have R : Reach (f v) (f lv) := P.keep 0 _ _ Rvl (fun _ _=>⟨V,H⟩)
  rw [fv] at R
  have cap : f lv≤lv := T.greatest.2 R
  have pp := T.pin.map P V W H
  rw [fv] at pp
  have vw : v<f wv := by
    have h := P.mono _ V _ W T.lt_w
    rwa [fv] at h
  have wk : f wv<f lv := P.mono _ W _ H T.step.lt
  have fl : f lv=lv := cap.eq_of_not_lt fun e =>
    no_subhorizon_pin_of_fixedBelow hreg B U L T.above_j vl T.fixed_below vw e Rvl pp
  have fw : f wv≤wv := T.step.le_of_lt (wk.trans_eq fl)
  have fwe : f wv=wv := fw.eq_of_not_lt fun e=>by
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨u,Hu⟩:=LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge.exists_covBy_of_noMaxOrder (f wv)
    have uw : u≤wv := le_of_not_gt fun gg=>Hu.2 e gg
    exact no_subhorizon_pin_of_fixedBelow hreg B U L T.above_j vl T.fixed_below
      vw (uw.trans_lt T.step.lt) Rvl (pp.pull (reach_refl _) vw Hu)
  exact ⟨fwe,fl⟩

/-- If a copy of all three terminal labels lowers the root into the
guarded interval and its pivot stays within the horizon, it is impossible:
either the new pin lands strictly below v or crosses v. -/
theorem terminal_no_lower (P : PosCopy s z F f)
    (V : v∈F) (W : wv∈F) (H : lv∈F) (jf : j≤f v) (fw : f wv≤lv) :
    v≤f v := by
  have dj := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans L.lt))
  by_contra! fv
  have p := T.pin.map P V W H
  have g := P.mono _ V _ W T.lt_w
  have df := dj.trans_le jf
  rcases lt_or_ge (f wv) v with lt|ge
  · have inc : IncomingPin d (f wv) := ⟨f v,df,g,_,p⟩
    exact no_incomingPin_of_fixedBelow_at hreg B U L (jf.trans g.le) (lt.le.trans ((T.lt_w.trans T.step.lt).le.trans T.le_l))
      (T.fixed_below _ (jf.trans g.le) lt.le) inc
  exact T.guard_tail.no_cross hreg U p df fv ((show Reach v lv from T.greatest.1).lower ge fw)

/-- A copy that is lower at or before the terminal pivot cannot
escape silently. Either all three terminal labels stay EXACT, or
a real positive pin with strictly smaller roof is produced inside
the closed middle interval. This is a well-founded horizon descent,
not merely a test for a particular finite size. -/
theorem terminal_descend (P : PosCopy s z F f)
    (V : v∈F) (W : wv∈F) (H : lv∈F) (jf : j≤f v) (fw : f wv≤wv) :
    (f v=v ∧ f wv=wv ∧ f lv=lv) ∨
      (v<f v ∧ f v<f wv ∧ f wv<f lv ∧ f lv<wv ∧ DirectPin (f v) (f wv) (f lv)) := by
  have lower := terminal_no_lower hreg B U L T P V W H jf (fw.trans T.step.le)
  rcases lower.eq_or_lt with e|e
  · exact Or.inl ⟨e.symm,terminal_stamps hreg B U L T P V W H e.symm⟩
  have vw := P.mono _ V _ W T.lt_w
  have wl := P.mono _ W _ H T.step.lt
  have Rvl : Reach v lv := T.greatest.1
  have R : Reach (f v) (f lv) := P.keep 0 _ _ Rvl (fun _ _=>⟨V,H⟩)
  exact Or.inr ⟨e,vw,wl,T.closed_mid e (vw.trans_le fw) R,T.pin.map P V W H⟩

/-- For a marked row at a roof beyond the terminal component,
whose proper input and output straddle the pivot, every sufficiently
loaded response creates the smaller pin unless both labels are the
pivot itself. The root and the loaded pin cannot disappear. -/
theorem terminal_row_descent {n i : ℕ} {x y : ℕ→Ω}
    (e : E n x y) (Vδ : y n<δ) (far : lv<y n) (iN : i<n)
    (xin : v≤x i) (xout : x i≤wv) (yin : wv≤y i) (yt : y i≤t) (ry : Reach v (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (move : x i<y i) :
    ∃ A : Finset Ω,(∀ a∈A,a<y n) ∧
      ∀ G f,Response n x y E E G f→A⊆G→
        v<f v ∧ f v<f wv ∧ f wv<f lv ∧ f lv<wv ∧ DirectPin (f v) (f wv) (f lv) := by
  classical
  have ⟨M',_⟩ := T.row_ne e Vδ far.ne' iN (T.lt_w.le.trans yin) yt ry M
  obtain ⟨A,low,mark⟩ := M'
  let K := A∪{v,wv,lv,y i}
  have sub : A⊆K := Finset.subset_union_left
  refine ⟨K,?_,?_⟩
  · intro a m
    rcases Finset.mem_union.mp m with a|a
    · exact low _ a
    simp only [Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with rfl|rfl|rfl|rfl
    exacts [(T.lt_w.trans T.step.lt).trans far,T.step.lt.trans far,far,e.shape.right _ _ iN le_rfl]
  intro G f R I
  let P : PosCopy (x n) (x 0) G f := ⟨R.mono,R.fix,R.bound,R.keep⟩
  have vg : v∈G := I (by simp [K])
  have wg : wv∈G := I (by simp [K])
  have lg : lv∈G := I (by simp [K])
  have yg : y i∈G := I (by simp [K])
  have fv : v≤f v := mark _ _ R (sub.trans I)
  have fw : f wv≤wv := by
    have lb : f wv≤f (y i) := yin.eq_or_lt.elim (fun h=>(congrArg f h).le)
      (fun h=>(R.mono _ wg _ yg h).le)
    exact lb.trans ((R.pin _ iN.le yg).le.trans xout)
  rcases terminal_descend hreg B U L T P vg wg lg (T.above_j.le.trans fv) fw with exacts|small
  · have eq := exacts.2.1
    by_cases yy : wv=y i
    · have F := (R.pin _ iN.le yg)
      rw [←yy,eq] at F
      exact (move.ne (F.symm.trans yy)).elim
    have lb := R.mono _ wg _ yg (yin.lt_of_ne yy)
    rw [eq,R.pin _ iN.le yg] at lb
    exact (lb.not_ge xout).elim
  exact small

/-- The same horizon descent works at the actual component roof,
not only for rows whose proper input crosses the pivot. -/
theorem terminal_descend_roof (P : PosCopy s z F f)
    (V : v∈F) (W : wv∈F) (H : lv∈F) (jf : j≤f v) (fl : f lv≤lv) :
    (f v=v ∧ f wv=wv ∧ f lv=lv) ∨
      (v<f v ∧ f v<f wv ∧ f wv<f lv ∧ f lv<wv ∧ DirectPin (f v) (f wv) (f lv)) := by
  have fw := T.step.le_of_lt ((P.mono _ W _ H T.step.lt).trans_le fl)
  exact terminal_descend hreg B U L T P V W H jf fw

theorem terminal_roof_row_descent {n i : ℕ} {x y : ℕ→Ω}
    (e : E n x y) (Vδ : y n<δ) (far : lv<y n) (iN : i<n)
    (xin : v≤x i) (xout : x i≤lv) (yin : lv≤y i) (yt : y i≤t) (ry : Reach v (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (move : x i<y i) :
    ∃ A : Finset Ω,(∀ a∈A,a<y n) ∧
      ∀ G f,Response n x y E E G f→A⊆G→
        v<f v ∧ f v<f wv ∧ f wv<f lv ∧ f lv<wv ∧ DirectPin (f v) (f wv) (f lv) := by
  have ey : y i=lv := (T.greatest.2 ry).antisymm yin
  classical
  have ⟨M',_⟩ := T.row_ne e Vδ far.ne' iN ((T.lt_w.trans T.step.lt).le.trans yin) yt ry M
  obtain ⟨A,low,mark⟩ := M'
  let K := A∪{v,wv,lv,y i}
  have sub : A⊆K := Finset.subset_union_left
  refine ⟨K,?_,?_⟩
  · intro a m
    rcases Finset.mem_union.mp m with a|a
    · exact low _ a
    simp only [Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with rfl|rfl|rfl|rfl
    exacts [(T.lt_w.trans T.step.lt).trans far,T.step.lt.trans far,far,e.shape.right _ _ iN le_rfl]
  intro G f R I
  let P : PosCopy (x n) (x 0) G f := ⟨R.mono,R.fix,R.bound,R.keep⟩
  have vg : v∈G := I (by simp [K])
  have wg : wv∈G := I (by simp [K])
  have lg : lv∈G := I (by simp [K])
  have yg : y i∈G := I (by simp [K])
  have fv : v≤f v := mark _ _ R (sub.trans I)
  have fl : f lv≤lv := by
    have lb : f lv≤f (y i) := yin.eq_or_lt.elim (fun h=>(congrArg f h).le)
      (fun h=>(R.mono _ lg _ yg h).le)
    exact lb.trans ((R.pin _ iN.le yg).le.trans xout)
  rcases terminal_descend_roof hreg B U L T P vg wg lg (T.above_j.le.trans fv) fl with exacts|small
  · have eq := exacts.2.2
    by_cases yy : lv=y i
    · have F := (R.pin _ iN.le yg)
      rw [←yy,eq] at F
      exact (move.ne (F.symm.trans yy)).elim
    have lb := R.mono _ lg _ yg (yin.lt_of_ne yy)
    rw [eq,R.pin _ iN.le yg] at lb
    exact (lb.not_ge xout).elim
  exact small

/-- The exceptional root has just ONE strict direct-pin target
in the entire well-order. In particular an infinite sibling
archive at v is not the remaining obstruction. -/
theorem terminal_unique_target {u k' : Ω} (vu : v<u) (P : DirectPin v u k') :
    u=wv := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have cap : u≤lv := T.greatest.2 P.reach
  obtain ⟨z,K⟩:=LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge.exists_covBy_of_noMaxOrder u
  let P' := P.pull (reach_refl _) vu K
  have vl : v≤l := (T.lt_w.trans T.step.lt).le.trans T.le_l
  rcases lt_trichotomy u wv with lt|e|gt
  · have zw : z≤wv := le_of_not_gt (fun h=>K.2 lt h)
    exact (no_subhorizon_pin_of_fixedBelow hreg B U L T.above_j vl T.fixed_below
      vu (zw.trans_lt T.step.lt) (show Reach v lv from T.greatest.1) P').elim
  · exact e
  have eq : u=lv := cap.eq_of_not_lt (fun h=>T.step.2 gt h)
  have zne : z≠lv := (eq ▸ K.lt).ne'
  have ut : u≤t := cap.trans (T.le_l.trans B.top.bound)
  have M := P'.motion T.guard_tail.low vu
  have zδ := U.room ut K
  have Md := QuietObstruction.anchored hreg U le_rfl M zδ ut
  have ⟨_,fix⟩ := T.row_ne M.2 zδ zne (i:=1) (by decide) vu.le ut P.reach Md
  exact (vu.ne (fix 1 (by decide) le_rfl)).elim

theorem terminal_singlePin : SinglePin v := by
  intro w k z l H hw J hz
  exact (terminal_unique_target hreg B U L T hw H).trans
    (terminal_unique_target hreg B U L T hz J).symm

#print axioms terminal_unique_target
#print axioms terminal_singlePin
#print axioms terminal_roof_row_descent
#print axioms terminal_descend
#print axioms terminal_row_descent
#print axioms terminal_stamps
#print axioms terminal_no_lower
end LogicUnity.CrossRepo.DotEClosurePacketSeedGuard


namespace LogicUnity.CrossRepo.DotEClosurePacketSeedGuard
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
open LogicUnity.CrossRepo.DotEClosurePacketTerminal
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin (TerminalCofinalPin)
open LogicUnity.CrossRepo.DotEClosurePacketNoJump
open LogicUnity.CrossRepo.DotEClosureSubcapCover
open LogicUnity.CrossRepo.DotEClosurePacketGeometry
open LogicUnity.CrossRepo.DotEClosurePacketLayer

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : PacketFarRoof hreg d r a w k c l t δ)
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
end LogicUnity.CrossRepo.DotEClosurePacketSeedGuard


namespace LogicUnity.CrossRepo.DotEClosurePacketSeedGuard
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
open LogicUnity.CrossRepo.DotEClosurePacketTerminal
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin (TerminalCofinalPin)
open LogicUnity.CrossRepo.DotEClosurePacketNoJump
open LogicUnity.CrossRepo.DotEClosureSubcapCover
open LogicUnity.CrossRepo.DotEClosurePacketGeometry
open LogicUnity.CrossRepo.DotEClosurePacketLayer
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
include hreg B U L T

/-- No strict direct pin is based anywhere in the WHOLE earlier
band [j,v). This excludes even a pin whose target is far above v. -/
theorem before_terminal_no_pin {s u k' : Ω} (js : j≤s) (sv : s<v) (su : s<u)
    (P : DirectPin s u k') : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rs : r<s := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le js))
  have ds := B.below.low.trans rs
  have sl : s≤l := sv.le.trans ((T.lt_w.trans T.step.lt).le.trans T.le_l)
  have Rr : Reach r s := (show Reach r l from B.top.top.1).lower rs.le sl
  have ul : u≤l := B.top.top.2 (reach_trans Rr P.reach)
  have ju : j≤u := js.trans su.le
  by_cases uv : u<v
  · exact no_incomingPin_of_fixedBelow_at hreg B U L ju ul
      (T.fixed_below _ ju uv.le) ⟨s,ds,su,_,P⟩
  obtain ⟨z,K⟩:=exists_covBy_of_noMaxOrder u
  have M := (P.pull (reach_refl _) su K).motion ds su
  have ut := ul.trans B.top.bound
  have V := U.room ut K
  have Md := QuietObstruction.anchored hreg U le_rfl M V ut
  exact su.ne ((T.fixed_below v T.above_j.le le_rfl) M.2 V
    ((le_of_not_gt uv).trans K.le) Md (i:=1) (by decide) ds.le sv)

theorem terminal_band_single {s : Ω} (js : j≤s) (sv : s≤v) : SinglePin s := by
  rcases sv.lt_or_eq with h|rfl
  · intro u k' u' k'' P su _ _
    exact (before_terminal_no_pin hreg B U L T js h su P).elim
  exact terminal_singlePin hreg B U L T

theorem terminal_band_last {s : Ω} (js : j≤s) (sv : s≤v) : LastInput s :=
  (terminal_band_single hreg B U L T js sv).siblings hreg |>.last

#print axioms before_terminal_no_pin
#print axioms terminal_band_single
#print axioms terminal_band_last
end LogicUnity.CrossRepo.DotEClosurePacketSeedGuard


namespace LogicUnity.CrossRepo.DotEClosurePacketSeedGuard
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
open LogicUnity.CrossRepo.DotEClosurePacketTerminal
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin (TerminalCofinalPin)
open LogicUnity.CrossRepo.DotEClosurePacketNoJump
open LogicUnity.CrossRepo.DotEClosureSubcapCover
open LogicUnity.CrossRepo.DotEClosurePacketGeometry
open LogicUnity.CrossRepo.DotEClosurePacketLayer

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
include hreg B U L T

/-- Reflect any subterminal pin through a cofinal reach predecessor of v.
The pin-free band below v rules out its existence. This uses actual Reach 
and a positive copy, not a proper E coordinate assumed to be Reach. -/
theorem terminal_no_subterminal_pin {u z h : Ω} (ju : j<u) (uz : u<z)
    (hlv : h<lv) (Q : DirectPin u z h) : False := by
  classical
  obtain ⟨b,jb,bv,R,_⟩ := T.guard_tail.tail _ T.above_j
  have H : Reach b lv := reach_trans R T.greatest.1
  have zh := Q.shape.right 0 1 (by decide) le_rfl
  let F : Finset Ω := {j,u,z,h}
  obtain ⟨f,P⟩ := H.respond F (by
    intro x hx
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    exacts [ju.trans (uz.trans (zh.trans hlv)),uz.trans (zh.trans hlv),zh.trans hlv,hlv])
  let C : PosCopy b b F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have fj : f j=j := P.fix _ (by simp [F]) jb
  have a : j<f u := fj.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) ju)
  have b' : f u<v := (P.bound _ (by simp [F])).trans bv
  have c : f u<f z := P.mono _ (by simp [F]) _ (by simp [F]) uz
  exact before_terminal_no_pin hreg B U L T a.le b' c
    (Q.map C (by simp [F]) (by simp [F]) (by simp [F]))

variable {n i : ℕ} {x y : ℕ→Ω}

/-- Both terminal boundary labels are fixed in every high marked row,
without an extra Reach assumption. -/
theorem terminal_boundary_fixed_unconditional (e : E n x y) (V : y n<δ) (far : lv<y n)
    (s : i<n) (M : Marked (Response n x y E E) (y n) d d)
    (dx : d≤x i) (out : y i=wv ∨ y i=lv) :
    x i=y i := by
  by_contra ne
  have move := (e.shape.le i s.le).lt_of_ne ne
  obtain ⟨vx,xw,A,low,H⟩:=terminal_boundary_image hreg B U L T e V far s M dx out move
  obtain ⟨f,R⟩:=e.respond A low
  have ⟨fv,fw,fl,fh,pin,eqs⟩:=H A f R (by rfl)
  exact terminal_no_subterminal_pin hreg B U L T (T.above_j.trans fv) fw
    (fh.trans T.step.lt) pin

#print axioms terminal_no_subterminal_pin
#print axioms terminal_boundary_fixed_unconditional
end LogicUnity.CrossRepo.DotEClosurePacketSeedGuard


namespace LogicUnity.CrossRepo.DotEClosurePacketSeedGuard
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
open LogicUnity.CrossRepo.DotEClosurePacketTerminal
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin (TerminalCofinalPin)
open LogicUnity.CrossRepo.DotEClosurePacketNoJump
open LogicUnity.CrossRepo.DotEClosureSubcapCover
open LogicUnity.CrossRepo.DotEClosurePacketGeometry
open LogicUnity.CrossRepo.DotEClosurePacketLayer
open LogicUnity.CrossRepo.DotEClosurePacketHorizon
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
include hreg B U L T

/-- Any translated strict pin whose root lies strictly within the
terminal pocket is impossible, regardless of its original roof. -/
theorem terminal_no_interior_pin {s z h : Ω} (vs : v<s) (sw : s<wv)
    (sz : s<z) (Q : DirectPin s z h) : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have zw : z<wv := T.closed_mid vs sw Q.reach
  obtain ⟨k,K⟩:=exists_covBy_of_noMaxOrder z
  exact terminal_no_subterminal_pin hreg B U L T (T.above_j.trans vs) sz
    ((le_of_not_gt (K.2 zw)).trans_lt T.step.lt) (Q.pull (reach_refl _) sz K)

/-- The old two pins together forbid a rising base anywhere in the
terminal component, even if the new roof itself is sent upward.
Only the local finite support is needed. -/
theorem terminal_base_excluded :
    ∃ A : Finset Ω,(∀ z∈A,z<v) ∧ ∀ ⦃F s b f⦄, A⊆F→PosCopy s b F f→
      j≤f d→f d≤lv→False := by
  classical
  obtain ⟨p_base,pc,Q_base⟩:=B.roof.base_pin hreg U
  obtain ⟨b_pin,br,a₁,p₁,w₁,k₁,da₁,_,_,a₁w₁,w₁k₁,k₁b,H_pin,_⟩:=B.pin
  have da : d<a := B.below.low.trans B.roof.above
  have rv : r<v := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans T.above_j))
  have cv : c<v := L.lt.trans T.above_j
  have w₁b : w₁<b_pin := w₁k₁.trans k₁b
  have a₁b : a₁<b_pin := a₁w₁.trans w₁b
  have a₁a : a₁<a := a₁b.trans (br.trans B.roof.above)
  let A : Finset Ω := {d,a,p_base,a₁,w₁,b_pin}
  refine ⟨A,?_,?_⟩
  · intro z hz
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [B.below.low.trans rv,B.roof.roof_lt.trans cv,pc.trans_lt cv,
      a₁b.trans (br.trans rv),w₁b.trans (br.trans rv),br.trans rv]
  intro F s b f I P jf fl
  have dF : d∈F := I (by simp [A])
  have aF : a∈F := I (by simp [A])
  have pF : p_base∈F := I (by simp [A])
  have a₁F : a₁∈F := I (by simp [A])
  have w₁F : w₁∈F := I (by simp [A])
  have bF : b_pin∈F := I (by simp [A])
  have Q := Q_base.map P dF aF pF
  have strict := P.mono _ dF _ aF da
  have Cof := Q.cofinal strict
  rcases lt_trichotomy (f d) v with fv|fv|vf
  · exact before_terminal_no_pin hreg B U L T jf fv strict Q
  · have Wa : f a=wv := terminal_unique_target hreg B U L T (fv ▸ strict) (fv ▸ Q)
    have va₁ : v<f a₁ := fv ▸ (P.mono _ dF _ a₁F da₁)
    have a₁w : f a₁<wv := (P.mono _ a₁F _ aF a₁a).trans_eq Wa
    exact terminal_no_interior_pin hreg B U L T va₁ a₁w
      (P.mono _ a₁F _ w₁F a₁w₁) (H_pin.map P a₁F w₁F bF)
  rcases lt_trichotomy (f d) wv with fw|fw|wf
  · exact terminal_no_interior_pin hreg B U L T vf fw strict Q
  · exact T.parent.no_cofinal (fw ▸ Cof)
  have eql : f d=lv := fl.antisymm (le_of_not_gt (T.step.2 wf))
  exact not_step_of_reachCofinal (eql ▸ Cof) ⟨wv,T.step⟩

/-- For an actual active image of d, earlier cofinal cover plus the
two-pin exclusion forces it strictly above the whole horizon.
This does not assert the fixed-d half of ActiveLevel. -/
theorem terminal_active_base_above :
    ∃ A : Finset Ω,(∀ z∈A,z≤lv) ∧ ∀ ⦃F s f⦄, A⊆F→PosCopy s d F f→
      AnyMotion (botElem hreg) d (f d)→lv<f d := by
  classical
  have C : PacketCover hreg d j :=
    cofinalCover_of_noCofinal_below hreg B U L (fun _ jz zj => (jz.not_gt zj).elim)
  obtain ⟨b_pin,br,Pin⟩:=B.pin
  have dlv : d<lv := T.guard_tail.low.trans (T.lt_w.trans T.step.lt)
  have blv : b_pin<lv := br.trans (B.roof.above.trans
    (B.roof.roof_lt.trans (L.lt.trans (T.above_j.trans (T.lt_w.trans T.step.lt)))))
  have R : Reach d lv := (U.limit.reach hreg U.lt.le).2.lower dlv.le (T.le_l.trans B.top.bound)
  obtain ⟨A,Al,HA⟩:=PacketCover.exclude hreg C Pin blv R
  obtain ⟨G,Gv,HG⟩:=terminal_base_excluded hreg B U L T
  refine ⟨A∪G,?_,?_⟩
  · intro z hz
    exact (Finset.mem_union.mp hz).elim (Al _) (fun hz=>(Gv _ hz).le.trans
      (T.lt_w.trans T.step.lt).le)
  intro F s f I P M
  have jf := HA (Finset.subset_union_left.trans I) P M
  exact lt_of_not_ge (fun fl=>HG (Finset.subset_union_right.trans I) P jf fl)

#print axioms terminal_active_base_above
#print axioms terminal_no_interior_pin
#print axioms terminal_base_excluded
end LogicUnity.CrossRepo.DotEClosurePacketSeedGuard

namespace LogicUnity.CrossRepo.DotEClosurePacketSeedGuard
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
open LogicUnity.CrossRepo.DotEClosurePacketTerminal
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin (TerminalCofinalPin)
open LogicUnity.CrossRepo.DotEClosurePacketNoJump
open LogicUnity.CrossRepo.DotEClosureSubcapCover
open LogicUnity.CrossRepo.DotEClosurePacketGeometry
open LogicUnity.CrossRepo.DotEClosurePacketLayer
open LogicUnity.CrossRepo.DotEClosurePacketHorizon
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
include hreg B U L T

/-- Subterminal motions with a genuine d parameter, not merely
DirectPins, are also forbidden by reflection into the fixed band. -/
theorem terminal_no_low_motion {u z h : Ω} (ju : j<u)
    (hlv : h<lv) (M : Motion d h u z) : False := by
  classical
  obtain ⟨b,jb,bv,R,_⟩:=T.guard_tail.tail _ T.above_j
  have H : Reach b lv := reach_trans R T.greatest.1
  have dj : d<j := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans L.lt))
  let F : Finset Ω := {d,j,u,z,h}
  obtain ⟨f,P⟩:=H.respond F (by
    intro x hx
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    exacts [dj.trans (ju.trans (M.1.trans (M.hi.trans hlv))),
      ju.trans (M.1.trans (M.hi.trans hlv)),M.1.trans (M.hi.trans hlv),M.hi.trans hlv,hlv])
  let C : PosCopy b b F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have fd : f d=d := P.fix _ (by simp [F]) (dj.trans jb)
  have fj : f j=j := P.fix _ (by simp [F]) jb
  have jfu : j<f u := fj.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) ju)
  have fhv : f h<v := (P.bound _ (by simp [F])).trans bv
  have N : Motion d (f h) (f u) (f z) := fd ▸ M.map C (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
  have fht : f h≤t := fhv.le.trans ((T.lt_w.trans T.step.lt).le.trans (T.le_l.trans B.top.bound))
  have V : f h<δ := fht.trans_lt U.base.bound
  have Md := QuietObstruction.anchored hreg U le_rfl N V (N.hi.le.trans fht)
  exact N.1.ne ((T.fixed_below (f h) (jfu.trans (N.1.trans N.hi)).le fhv.le)
      N.2 V le_rfl Md (i:=1) (by decide) N.lo.le (N.1.trans N.hi))

/-- No interior label has an incoming strict direct pin from above d.
Even if its original pin roof is high, pull it to the immediate roof. -/
theorem terminal_no_incoming_interior {u : Ω} (vu : v<u) (uw : u<wv) :
    ¬IncomingPin d u := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro ⟨p,D⟩
  rcases lt_trichotomy p v with pv|pv|vp
  · exact T.guard_tail.no_cross hreg U D.pin.choose_spec D.low pv
      ((show Reach v lv from T.greatest.1).lower vu.le (uw.le.trans T.step.le))
  · subst p
    exact uw.ne (terminal_unique_target hreg B U L T vu D.pin.choose_spec)
  obtain ⟨h,K⟩:=exists_covBy_of_noMaxOrder u
  exact terminal_no_subterminal_pin hreg B U L T (T.above_j.trans vp) D.lt
    ((le_of_not_gt (K.2 uw)).trans_lt T.step.lt)
    (D.pin.choose_spec.pull (reach_refl _) D.lt K)

/-- Old pin transport supplies the spine stop at every interior
point without assuming any new FixedBelow facts there. -/
theorem terminal_spine_interior {u : Ω} (vu : v<u) (uw : u<wv) : SpineStop d u := by
  classical
  obtain ⟨p_base,pc,Q_base⟩:=B.roof.base_pin hreg U
  obtain ⟨b_pin,br,a₁,p₁,w₁,k₁,da₁,_,_,a₁w₁,w₁k₁,k₁b,H_pin,_⟩:=B.pin
  have da : d<a := B.below.low.trans B.roof.above
  have cu : c<u := L.lt.trans (T.above_j.trans vu)
  have ru : r<u := B.roof.above.trans (B.roof.roof_lt.trans cu)
  have w₁b : w₁<b_pin := w₁k₁.trans k₁b
  have a₁b : a₁<b_pin := a₁w₁.trans w₁b
  let A : Finset Ω := {d,a,p_base,a₁,w₁,b_pin}
  refine ⟨A,?_,?_⟩
  · intro z hz
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [B.below.low.trans ru,B.roof.roof_lt.trans cu,pc.trans_lt cu,
      a₁b.trans (br.trans ru),w₁b.trans (br.trans ru),br.trans ru]
  intro F s b f I P low fd R
  by_contra! df
  have dF : d∈F := I (by simp [A])
  have aF : a∈F := I (by simp [A])
  have pF : p_base∈F := I (by simp [A])
  have a₁F : a₁∈F := I (by simp [A])
  have w₁F : w₁∈F := I (by simp [A])
  have bF : b_pin∈F := I (by simp [A])
  have Cof := (Q_base.map P dF aF pF).cofinal (P.mono _ dF _ aF da)
  have rfd : r<f d := (B.below.source_above ru.le df R).lt_of_ne
    (fun e=>B.below.no_cofinal (e.symm ▸ Cof))
  have cfd : c<f d := by
    by_contra! fdc
    have S := B.roof.local_seal hreg U B.below.low
    exact cu.not_ge (S.test.isolates S.low S.reach rfd fdc R)
  have jfd : j≤f d := by
    by_contra! fdj
    have Q := (L.all _ fdj).resolve_left cfd.not_gt
    exact not_step_of_reachCofinal Cof (step_of_finiteLayer_lt Q cfd)
  exact terminal_no_subterminal_pin hreg B U L T
    (jfd.trans_lt (P.mono _ dF _ a₁F da₁))
    (P.mono _ a₁F _ w₁F a₁w₁)
    ((low b_pin (by simp [A])).trans (uw.trans T.step.lt))
    (H_pin.map P a₁F w₁F bF)

variable {n i : ℕ} {x y : ℕ→Ω}

/-- The terminal root actually has a full guard for every row with
a proper output strictly before the pivot, including roof l_v.
The exceptional roof never appears in the interior guard induction. -/
theorem terminal_row_interior (e : E n x y) (V : y n<δ)
    (s : i<n) (vy : v≤y i) (yw : y i<wv)
    (M : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) v v ∧ ∀ m≤ n,x m≤v→x m=y m := by
  have yl : y i≤lv := yw.le.trans T.step.le
  have yt : y i≤t := yl.trans (T.le_l.trans B.top.bound)
  have R : Reach v (y i) := (show Reach v lv from T.greatest.1).lower vy yl
  by_cases eq : y n=lv
  · rcases T.guard_tail.dichotomy hreg U T.spine e V s vy yt R M with Z|⟨K,_⟩
    · refine ⟨Z,fun m hm xm=>?_⟩
      rcases xm.lt_or_eq with l|l
      · exact T.guard_tail.before e V s vy yt R M hm l
      exact marked_finite e Z hm (l.symm ▸ FiniteLayer.base v)
    exact (K.2 yw (eq.symm ▸ T.step.lt)).elim
  exact T.row_ne e V eq s vy yt R M

#print axioms terminal_spine_interior
#print axioms terminal_no_low_motion
#print axioms terminal_no_incoming_interior
#print axioms terminal_row_interior
end LogicUnity.CrossRepo.DotEClosurePacketSeedGuard

namespace LogicUnity.CrossRepo.DotEClosurePacketSeedGuard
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
open LogicUnity.CrossRepo.DotEClosurePacketTerminal
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin (TerminalCofinalPin)
open LogicUnity.CrossRepo.DotEClosurePacketNoJump
open LogicUnity.CrossRepo.DotEClosureSubcapCover
open LogicUnity.CrossRepo.DotEClosurePacketGeometry
open LogicUnity.CrossRepo.DotEClosurePacketLayer
open LogicUnity.CrossRepo.DotEClosurePacketHorizon
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
include hreg B U L T

/-- Fixedness of all marked pairs whose output stays below the pivot.
No assertion about the original exceptional v -> wv is made. -/
def InteriorFixedBelow (d z wv δ : Ω) :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ→Ω⦄, E n x y → y n<δ → z≤y n →
    Marked (Response n x y E E) (y n) d d → i<n → d≤x i → x i<z → y i<wv →
    x i=y i

/-- At an interior root a strict marked escape would produce a
subterminal motion, already ruled out by cofinal reflection. This
removes the need for a second terminal obstruction. -/
theorem terminal_interior_guards (Xmax : MaxPacketCover hreg d r t δ)
    {u : Ω} (uv : u<wv)
    (Hbelow : ∀ z,v<z→z≤u→InteriorFixedBelow d z wv δ) :
    ∀ z,v<z→z≤u→¬Step z→RowGuard d z t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro vz zu Nz
    have zw : z<wv := zu.trans_lt uv
    have zl : z≤l := zw.le.trans (T.step.le.trans T.le_l)
    have zv : z≤t := zl.trans B.top.bound
    have dz : d<z := T.guard_tail.low.trans vz
    have jz : j<z := T.above_j.trans vz
    by_cases Cz : ReachCofinal z z
    · have D : GuardTail d z t δ := by
        refine ⟨dz,zv,fun p pz=>?_⟩
        obtain ⟨b,g,bz,R⟩ := Cz (max v p) (max_lt vz pz)
        have vb : v<b := (le_max_left _ _).trans_lt g
        have pb : p<b := (le_max_right _ _).trans_lt g
        exact ⟨b,pb,bz,R,ih b bz vb (bz.le.trans zu) (no_step_of_reach R bz)⟩
      intro n x y i e V s g q R M
      have yw : y i<wv := T.closed_mid vz zw R
      rcases D.dichotomy hreg U (terminal_spine_interior hreg B U L T vz zw) e V s g q R M with Z|⟨K,N⟩
      · refine ⟨Z,fun m hm xm=>?_⟩
        rcases xm.lt_or_eq with l|l
        · exact D.before e V s g q R M hm l
        exact marked_finite e Z hm (l.symm ▸ FiniteLayer.base z)
      exact (terminal_no_low_motion hreg B U L T jz ((le_of_not_gt (K.2 yw)).trans_lt T.step.lt) N).elim
    · obtain ⟨p,loc,Np,Ppz⟩:=reachParent_in_band hreg B U Xmax L jz.le zl Cz
      have Rvz : Reach v z := (show Reach v lv from T.greatest.1).lower vz.le (zw.le.trans T.step.le)
      have vp : v≤p := le_of_not_gt fun pv=>Ppz.gap v pv vz Rvz
      intro n x y i e V s g q R M
      have yw : y i<wv := T.closed_mid vz zw R
      have W : Marked (Response n x y E E) (y n) p p ∧ ∀ m≤ n,x m≤p→x m=y m := by
        rcases vp.eq_or_lt with rfl|vp
        · exact terminal_row_interior hreg B U L T e V s (Ppz.lt.le.trans g) yw M
        exact (ih p Ppz.lt vp (Ppz.lt.le.trans zu) Np) e V s
          (Ppz.lt.le.trans g) q (reach_trans Ppz.reach R) M
      have jn := g.trans_lt (e.shape.right _ _ s le_rfl)
      have dp : d≤p := T.guard_tail.low.le.trans vp
      have A (m : ℕ) (h : m ≤ i) (a : x m<z) : x m=y m := by
        rcases le_or_gt (x m) p with q|q
        · exact W.2 _ (h.trans s.le) q
        have my : y m≤y i := h.eq_or_lt.elim (fun r=>(congrArg y r).le)
          (fun r=>(e.shape.right _ _ r s.le).le)
        exact Hbelow z vz zu e V jn.le M (h.trans_lt s) (dp.trans q.le) a (my.trans_lt yw)
      have gx : z≤x i := le_of_not_gt fun t=>g.not_gt ((A i le_rfl t).symm.trans_lt t)
      have Z := Ppz.mark e s gx R W.1
      refine ⟨Z,fun m h a=>?_⟩
      rcases a.eq_or_lt with l|l
      · exact marked_finite e Z h (l.symm ▸ FiniteLayer.base z)
      exact A m (le_of_not_gt fun g=>l.not_ge (gx.trans (e.shape.left _ _ g h).le)) l

/-- Flatness of a nonstep interior roof needs only the interior
fixed-prefix hypothesis, not a global FixedBelow across the pivot. -/
theorem terminal_interior_flat {z : Ω} (vz : v<z) (zw : z<wv)
    (H : InteriorFixedBelow d z wv δ) (N : ¬Step z) : FlatRoof d z := by
  intro n x y e X Y i s g
  have zt : z≤t := zw.le.trans (T.step.le.trans (T.le_l.trans B.top.bound))
  have V := Y.trans_lt (zt.trans_lt U.base.bound)
  have it := ((e.shape.right _ _ s le_rfl).trans_eq Y).le.trans zt
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have A := QuietObstruction.exceptional hreg U e V s g it M
    exact N ⟨_,Y ▸ U.immediate hreg A.motion⟩
  intro m h
  rcases h.eq_or_lt with rfl|h
  · exact X.trans Y.symm
  rcases le_or_gt (x m) d with dx|dx
  · have R := (U.limit.reach hreg U.lt.le).2.lower g it
    exact (RowGuard.base U e V s g it R Md).2 m h.le dx
  have my := (e.shape.right _ _ h le_rfl).trans_eq Y
  exact H e V Y.ge Md h dx.le ((e.shape.le _ h.le).trans_lt my) (my.trans zw)

#print axioms terminal_interior_guards
#print axioms terminal_interior_flat
end LogicUnity.CrossRepo.DotEClosurePacketSeedGuard


namespace LogicUnity.CrossRepo.DotEClosurePacketTerminal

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
open LogicUnity.CrossRepo.JointPinsCutPrefixLowering (replacePrefix)
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open LogicUnity.CrossRepo.JointPinsClosureClusterSite
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit (QuietObstruction)
open LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureLimitHorizon
open LogicUnity.CrossRepo.DotEClosurePacketHorizon
open LogicUnity.CrossRepo.DotEClosurePacketNoJump
open LogicUnity.CrossRepo.DotEClosureSubcapCover
open LogicUnity.CrossRepo.DotEClosurePacketGeometry
open LogicUnity.CrossRepo.DotEClosurePacketLayer
open LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryWindow
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlan
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanPinnedFix
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyLeastCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralRestore
  LogicUnity.CrossRepo.DotJointPinsReachLimitMovingWindow
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlainRows
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginOrder
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog
  LogicUnity.CrossRepo.DotJointPinsReachLimitRestoreOrigin
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanBuild
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighLanding
  LogicUnity.CrossRepo.DotJointPinsReachLimitInputGraphCover
  LogicUnity.CrossRepo.DotJointPinsReachLimitLandingPrefixRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitOutputHorizon
  LogicUnity.CrossRepo.DotJointPinsReachLimitCapParameter
  LogicUnity.CrossRepo.DotJointPinsReachLimitExactLandingAlternative
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighParentCopy
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryOriginCap
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitPivot
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail
  LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanFixed
  LogicUnity.CrossRepo.DotJointPinsReachLimitLocalOriginCap
  LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeStop
  LogicUnity.CrossRepo.DotJointPinsReachLimitIntegratedEFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInterior
  LogicUnity.CrossRepo.DotJointPinsReachLimitCoreReduction
  LogicUnity.CrossRepo.DotJointPinsReachLimitPathTrap
  LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalRankFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyInteriorTop
  LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin
  LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitMark
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginReset
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowInduction
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlain
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlainTail
  LogicUnity.CrossRepo.DotJointPinsReachLimitLeastCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitPacketKeep
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPacketKeep
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyEscape
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanBuild
  LogicUnity.CrossRepo.DotJointPinsReachLimitAllOriginFloor
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBasePlan
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalDirect
  LogicUnity.CrossRepo.DotJointPinsReachLimitOutgoingHorizon
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeneralRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitRows
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStopGeometry
  LogicUnity.CrossRepo.DotJointPinsReachLimitCapObstruction
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryStopFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitHeight
  LogicUnity.CrossRepo.DotJointPinsReachLimitParentHorizonTest
  LogicUnity.CrossRepo.DotJointPinsReachLimitLocalFixedStamp
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
  LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteHorizonCore

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ u u_hi y_hi : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (Xmax : MaxPacketCover hreg d r t δ)

include hreg B U Xmax in
/-- Assuming no `TerminalCofinalPin` occurs at or below `u_hi`, given `FixedBelow` on `[j, u_hi]`
(`u_hi ≤ l`), **every** nonstep `v ∈ [j, u_hi]` (both cofinal and non-cofinal) carries
`RowGuard d v t δ`. -/
theorem rowGuard_of_fixedBelow_bounded_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, v ≤ u_hi ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ) :
    ∀ v, j ≤ v → v ≤ u_hi → ¬Step v → RowGuard d v t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro jv vu Nv
    by_cases Cv : ReachCofinal v v
    · have jv_lt : j < v := jv.lt_of_ne fun e => layerEnd_not_cofinal L (e ▸ Cv)
      have vl : v ≤ l := vu.trans ul
      have rv : r < v := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jv_lt))
      have dv : d < v := B.below.low.trans rv
      have vt : v ≤ t := vl.trans B.top.bound
      have Hbelow_v : ∀ z, j ≤ z → z ≤ v → FixedBelow d z δ :=
        fun z jz zv => Hbelow z jz (zv.trans vu)
      have GT_v : GuardTail d v t δ := by
        refine ⟨dv, vt, fun z zv => ?_⟩
        obtain ⟨b, mzb, bv, Rbv⟩ := Cv (max j z) (max_lt jv_lt zv)
        have jb : j ≤ b := ((le_max_left j z).trans_lt mzb).le
        have zb : z < b := (le_max_right j z).trans_lt mzb
        have Nb : ¬Step b := no_step_of_reach Rbv bv
        exact ⟨b, zb, bv, Rbv, ih b bv jb (bv.le.trans vu) Nb⟩
      have Spine_v : SpineStop d v :=
        spineStop_of_fixedBelow hreg B U L jv_lt vl Hbelow_v
      have NoPin_v : ¬IncomingPin d v :=
        no_incomingPin_of_fixedBelow_at hreg B U L jv vl (Hbelow v jv vu)
      obtain ⟨a_s, l_v, H_s, _⟩ := Cv.shared U dv vt
      have R_v_lv : Reach v l_v := H_s.closed hreg Cv
      have lv_top : IsGreatest {z | Reach v z} l_v :=
        ⟨R_v_lv, fun _ Rvz => H_s.top.2 (reach_trans H_s.to_limit Rvz)⟩
      have R_r_v : Reach r v := (show Reach r l from B.top.top.1).lower rv.le vl
      have lv_le_l : l_v ≤ l := B.top.top.2 (reach_trans R_r_v R_v_lv)
      have hrow_ne : ∀ ⦃n' i' : ℕ⦄ ⦃x' y' : ℕ → Ω⦄,
          E n' x' y' → y' n' < δ → y' n' ≠ l_v → i' < n' → v ≤ y' i' → y' i' ≤ t →
          Reach v (y' i') → Marked (Response n' x' y' E E) (y' n') d d →
            Marked (Response n' x' y' E E) (y' n') v v ∧
            ∀ m' ≤ n', x' m' ≤ v → x' m' = y' m' := by
        intro n' i' x' y' e' V' yn_ne s' v_yi' yi'_t Rvy' Md'
        rcases GT_v.dichotomy hreg U Spine_v e' V' s' v_yi' yi'_t Rvy' Md' with Mv | ⟨Kyn', Mot'⟩
        · refine ⟨Mv, fun m' hm' x_le => ?_⟩
          rcases x_le.lt_or_eq with xlt | xeq
          · exact GT_v.before e' V' s' v_yi' yi'_t Rvy' Md' hm' xlt
          · exact marked_finite e' Mv hm' (xeq.symm ▸ FiniteLayer.base v)
        · exfalso
          have Pin' : DirectPin v (y' i') (y' n') :=
            guardTail_pin_unconditional hreg U GT_v Mot' Kyn' yi'_t Rvy'
          have yi'_lt_lv : y' i' < l_v :=
            guardTail_taller_unconditional hreg U GT_v Pin' Mot'.1 lv_top
          have yn'_lt_lv : y' n' < l_v :=
            (le_of_not_gt (Kyn'.2 yi'_lt_lv)).lt_of_ne yn_ne
          exact no_subhorizon_pin_of_fixedBelow hreg B U L jv_lt vl Hbelow_v
            Mot'.1 yn'_lt_lv R_v_lv Pin'
      intro n x y i e V s v_yi yi_t Rvy Md
      by_cases h_ne : y n ≠ l_v
      · exact hrow_ne e V h_ne s v_yi yi_t Rvy Md
      · push Not at h_ne
        rcases GT_v.dichotomy hreg U Spine_v e V s v_yi yi_t Rvy Md with Mv | ⟨Kyn, Mot⟩
        · refine ⟨Mv, fun m hm x_le => ?_⟩
          rcases x_le.lt_or_eq with xlt | xeq
          · exact GT_v.before e V s v_yi yi_t Rvy Md hm xlt
          · exact marked_finite e Mv hm (xeq.symm ▸ FiniteLayer.base v)
        · exfalso
          have Kwl : y i ⋖ l_v := h_ne ▸ Kyn
          have Mot_l : Motion d l_v v (y i) := h_ne ▸ Mot
          have Pin_l : DirectPin v (y i) l_v :=
            guardTail_pin_unconditional hreg U GT_v Mot_l Kwl yi_t Rvy
          have P_v_yi : ReachParent v (y i) := by
            refine ⟨Mot.1, Rvy, fun z vz zyi Rz => ?_⟩
            obtain ⟨z_next, Kz⟩ := exists_covBy_of_noMaxOrder z
            have zn_lt_lv : z_next < l_v := (le_of_not_gt (Kz.2 zyi)).trans_lt Kwl.lt
            have Pin_z : DirectPin v z z_next := Pin_l.pull Rz vz Kz
            exact no_subhorizon_pin_of_fixedBelow hreg B U L jv_lt vl Hbelow_v
              vz zn_lt_lv R_v_lv Pin_z
          have closed_mid : ∀ ⦃z y'⦄, v < z → z < y i → Reach z y' → y' < y i := by
            intro z y' vz zyi Rzy'
            by_contra! yi_le
            exact P_v_yi.gap z vz zyi (Rzy'.lower zyi.le yi_le)
          exact NoTerm ⟨v, y i, l_v, vu, jv_lt, Mot.1, Kwl, lv_le_l, Cv, lv_top, Hbelow_v,
            Spine_v, NoPin_v, GT_v, Mot_l, Pin_l, P_v_yi, closed_mid, hrow_ne⟩
    · obtain ⟨p, ploc, Np, Ppv⟩ := reachParent_in_band hreg B U Xmax L jv (vu.trans ul) Cv
      have Rp : RowGuard d p t δ := by
        rcases ploc with rfl | ⟨jp, pv⟩
        · exact B.guard hreg
        · exact ih p pv jp (pv.le.trans vu) Np
      have dp : d ≤ p := by
        rcases ploc with rfl | ⟨jp, _⟩
        · exact B.below.low.le
        · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
      exact (Hbelow v jv vu).row Ppv Rp dp

include hreg B U Xmax in
/-- Assuming no `TerminalCofinalPin` occurs at or below `u_hi`, under `FixedBelow` on `[j, u_hi]`
(`u_hi ≤ l`), every `v ∈ [j, u_hi]` satisfies `SourceRowsBefore (o) d v t δ`. -/
theorem sourceRowsBefore_of_fixedBelow_bounded_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, v ≤ u_hi ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    (jv : j ≤ v) (vu : v ≤ u_hi) :
    SourceRowsBefore (o) d v t δ := by
  intro z zv Mz Rzv
  have rv : r ≤ v := (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jv))).le
  have rz : r ≤ z := B.below.source_above rv Mz.choose_spec.1 Rzv
  rcases rz.eq_or_lt with rfl | rz'
  · exact B.top.row
  rcases le_or_gt z c with zc | cz
  · have S := B.roof.local_seal hreg U B.below.low
    exact ((L.lt.trans_le jv).not_ge (S.test.isolates S.low S.reach rz' zc Rzv)).elim
  rcases lt_or_ge z j with zj | jz
  · have Fz : FiniteLayer c z := (L.all _ zj).resolve_left cz.not_gt
    exact (no_step_of_reach Rzv zv (step_of_finiteLayer_lt Fz cz)).elim
  have Nz : ¬Step z := no_step_of_reach Rzv zv
  have zu : z ≤ u_hi := zv.le.trans vu
  have Rwz : RowGuard d z t δ :=
    rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow z jz zu Nz
  exact sourceRow_of_rowGuard hreg Rwz
    (no_incomingPin_of_fixedBelow_at hreg B U L jz (zu.trans ul) (Hbelow z jz zu))

include hreg B U Xmax in
/-- Assuming no `TerminalCofinalPin` occurs at or below `u_hi`, every nonstep, non-cofinal
`w_lim ∈ [j, u_hi]` failing to reach `y_hi ∈ (w_lim, l]` admits a nested
`SourceGeometry (o) d p w_lim t δ l_w` with `p = r ∨ (j ≤ p ∧ p < w_lim)`, `¬Step p`,
and `w_lim < l_w < y_hi`. -/
theorem sourceGeometry_of_unreached_bounded_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, v ≤ u_hi ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    {w_lim : Ω} (jw : j ≤ w_lim) (wu : w_lim ≤ u_hi) (Nw : ¬Step w_lim)
    (noCw : ¬ReachCofinal w_lim w_lim)
    (wy : w_lim < y_hi) (yl : y_hi ≤ l) (nR : ¬Reach w_lim y_hi) :
    ∃ p l_w, (p = r ∨ (j ≤ p ∧ p < w_lim)) ∧ ¬Step p ∧
      w_lim < l_w ∧ l_w < y_hi ∧ SourceGeometry (o) d p w_lim t δ l_w := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have wl : w_lim ≤ l := wu.trans ul
  have Hw : FixedBelow d w_lim δ := Hbelow w_lim jw wu
  have Rw : RowGuard d w_lim t δ :=
    rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow w_lim jw wu Nw
  obtain ⟨p, ploc, Np, Ppw⟩ := reachParent_in_band hreg B U Xmax L jw wl noCw
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have dw : d < w_lim :=
    B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jw)))
  have wt : w_lim ≤ t := wl.trans B.top.bound
  have Flat_w : FlatRoof p w_lim := flatRoof_of_le (Hw.flat hreg U wt Nw) dp
  have SR_w : SourceRow (o) d w_lim t δ :=
    sourceRow_of_rowGuard hreg Rw (no_incomingPin_of_fixedBelow_at hreg B U L jw wl Hw)
  obtain ⟨w', Kw⟩ := exists_covBy_of_noMaxOrder w_lim
  have Rww' : Reach w_lim w' := Hw.further hreg U dw wt Nw Kw
  let Bad : Set Ω := {v' | w_lim < v' ∧ ¬Reach w_lim v'}
  obtain ⟨m_bad, ⟨wmb, nRmb⟩, mb_min⟩ := (@wellFounded_lt Ω _ _).has_min Bad ⟨y_hi, wy, nR⟩
  have mb_le : m_bad ≤ y_hi := le_of_not_gt fun h => mb_min y_hi ⟨wy, nR⟩ h
  have reach_below : ∀ z, w_lim ≤ z → z < m_bad → Reach w_lim z := by
    intro z wz zmb
    rcases wz.eq_or_lt with rfl | wz'
    · exact reach_refl w_lim
    by_contra nRz
    exact mb_min z ⟨wz', nRz⟩ zmb
  have step_mb : Step m_bad := by
    by_contra nS
    apply nRmb
    refine reach_right_limit wmb ?_ reach_below
    intro z zmb
    obtain ⟨z', Kz⟩ := exists_covBy_of_noMaxOrder z
    have z'le : z' ≤ m_bad := le_of_not_gt (Kz.2 zmb)
    exact ⟨z', Kz.lt, z'le.lt_of_ne fun e => nS ⟨z, e ▸ Kz⟩⟩
  obtain ⟨l_w, Klw⟩ := step_mb
  have w'_lt_mb : w' < m_bad := by
    by_contra! h
    exact nRmb (Rww'.lower wmb.le h)
  have w_lt_lw : w_lim < l_w := Kw.lt.trans_le (Klw.le_of_lt w'_lt_mb)
  have lw_lt_y : l_w < y_hi := Klw.lt.trans_le mb_le
  have Rwlw : Reach w_lim l_w := reach_below l_w w_lt_lw.le Klw.lt
  have greatest : IsGreatest {v' | Reach w_lim v'} l_w := by
    refine ⟨Rwlw, fun v' Rv' => ?_⟩
    by_contra! lwv
    exact nRmb ((show Reach w_lim v' from Rv').lower wmb.le (le_of_not_gt (Klw.2 lwv)))
  have lw_t : l_w ≤ t := (lw_lt_y.le.trans yl).trans B.top.bound
  exact ⟨p, l_w, ploc, Np, w_lt_lw, lw_lt_y,
    ⟨Ppw, Nw, SR_w, Flat_w, w_lt_lw, greatest, lw_t⟩⟩

include hreg B U Xmax in
theorem no_age_to_child_bounded_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, v ≤ u_hi ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    {b' : Ω} (ploc : p = r ∨ (j ≤ p ∧ p < v))
    (jv : j ≤ v) (vu : v ≤ u_hi) (Ppv : ReachParent p v)
    (bv : b' < v) (H : Age p b' v) : False := by
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  obtain ⟨a', pa', a'b, R, Lev⟩ := first_age hreg H
  have a'v : a' < v := a'b.trans_lt bv
  have Na' : ¬Step a' := by
    rintro ⟨z, K⟩
    have P : PrefixLevel p z := by
      rcases (K.le_of_lt pa').eq_or_lt with e | h
      · exact e ▸ PrefixLevel.base _
      obtain ⟨s', zs, sa, Ps⟩ := Lev _ h K.lt
      exact (le_antisymm (K.le_of_lt sa) zs) ▸ Ps
    exact a'v.not_ge ((P.next K).blocks R le_rfl)
  have Pa' : ReachParent p a' := by
    refine ⟨pa', Ppv.reach.lower pa'.le a'v.le, ?_⟩
    intro c' pc' ca' T
    obtain ⟨s', cs, sa, Ps⟩ := Lev _ pc' ca'
    have Rd : Age p c' v := E.comp (E.param T pc') R
    exact (sa.trans a'v).not_ge (Ps.blocks Rd cs)
  rcases lt_or_ge a' j with a'j | ja'
  · rcases ploc with hp_eq | ⟨jp, _⟩
    · subst hp_eq
      obtain ⟨b₀, a'b₀, b₀j, Pb₀⟩ :=
        B.levels hreg L (B.roof.relative_roof hreg U B.below.low) pa' a'j
      exact (b₀j.trans_le jv).not_ge (Pb₀.blocks R a'b₀)
    · exact (a'j.not_ge (jp.trans pa'.le)).elim
  · have a'u : a' ≤ u_hi := a'v.le.trans vu
    have Ha' : FixedBelow d a' δ := Hbelow a' ja' a'u
    have nRa'v : ¬Reach a' v := Ppv.gap a' pa' a'v
    have vl : v ≤ l := vu.trans ul
    obtain ⟨_, l_a, _, _, a'_lt_la, la_lt_v, SGa⟩ :=
      sourceGeometry_of_unreached_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow ja' a'u Na'
        Pa'.no_cofinal a'v vl nRa'v
    have Flat_a' : FlatRoof p a' :=
      flatRoof_of_le (Ha'.flat hreg U ((a'v.le.trans vl).trans B.top.bound) Na') dp
    have SGa' : SourceGeometry (o) d p a' t δ l_a :=
      ⟨Pa', Na', SGa.row, Flat_a', a'_lt_la, SGa.top, SGa.bound⟩
    have SBa' : SourceRowsBefore (o) d a' t δ :=
      sourceRowsBefore_of_fixedBelow_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow ja' a'u
    exact skip_parent_child_no_age_le hreg U dp SGa' (SGa.bound.trans_lt U.base.bound) SBa'
      Lev la_lt_v R

include hreg B U Xmax in
theorem blockThrough_of_unreached_parent_child_bounded_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, v ≤ u_hi ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    {l_v : Ω} (jv : j ≤ v) (vu : v ≤ u_hi) (Nv : ¬Step v)
    (ploc : p = r ∨ (j ≤ p ∧ p < v)) (Rp : RowGuard d p t δ)
    (SG : SourceGeometry (o) d p v t δ l_v) :
    BlockThrough d p v l_v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have hk_choice : ∃ k_p, (p = k_p ∨ p ⋖ k_p) ∧ k_p < v ∧ ¬AnyMotion (o) d k_p := by
    by_cases Mp : AnyMotion (o) d p
    · obtain ⟨k_p, Kp⟩ := exists_covBy_of_noMaxOrder p
      have kp_lt_v : k_p < v :=
        (le_of_not_gt (Kp.2 SG.parent.lt)).lt_of_ne fun e => Nv ⟨p, e ▸ Kp⟩
      have kp_le_t : k_p ≤ t := (kp_lt_v.trans SG.longer).le.trans SG.bound
      exact ⟨k_p, .inr Kp, kp_lt_v, QuietObstruction.safe_succ hreg U Mp Kp kp_le_t⟩
    · exact ⟨p, .inl rfl, SG.parent.lt, Mp⟩
  obtain ⟨k_p, Lkp, kp_lt_v, Nkp⟩ := hk_choice
  have pk : p ≤ k_p := Lkp.elim le_of_eq CovBy.le
  have dkp : d ≤ k_p := dp.trans pk
  have Lev : ∀ s', p < s' → s' < v → ∃ z, s' ≤ z ∧ z < v ∧ PrefixLevel p z :=
    fun s' ps sv => missing_age hreg ps sv.le
      (no_age_to_child_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow ploc jv vu SG.parent sv)
  have SBv : SourceRowsBefore (o) d v t δ :=
    sourceRowsBefore_of_fixedBelow_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow jv vu
  have NoAge : ∀ z, l_v < z → ¬Age p v z := fun z lv_z Hage =>
    skip_parent_child_no_age_le hreg U dp SG (SG.bound.trans_lt U.base.bound) SBv Lev lv_z Hage
  have R_p_lv : Reach p l_v := reach_trans SG.parent.reach SG.top.1
  have D_p : RootGuard (o) d p k_p l_v :=
    Rp.restrict dp R_p_lv (SG.bound.trans_lt U.base.bound) SG.bound Lkp Nkp
  obtain ⟨b_v, Kbv⟩ := exists_covBy_of_noMaxOrder l_v
  have hNo : ¬Age p v b_v := NoAge b_v Kbv.lt
  have hShape : Shape 1 (cons p (fun _ => v)) (cons p (fun _ => b_v)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ j₁ hij hj
      obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ j₁ = 1 := by omega
      exact SG.parent.lt
    · intro i₁ j₁ hij hj
      obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ j₁ = 1 := by omega
      exact SG.parent.lt.trans (SG.longer.trans Kbv.lt)
    · intro i₁ hi
      interval_cases i₁
      exacts [le_rfl, SG.longer.le.trans Kbv.le]
  have hTest : ∃ B_v : Finset Ω, (∀ w' ∈ B_v, w' < b_v) ∧
      ¬∃ g, Response 1 (cons p (fun _ => v)) (cons p (fun _ => b_v)) E E B_v g := by
    by_contra h
    push Not at h
    exact hNo (unfold_E.mpr ⟨hShape, h⟩)
  obtain ⟨B_v, hBlow, hNoResp⟩ := hTest
  have hBle : ∀ w' ∈ B_v, w' ≤ l_v := fun w' hw => Kbv.le_of_lt (hBlow w' hw)
  let G_test : Finset Ω := {o, d, p, k_p, v, l_v} ∪ B_v
  have YG : ∀ z ∈ G_test, z ≤ l_v := by
    intro z hz
    simp only [G_test, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    have kp_le_lv : k_p ≤ l_v := (kp_lt_v.trans SG.longer).le
    rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl) | hz
    exacts [botElem_le hreg _, dkp.trans kp_le_lv, pk.trans kp_le_lv, kp_le_lv,
      SG.longer.le, le_rfl, hBle z hz]
  refine ⟨G_test, YG, ?_⟩
  intro F Sub s' f P fd fp
  by_contra! fv
  have Q : PosCopy s' d G_test f := P.restrict Sub
  have O : o ∈ G_test := by simp [G_test]
  have dG : d ∈ G_test := by simp [G_test]
  have pG : p ∈ G_test := by simp [G_test]
  have kG : k_p ∈ G_test := by simp [G_test]
  have vG : v ∈ G_test := by simp [G_test]
  have lG : l_v ∈ G_test := by simp [G_test]
  have IB : B_v ⊆ G_test := Finset.subset_union_right
  have M_raise : k_p ≤ f k_p := D_p.raise Q.mono pG kG fp
  have fkp_lt_fv : f k_p < f v := Q.mono k_p kG v vG kp_lt_v
  have p_lt_fv : p < f v := pk.trans_lt (M_raise.trans_lt fkp_lt_fv)
  have R_fv_flv : Reach (f v) (f l_v) := Q.keep 0 _ _ SG.top.1 (fun _ _ => ⟨vG, lG⟩)
  have flv : f l_v < v := by
    by_contra! v_le_flv
    exact SG.parent.gap (f v) p_lt_fv fv (R_fv_flv.lower fv.le v_le_flv)
  have N_lt_v : ∀ z ∈ G_test, f z < v := fun z hz =>
    (YG z hz).eq_or_lt.elim (fun e => (congrArg f e).trans_lt flv)
      (fun g => (Q.mono z hz l_v lG g).trans flv)
  have fd_le_kp : f d ≤ k_p := fd.le.trans dkp
  have W : PosCopy s' k_p G_test (restoreThrough k_p f) := by
    refine ⟨restore_order Q.mono kG M_raise, fun _ _ g => if_pos g.le, ?_, ?_⟩
    · intro z hz
      rcases le_or_gt z k_p with g | g
      · exact (show restoreThrough k_p f z = z from if_pos g).trans_lt
          (g.trans_lt (M_raise.trans_lt (Q.bound _ kG)))
      · exact (show restoreThrough k_p f z = f z from if_neg g.not_ge).trans_lt (Q.bound _ hz)
    · intro m' x' y' e' m_on
      have b_mem := (m_on _ le_rfl).2
      exact D_p.keep hreg U SG.bound e' m_on Q O dG pG kG fp fd_le_kp
        (YG _ b_mem) ((N_lt_v _ b_mem).trans SG.longer).le ((YG _ b_mem).trans_lt Kbv.lt)
        (D_p.fix_below hreg U SG.bound b_v (fun _ u' => Kbv.le_of_lt u'))
  refine hNoResp ⟨restoreThrough k_p f,
    fun x₁ hx₁ y₁ hy₁ hxy => W.mono x₁ (IB hx₁) y₁ (IB hy₁) hxy,
    fun x₁ hx₁ hxp => W.fix x₁ (IB hx₁) (hxp.trans_le pk), ?_, ?_,
    fun m' u' v' hE inB => W.keep m' u' v' hE fun j₁ hj₁ => ⟨IB (inB j₁ hj₁).1, IB (inB j₁ hj₁).2⟩⟩
  · intro i₁ hi hyB
    interval_cases i₁
    · exact show restoreThrough k_p f p = p from if_pos pk
    · exact (lt_irrefl b_v (hBlow b_v hyB)).elim
  · intro x₁ hx₁
    change restoreThrough k_p f x₁ < v
    rcases le_or_gt x₁ k_p with g | g
    · exact (show restoreThrough k_p f x₁ = x₁ from if_pos g).trans_lt (g.trans_lt kp_lt_v)
    · exact (show restoreThrough k_p f x₁ = f x₁ from if_neg g.not_ge).trans_lt (N_lt_v x₁ (IB hx₁))


include hreg B U Xmax in
/-- A block at u can be propagated down the earlier ancestry whenever the start w₀
actually reaches u. No finite layer from w₀ to u is required. -/
theorem descent_blockThrough_across_reaching_ancestors (L : LayerEnd c j)
    (ul : u ≤ l)
    {w₀ : Ω} (jw₀ : j ≤ w₀) (w₀u : w₀ ≤ u) (Nw₀ : ¬Step w₀)
    (Rw₀u : Reach w₀ u)
    (NoTerm : ¬∃ v w_v l_v, v ≤ w₀ ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ w₀ → FixedBelow d z δ)
    (uy : u < y_hi) (yl : y_hi ≤ l) :
    ∀ v', j ≤ v' → v' ≤ w₀ → ¬Step v' → Reach v' w₀ → ¬Reach v' y_hi →
      ∀ z_blk l_tail, u ≤ z_blk → z_blk < y_hi → l_tail < y_hi →
        BlockThrough d v' z_blk l_tail →
        ∃ p_anc z_fin l_cut,
          (p_anc = r ∨ (j ≤ p_anc ∧ p_anc ≤ w₀)) ∧
          RowGuard d p_anc t δ ∧ Reach p_anc y_hi ∧
          u ≤ z_fin ∧ z_fin < y_hi ∧ l_cut < y_hi ∧
          BlockThrough d p_anc z_fin l_cut := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v'
  induction v' using WellFoundedLT.induction with
  | ind v' ih =>
    intro jv' v'w₀ Nv' Rv'w₀ nRv' z_blk l_tail uz_blk zblk_y ltail_y T_tail
    have v'u : v' ≤ u := v'w₀.trans w₀u
    by_cases Cv' : ReachCofinal v' v'
    · have jv'_lt : j < v' := jv'.lt_of_ne fun e => layerEnd_not_cofinal L (e ▸ Cv')
      have dv' : d < v' :=
        B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jv'_lt)))
      have v't : v' ≤ t := (v'u.trans ul).trans B.top.bound
      obtain ⟨a_s, l_v', H_s, lv'_le_t⟩ := Cv'.shared U dv' v't
      have R_v'_lv' : Reach v' l_v' := H_s.closed hreg Cv'
      have lv'_top : IsGreatest {z | Reach v' z} l_v' :=
        ⟨R_v'_lv', fun _ R => H_s.top.2 (reach_trans H_s.to_limit R)⟩
      have lv'_lt_y : l_v' < y_hi := by
        by_contra! y_le_lv'
        exact nRv' (R_v'_lv'.lower (v'u.trans_lt uy).le y_le_lv')
      have u_le_lv' : u ≤ l_v' := lv'_top.2 (reach_trans Rv'w₀ Rw₀u)
      obtain ⟨b, m_lt_b, bv', Rbv'⟩ := Cv' (max a_s j) (max_lt H_s.below jv'_lt)
      have a_le_b : a_s ≤ b := ((le_max_left a_s j).trans_lt m_lt_b).le
      have jb : j < b := (le_max_right a_s j).trans_lt m_lt_b
      have Nb : ¬Step b := no_step_of_reach Rbv' bv'
      have Rb : RowGuard d b t δ :=
        rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L (w₀u.trans ul) NoTerm Hbelow b jb.le
          (bv'.le.trans v'w₀) Nb
      have R'_b : IsGreatest {z | Reach b z} l_v' :=
        ⟨H_s.common b (H_s.above.trans_le a_le_b) bv' Rbv', fun _ Q => H_s.sub a_le_b bv'.le Q⟩
      have nRby : ¬Reach b y_hi := fun Rby => lv'_lt_y.not_ge (R'_b.2 Rby)
      have db : d < b :=
        B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
      have hk_b : ∃ k_b, (b = k_b ∨ b ⋖ k_b) ∧ k_b ≤ l_v' ∧ ¬AnyMotion (o) d k_b := by
        by_cases Mb : AnyMotion (o) d b
        · obtain ⟨k_b, Kb⟩ := exists_covBy_of_noMaxOrder b
          have kbv' : k_b ≤ v' := le_of_not_gt (Kb.2 bv')
          exact ⟨k_b, .inr Kb, kbv'.trans (v'u.trans u_le_lv'),
            QuietObstruction.safe_succ hreg U Mb Kb (kbv'.trans v't)⟩
        · exact ⟨b, .inl rfl, (bv'.le.trans (v'u.trans u_le_lv')), Mb⟩
      obtain ⟨k_b, Lkb, kb_le_lv', Nkb⟩ := hk_b
      have bk : b ≤ k_b := Lkb.elim le_of_eq CovBy.le
      have D_b : RootGuard (o) d b k_b l_v' :=
        Rb.restrict db.le R'_b.1 (lv'_le_t.trans_lt U.base.bound) lv'_le_t Lkb Nkb
      have T_b_lv' : BlockThrough d b l_v' l_v' :=
        (D_b.last_test hreg U lv'_le_t kb_le_lv' R'_b).block (db.le.trans bk)
      exact ih b bv' jb.le (bv'.le.trans v'w₀) Nb (reach_trans Rbv' Rv'w₀) nRby
        l_v' l_v' u_le_lv' lv'_lt_y lv'_lt_y T_b_lv'
    · obtain ⟨p, l_1, ploc, Np, _, l1_lt_y, SG⟩ :=
        sourceGeometry_of_unreached_bounded_terminal hreg B U Xmax L (w₀u.trans ul) NoTerm Hbelow jv' v'w₀ Nv' Cv'
          (v'u.trans_lt uy) yl nRv'
      have Rp : RowGuard d p t δ := by
        rcases ploc with rfl | ⟨jp, pv'⟩
        · exact B.guard hreg
        · exact rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L (w₀u.trans ul) NoTerm Hbelow p jp
            (pv'.le.trans v'w₀) Np
      have T_pv' : BlockThrough d p v' l_1 :=
        blockThrough_of_unreached_parent_child_bounded_terminal hreg B U Xmax L (w₀u.trans ul) NoTerm Hbelow
          jv' v'w₀ Nv' ploc Rp SG
      have T_new : BlockThrough d p z_blk (max l_tail l_1) :=
        (T_tail.enlarge (le_max_left l_tail l_1)).compose (T_pv'.enlarge (le_max_right l_tail l_1))
      by_cases Rpy : Reach p y_hi
      · have ploc_w₀ : p = r ∨ (j ≤ p ∧ p ≤ w₀) :=
          ploc.imp_right fun ⟨jp, pv'⟩ => ⟨jp, pv'.le.trans v'w₀⟩
        exact ⟨p, z_blk, max l_tail l_1, ploc_w₀, Rp, Rpy, uz_blk, zblk_y,
          max_lt ltail_y l1_lt_y, T_new⟩
      · rcases ploc with hp_eq | ⟨jp, pv'⟩
        · rw [hp_eq] at Rpy
          have ry : r < y_hi :=
            (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jv'))).trans (v'u.trans_lt uy)
          exact (Rpy ((show Reach r l from B.top.top.1).lower ry.le yl)).elim
        · exact ih p pv' jp (pv'.le.trans v'w₀) Np (reach_trans SG.parent.reach Rv'w₀) Rpy
            z_blk (max l_tail l_1) uz_blk zblk_y (max_lt ltail_y l1_lt_y) T_new

#print axioms rowGuard_of_fixedBelow_bounded_terminal
#print axioms sourceRowsBefore_of_fixedBelow_bounded_terminal
#print axioms sourceGeometry_of_unreached_bounded_terminal
#print axioms no_age_to_child_bounded_terminal
#print axioms blockThrough_of_unreached_parent_child_bounded_terminal
#print axioms descent_blockThrough_across_reaching_ancestors
end LogicUnity.CrossRepo.DotEClosurePacketTerminal




namespace LogicUnity.CrossRepo.DotEClosurePacketSeedGuard
open LogicUnity.CrossRepo.DotEClosurePacketHorizon
open LogicUnity.CrossRepo.JointPinsClosureLimitHorizon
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
open LogicUnity.CrossRepo.DotEClosurePacketTerminal
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin (TerminalCofinalPin)
open LogicUnity.CrossRepo.DotEClosurePacketNoJump
open LogicUnity.CrossRepo.DotEClosureSubcapCover
open LogicUnity.CrossRepo.DotEClosurePacketGeometry
open LogicUnity.CrossRepo.DotEClosurePacketLayer
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.SubtleOmega
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
include hreg B U L T
variable {n i : ℕ} {x y : ℕ→Ω}

/-- A rising base would transport an old strict pin below l_v, which
the cofinal seal already excludes. The argument applies to all moving
inputs in [v,l_v], not just the boundary labels. -/
theorem terminal_fixThrough_inside (e : E n x y) (V : y n<δ)
    (s : i<n) (Md : Marked (Response n x y E E) (y n) d d)
    (vx : v≤x i) (xl : x i≤lv) (m : x i<y i) :
    y i≤l ∧ FixThrough d n x y := by
  classical
  have rc : r<c := B.roof.above.trans B.roof.roof_lt
  have cx : c<x i := L.lt.trans (T.above_j.trans_le vx)
  have rx : r<x i := rc.trans cx
  have dx : d<x i := B.below.low.trans rx
  have xn : x i<y n := m.trans (e.shape.right _ _ s le_rfl)
  have xl' : x i≤l := xl.trans T.le_l
  have Yt : y i≤t := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx.le)
    (xl'.trans B.top.bound)
  have Z : FixThrough d n x y := by
    by_contra N
    obtain ⟨p_base, pc, Q_base⟩ := B.roof.base_pin hreg U
    obtain ⟨b_pin, br, a₁, p₁, w₁, k₁, da₁, _, _, a₁w₁, w₁k₁, k₁b, H_pin, _⟩ := B.pin
    have da : d < a := B.below.low.trans B.roof.above
    have w₁b : w₁ < b_pin := w₁k₁.trans k₁b
    have a₁b : a₁ < b_pin := a₁w₁.trans w₁b
    let F : Finset Ω := {d, a, p_base, a₁, w₁, b_pin, y i}
    obtain ⟨f, _, PC, df, _, R_fd_x, fyi⟩ :=
      rising_replies hreg U e V s (dx.trans m) Yt Md N F (by
        intro z hz
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [dx.trans xn, (B.roof.roof_lt.trans cx).trans xn, (pc.trans_lt cx).trans xn,
          ((a₁b.trans br).trans rx).trans xn, ((w₁b.trans br).trans rx).trans xn,
          (br.trans rx).trans xn, e.shape.right _ _ s le_rfl])
    have dF : d ∈ F := by simp [F]
    have aF : a ∈ F := by simp [F]
    have pF : p_base ∈ F := by simp [F]
    have a₁F : a₁ ∈ F := by simp [F]
    have w₁F : w₁ ∈ F := by simp [F]
    have bF : b_pin ∈ F := by simp [F]
    have yiF : y i ∈ F := by simp [F]
    have C_fd : ReachCofinal (f d) (f d) :=
      (Q_base.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da)
    have r_lt_fd : r < f d :=
      (B.below.source_above rx.le df R_fd_x).lt_of_ne fun e' => B.below.no_cofinal (e'.symm ▸ C_fd)
    have c_lt_fd : c < f d := by
      by_contra! fdc
      have S := B.roof.local_seal hreg U B.below.low
      exact cx.not_ge (S.test.isolates S.low S.reach r_lt_fd fdc R_fd_x)
    have j_le_fd : j ≤ f d := by
      by_contra! fdj
      have Ffd : FiniteLayer c (f d) := (L.all _ fdj).resolve_left c_lt_fd.not_gt
      exact not_step_of_reachCofinal C_fd (step_of_finiteLayer_lt Ffd c_lt_fd)
    have fb_lt_x : f b_pin < x i :=
      (PC.mono _ bF _ yiF ((br.trans rx).trans m)).trans_eq fyi
    have fa₁ : f d < f a₁ := PC.mono _ dF _ a₁F da₁
    have fa₁_fw₁ : f a₁ < f w₁ := PC.mono _ a₁F _ w₁F a₁w₁
    have H' : DirectPin (f a₁) (f w₁) (f b_pin) := H_pin.map PC a₁F w₁F bF
    exact terminal_no_subterminal_pin hreg B U L T (j_le_fd.trans_lt fa₁) fa₁_fw₁
      (fb_lt_x.trans_le xl) H'
  exact ⟨(B.level hreg U).blocks (age_motion (Z.relative_motion e s dx m)) xl',Z⟩

/-- Earlier cofinal guard roots can protect the terminal roof itself. -/
theorem terminal_prior_block :
    ∃ b,j<b ∧ b<v ∧ RowGuard d b t δ ∧
      IsGreatest {z | Reach b z} lv ∧ BlockThrough d b lv lv := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have D := T.guard_tail
  obtain ⟨a_s,l',H_s,B_le⟩ := D.cofinal.shared U D.low D.bound
  have eq : l'=lv :=
    (H_s.top.2 (reach_trans H_s.to_limit T.greatest.1)).antisymm
      (T.greatest.2 (H_s.closed hreg D.cofinal)) |>.symm
  subst l'
  obtain ⟨b,G_lt,bv,R_bv,Y⟩ := D.tail _ (max_lt H_s.below T.above_j)
  have ab : a_s≤b := (le_max_left _ _).trans G_lt.le
  have jb : j<b := (le_max_right _ _).trans_lt G_lt
  have db : d<b := B.below.low.trans
    (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
  have R'_b : IsGreatest {z | Reach b z} lv :=
    ⟨H_s.common _ (H_s.above.trans_le ab) bv R_bv, fun _ Q => H_s.sub ab bv.le Q⟩
  have hk : ∃ k_cut,(b=k_cut ∨ b⋖k_cut) ∧ k_cut≤v ∧ ¬AnyMotion (botElem hreg) d k_cut := by
    by_cases Mb : AnyMotion (botElem hreg) d b
    · obtain ⟨k_cut,K⟩:=exists_covBy_of_noMaxOrder b
      have W : k_cut≤v := le_of_not_gt (K.2 bv)
      exact ⟨k_cut,.inr K,W,QuietObstruction.safe_succ hreg U Mb K (W.trans D.bound)⟩
    exact ⟨b,.inl rfl,bv.le,Mb⟩
  obtain ⟨k_cut,Lcut,W_le,Ncut⟩:=hk
  have bk : b≤k_cut := Lcut.elim le_of_eq CovBy.le
  have D_b : RootGuard (botElem hreg) d b k_cut lv :=
    Y.restrict db.le R'_b.1 (B_le.trans_lt U.base.bound) B_le Lcut Ncut
  exact ⟨b,jb,bv,Y,R'_b,(D_b.last_test hreg U B_le
    (W_le.trans ((T.lt_w.trans T.step.lt).le)) R'_b).block (db.le.trans bk)⟩

/-- A high marked row cannot escape the terminal horizon through any
input in [v,l_v]. The ancestry walk stays entirely in the already
pin-free, fixed band, and needs no global NoTerm assumption. -/
theorem terminal_no_crossing (Xmax : MaxPacketCover hreg d r t δ)
    (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (vx : v≤x i) (xl : x i≤lv) (ly : lv<y i) : False := by
  classical
  obtain ⟨yl,Z⟩ := terminal_fixThrough_inside hreg B U L T e V s Md vx xl (xl.trans_lt ly)
  obtain ⟨b,jb,bv,Rb,Top,Blk⟩ := terminal_prior_block hreg B U L T
  have blv : b≤lv := bv.le.trans (T.lt_w.trans T.step.lt).le
  have Nb : ¬Step b := no_step_of_reach Top.1 (bv.trans (T.lt_w.trans T.step.lt))
  have nR : ¬Reach b (y i) := fun R=>ly.not_ge (Top.2 R)
  have NoTerm : ¬∃ z w' l',z≤b ∧ TerminalCofinalPin d j l t δ z w' l' := by
    rintro ⟨z,w',l',zb,T'⟩
    exact before_terminal_no_pin hreg B U L T T'.above_j.le
      (zb.trans_lt bv) T'.lt_w T'.pin
  have Hbelow : ∀ z,j≤z→z≤b→FixedBelow d z δ :=
    fun z jz zb=>T.fixed_below z jz (zb.trans bv.le)
  obtain ⟨p_anc,z_fin,l_cut,ploc,Rp,Rpy,uz_fin,zfin_y,lcut_y,T_blk⟩ :=
    descent_blockThrough_across_reaching_ancestors hreg B U Xmax L T.le_l
      jb.le blv Nb Top.1 NoTerm Hbelow ly yl
      b jb.le le_rfl Nb (reach_refl b) nR lv lv le_rfl ly ly Blk
  have p_le_b : p_anc≤b := by
    rcases ploc with rfl|⟨_,pb⟩
    · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)) ).le
    · exact pb
  have Mp : Marked (Response n x y E E) (y n) p_anc p_anc :=
    (Rp e V s (p_le_b.trans (blv.trans ly.le)) (yl.trans B.top.bound) Rpy Md).1
  obtain ⟨A,LA,WA⟩ := T_blk
  obtain ⟨P,LP,WP⟩ := Mp
  have dlv : d<lv := T.guard_tail.low.trans (T.lt_w.trans T.step.lt)
  have yyn := e.shape.right _ _ s le_rfl
  let G : Finset Ω := {d,p_anc,z_fin,y i} ∪ (A∪P)
  obtain ⟨f,Resp,X⟩ := Z G (by
    intro z hz
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl|rfl|rfl)|hz|hz
    exacts [dlv.trans (ly.trans yyn), (p_le_b.trans blv).trans_lt (ly.trans yyn), zfin_y.trans yyn,yyn,
      (LA z hz).trans_lt (lcut_y.trans yyn),LP z hz])
  have fd : f d=d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x n) d G f := ⟨Resp.mono,fun _ hz g=>X _ hz g.le,Resp.bound,Resp.keep⟩
  have fp : p_anc≤f p_anc := WP _ _ Resp (fun _ hz=>by simp [G,hz])
  have fz : z_fin≤f z_fin := WA G (fun _ hz=>by simp [G,hz]) _ _ PC fd fp
  have yG : y i∈G := by simp [G]
  exact (xl.trans (uz_fin.trans fz)).not_gt ((Resp.mono _ (by simp [G]) _ yG zfin_y).trans_eq
    (Resp.pin _ s.le yG))

#print axioms terminal_fixThrough_inside
#print axioms terminal_prior_block
#print axioms terminal_no_crossing
end LogicUnity.CrossRepo.DotEClosurePacketSeedGuard



namespace LogicUnity.CrossRepo.DotEClosurePacketTerminal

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
open LogicUnity.CrossRepo.JointPinsCutPrefixLowering (replacePrefix)
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open LogicUnity.CrossRepo.JointPinsClosureClusterSite
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit (QuietObstruction)
open LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureLimitHorizon
open LogicUnity.CrossRepo.DotEClosurePacketHorizon
open LogicUnity.CrossRepo.DotEClosurePacketNoJump
open LogicUnity.CrossRepo.DotEClosureSubcapCover
open LogicUnity.CrossRepo.DotEClosurePacketGeometry
open LogicUnity.CrossRepo.DotEClosurePacketLayer
open LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryWindow
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlan
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanPinnedFix
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyLeastCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralRestore
  LogicUnity.CrossRepo.DotJointPinsReachLimitMovingWindow
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlainRows
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginOrder
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog
  LogicUnity.CrossRepo.DotJointPinsReachLimitRestoreOrigin
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanBuild
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighLanding
  LogicUnity.CrossRepo.DotJointPinsReachLimitInputGraphCover
  LogicUnity.CrossRepo.DotJointPinsReachLimitLandingPrefixRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitOutputHorizon
  LogicUnity.CrossRepo.DotJointPinsReachLimitCapParameter
  LogicUnity.CrossRepo.DotJointPinsReachLimitExactLandingAlternative
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighParentCopy
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryOriginCap
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitPivot
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail
  LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanFixed
  LogicUnity.CrossRepo.DotJointPinsReachLimitLocalOriginCap
  LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeStop
  LogicUnity.CrossRepo.DotJointPinsReachLimitIntegratedEFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInterior
  LogicUnity.CrossRepo.DotJointPinsReachLimitCoreReduction
  LogicUnity.CrossRepo.DotJointPinsReachLimitPathTrap
  LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalRankFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyInteriorTop
  LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin
  LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitMark
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginReset
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowInduction
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlain
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlainTail
  LogicUnity.CrossRepo.DotJointPinsReachLimitLeastCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitPacketKeep
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPacketKeep
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyEscape
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanBuild
  LogicUnity.CrossRepo.DotJointPinsReachLimitAllOriginFloor
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBasePlan
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalDirect
  LogicUnity.CrossRepo.DotJointPinsReachLimitOutgoingHorizon
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeneralRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitRows
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStopGeometry
  LogicUnity.CrossRepo.DotJointPinsReachLimitCapObstruction
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryStopFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitHeight
  LogicUnity.CrossRepo.DotJointPinsReachLimitParentHorizonTest
  LogicUnity.CrossRepo.DotJointPinsReachLimitLocalFixedStamp
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
  LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteHorizonCore

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ u u_hi y_hi : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (Xmax : MaxPacketCover hreg d r t δ)

variable {wv lv : Ω}
variable (L : LayerEnd c j) (T : TerminalCofinalPin d j l t δ v wv lv)
open LogicUnity.CrossRepo.DotEClosurePacketSeedGuard

include hreg B U Xmax L T in
theorem terminal_parent_inside {z : Ω} (vz : v<z) (zw : z<wv)
    (Cz : ¬ReachCofinal z z) :
    ∃ p, v≤p ∧ ¬Step p ∧ ReachParent p z := by
  have zl : z≤l := zw.le.trans (T.step.le.trans T.le_l)
  obtain ⟨p,_,Np,P⟩ := reachParent_in_band hreg B U Xmax L
    (T.above_j.trans vz).le zl Cz
  have Rvz : Reach v z := (show Reach v lv from T.greatest.1).lower vz.le (zw.le.trans T.step.le)
  exact ⟨p,le_of_not_gt fun pv=>P.gap v pv vz Rvz,Np,P⟩

include hreg B U Xmax L T in
theorem terminal_sourceRowsBefore {u z : Ω} (uw : u<wv) (vz : v<z) (zu : z≤u)
    (Hbelow : ∀ a,v<a→a≤u→InteriorFixedBelow d a wv δ) :
    SourceRowsBefore (o) d z t lv := by
  intro s sz Ms Rsz
  have zl : z≤l := (zu.trans_lt uw).le.trans (T.step.le.trans T.le_l)
  have rz : r≤z := (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans
    (T.above_j.trans vz)))).le
  have rs : r≤s := B.below.source_above rz Ms.choose_spec.1 Rsz
  have lvδ : lv<δ := (T.le_l.trans B.top.bound).trans_lt U.base.bound
  rcases rs.eq_or_lt with rfl|rs
  · intro n x y i e V
    exact B.top.row e (V.trans lvδ)
  rcases le_or_gt s c with sc|cs
  · have S := B.roof.local_seal hreg U B.below.low
    exact ((L.lt.trans (T.above_j.trans vz)).not_ge
      (S.test.isolates S.low S.reach rs sc Rsz)).elim
  rcases lt_or_ge s j with sj|js
  · have Fs : FiniteLayer c s := (L.all _ sj).resolve_left cs.not_gt
    exact (no_step_of_reach Rsz sz (step_of_finiteLayer_lt Fs cs)).elim
  have Ns : ¬Step s := no_step_of_reach Rsz sz
  have sl := sz.le.trans zl
  rcases lt_trichotomy s v with sv|sv|vs
  · have NT : ¬∃ a w' l',a≤s ∧ TerminalCofinalPin d j l t δ a w' l' := by
      rintro ⟨a,w',l',as,T'⟩
      exact before_terminal_no_pin hreg B U L T T'.above_j.le (as.trans_lt sv) T'.lt_w T'.pin
    have G := rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L sl NT
      (fun a ja as=>T.fixed_below _ ja (as.trans sv.le)) s js le_rfl Ns
    have G' : RowGuard d s t lv := fun _ _ _ _ e V=>G e (V.trans lvδ)
    exact sourceRow_of_rowGuard hreg G'
      (no_incomingPin_of_fixedBelow_at hreg B U L js sl (T.fixed_below _ js sv.le))
  · subst s
    have G' : RowGuard d v t lv := fun _ _ _ _ e V=>T.row_ne e (V.trans lvδ) V.ne
    exact sourceRow_of_rowGuard hreg G' T.no_incoming
  · have G := terminal_interior_guards hreg B U L T Xmax uw Hbelow s vs (sz.le.trans zu) Ns
    have G' : RowGuard d s t lv := fun _ _ _ _ e V=>G e (V.trans lvδ)
    exact sourceRow_of_rowGuard hreg G'
      (terminal_no_incoming_interior hreg B U L T vs ((sz.trans_le zu).trans uw))

include hreg B U Xmax L T in
theorem terminal_sourceGeometry {u z p : Ω} (uw : u<wv) (vz : v<z) (zu : z≤u)
    (Hbelow : ∀ a,v<a→a≤u→InteriorFixedBelow d a wv δ)
    (P : ReachParent p z) (vp : v≤p) (Nz : ¬Step z) :
    ∃ m,m<wv ∧ SourceGeometry (o) d p z t lv m := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have zw := zu.trans_lt uw
  have dp : d≤p := T.guard_tail.low.le.trans vp
  have dz : d<z := T.guard_tail.low.trans vz
  have zt : z≤t := zw.le.trans (T.step.le.trans (T.le_l.trans B.top.bound))
  have F : FlatRoof d z := terminal_interior_flat hreg B U L T vz zw (Hbelow z vz zu) Nz
  have Rg := terminal_interior_guards hreg B U L T Xmax uw Hbelow z vz zu Nz
  have lvδ : lv<δ := (T.le_l.trans B.top.bound).trans_lt U.base.bound
  have Rg' : RowGuard d z t lv := fun _ _ _ _ e V=>Rg e (V.trans lvδ)
  have SR := sourceRow_of_rowGuard hreg Rg' (terminal_no_incoming_interior hreg B U L T vz zw)
  obtain ⟨m,Hm⟩ := bounded_reach_top (j:=z) (l:=wv)
    (fun _ R=>(T.closed_mid vz zw R).le)
  have mw : m<wv := T.closed_mid vz zw Hm.1
  obtain ⟨z',K⟩:=exists_covBy_of_noMaxOrder z
  have Rzz' : Reach z z' := (next_iff K).mpr
    (F.recurrent_of_limit dz ((U.limit.reach hreg U.lt.le).2.lower dz.le zt) Nz)
  exact ⟨m,mw,⟨P,Nz,SR,flatRoof_of_le F dp,K.lt.trans_le (Hm.2 Rzz'),
    Hm,mw.le.trans (T.step.le.trans (T.le_l.trans B.top.bound))⟩⟩

include hreg B U Xmax L T in
theorem terminal_no_age_to_child {u z p b' : Ω} (uw : u<wv) (vz : v<z) (zu : z≤u)
    (Hbelow : ∀ a,v<a→a≤u→InteriorFixedBelow d a wv δ)
    (vp : v≤p) (P : ReachParent p z) (bz : b'<z) (H : Age p b' z) : False := by
  have dp : d≤p := T.guard_tail.low.le.trans vp
  obtain ⟨a',pa',a'b,R,Lev⟩:=first_age hreg H
  have a'z := a'b.trans_lt bz
  have va' := vp.trans_lt pa'
  have Na' : ¬Step a' := by
    rintro ⟨z',K⟩
    have P' : PrefixLevel p z' := by
      rcases (K.le_of_lt pa').eq_or_lt with e|h
      · exact e ▸ PrefixLevel.base _
      obtain ⟨s',zs,sa,Ps⟩:=Lev _ h K.lt
      exact (le_antisymm (K.le_of_lt sa) zs) ▸ Ps
    exact a'z.not_ge ((P'.next K).blocks R le_rfl)
  have Pa' : ReachParent p a' := by
    refine ⟨pa',P.reach.lower pa'.le a'z.le,?_⟩
    intro c' pc' ca' T'
    obtain ⟨s',cs,sa,Ps⟩:=Lev _ pc' ca'
    have Rd : Age p c' z := E.comp (E.param T' pc') R
    exact (sa.trans a'z).not_ge (Ps.blocks Rd cs)
  obtain ⟨m,mw,SG⟩:=terminal_sourceGeometry hreg B U Xmax L T uw va' (a'z.le.trans zu) Hbelow Pa' vp Na'
  have mz : m<z := lt_of_not_ge fun zm=>P.gap a' pa' a'z ((show Reach a' m from SG.top.1).lower a'z.le zm)
  have SB : SourceRowsBefore (o) d a' t lv :=
    terminal_sourceRowsBefore hreg B U Xmax L T uw va' (a'z.le.trans zu) Hbelow
  exact skip_parent_child_no_age_le hreg U dp SG (mw.trans T.step.lt) SB Lev mz R


include hreg B U Xmax L T in
theorem terminal_interior_child_block {u z_child p l_v : Ω}
    (uw : u<wv) (vz : v<z_child) (zu : z_child≤u)
    (Hbelow : ∀ a,v<a→a≤u→InteriorFixedBelow d a wv δ)
    (vp : v≤p) (Nv : ¬Step z_child) (mw : l_v<wv)
    (Rp : RowGuard d p l_v lv)
    (SG : SourceGeometry (o) d p z_child t lv l_v) :
    BlockThrough d p z_child l_v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dp : d≤p := T.guard_tail.low.le.trans vp
  have hk_choice : ∃ k_p, (p = k_p ∨ p ⋖ k_p) ∧ k_p < z_child ∧ ¬AnyMotion (o) d k_p := by
    by_cases Mp : AnyMotion (o) d p
    · obtain ⟨k_p, Kp⟩ := exists_covBy_of_noMaxOrder p
      have kp_lt_v : k_p < z_child :=
        (le_of_not_gt (Kp.2 SG.parent.lt)).lt_of_ne fun e => Nv ⟨p, e ▸ Kp⟩
      have kp_le_t : k_p ≤ t := (kp_lt_v.trans SG.longer).le.trans SG.bound
      exact ⟨k_p, .inr Kp, kp_lt_v, QuietObstruction.safe_succ hreg U Mp Kp kp_le_t⟩
    · exact ⟨p, .inl rfl, SG.parent.lt, Mp⟩
  obtain ⟨k_p, Lkp, kp_lt_v, Nkp⟩ := hk_choice
  have pk : p ≤ k_p := Lkp.elim le_of_eq CovBy.le
  have dkp : d ≤ k_p := dp.trans pk
  have Lev : ∀ s', p < s' → s' < z_child → ∃ z, s' ≤ z ∧ z < z_child ∧ PrefixLevel p z :=
    fun s' ps sv => missing_age hreg ps sv.le
      (terminal_no_age_to_child hreg B U Xmax L T uw vz zu Hbelow vp SG.parent sv)
  have SBv : SourceRowsBefore (o) d z_child t lv :=
    terminal_sourceRowsBefore hreg B U Xmax L T uw vz zu Hbelow
  have NoAge : ∀ z, l_v < z → ¬Age p z_child z := fun z lv_z Hage =>
    skip_parent_child_no_age_le hreg U dp SG (mw.trans T.step.lt) SBv Lev lv_z Hage
  have R_p_lv : Reach p l_v := reach_trans SG.parent.reach SG.top.1
  have D_p : RootGuard (o) d p k_p l_v :=
    Rp.restrict dp R_p_lv (mw.trans T.step.lt) le_rfl Lkp Nkp
  obtain ⟨b_v, Kbv⟩ := exists_covBy_of_noMaxOrder l_v
  have hNo : ¬Age p z_child b_v := NoAge b_v Kbv.lt
  have hShape : Shape 1 (cons p (fun _ => z_child)) (cons p (fun _ => b_v)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ j₁ hij hj
      obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ j₁ = 1 := by omega
      exact SG.parent.lt
    · intro i₁ j₁ hij hj
      obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ j₁ = 1 := by omega
      exact SG.parent.lt.trans (SG.longer.trans Kbv.lt)
    · intro i₁ hi
      interval_cases i₁
      exacts [le_rfl, SG.longer.le.trans Kbv.le]
  have hTest : ∃ B_v : Finset Ω, (∀ w' ∈ B_v, w' < b_v) ∧
      ¬∃ g, Response 1 (cons p (fun _ => z_child)) (cons p (fun _ => b_v)) E E B_v g := by
    by_contra h
    push Not at h
    exact hNo (unfold_E.mpr ⟨hShape, h⟩)
  obtain ⟨B_v, hBlow, hNoResp⟩ := hTest
  have hBle : ∀ w' ∈ B_v, w' ≤ l_v := fun w' hw => Kbv.le_of_lt (hBlow w' hw)
  let G_test : Finset Ω := {o, d, p, k_p, z_child, l_v} ∪ B_v
  have YG : ∀ z ∈ G_test, z ≤ l_v := by
    intro z hz
    simp only [G_test, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    have kp_le_lv : k_p ≤ l_v := (kp_lt_v.trans SG.longer).le
    rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl) | hz
    exacts [botElem_le hreg _, dkp.trans kp_le_lv, pk.trans kp_le_lv, kp_le_lv,
      SG.longer.le, le_rfl, hBle z hz]
  refine ⟨G_test, YG, ?_⟩
  intro F Sub s' f P fd fp
  by_contra! fv
  have Q : PosCopy s' d G_test f := P.restrict Sub
  have O : o ∈ G_test := by simp [G_test]
  have dG : d ∈ G_test := by simp [G_test]
  have pG : p ∈ G_test := by simp [G_test]
  have kG : k_p ∈ G_test := by simp [G_test]
  have vG : z_child ∈ G_test := by simp [G_test]
  have lG : l_v ∈ G_test := by simp [G_test]
  have IB : B_v ⊆ G_test := Finset.subset_union_right
  have M_raise : k_p ≤ f k_p := D_p.raise Q.mono pG kG fp
  have fkp_lt_fv : f k_p < f z_child := Q.mono k_p kG z_child vG kp_lt_v
  have p_lt_fv : p < f z_child := pk.trans_lt (M_raise.trans_lt fkp_lt_fv)
  have R_fv_flv : Reach (f z_child) (f l_v) := Q.keep 0 _ _ SG.top.1 (fun _ _ => ⟨vG, lG⟩)
  have flv : f l_v < z_child := by
    by_contra! v_le_flv
    exact SG.parent.gap (f z_child) p_lt_fv fv (R_fv_flv.lower fv.le v_le_flv)
  have N_lt_v : ∀ z ∈ G_test, f z < z_child := fun z hz =>
    (YG z hz).eq_or_lt.elim (fun e => (congrArg f e).trans_lt flv)
      (fun g => (Q.mono z hz l_v lG g).trans flv)
  have fd_le_kp : f d ≤ k_p := fd.le.trans dkp
  have W : PosCopy s' k_p G_test (restoreThrough k_p f) := by
    refine ⟨restore_order Q.mono kG M_raise, fun _ _ g => if_pos g.le, ?_, ?_⟩
    · intro z hz
      rcases le_or_gt z k_p with g | g
      · exact (show restoreThrough k_p f z = z from if_pos g).trans_lt
          (g.trans_lt (M_raise.trans_lt (Q.bound _ kG)))
      · exact (show restoreThrough k_p f z = f z from if_neg g.not_ge).trans_lt (Q.bound _ hz)
    · intro m' x' y' e' m_on
      have b_mem := (m_on _ le_rfl).2
      exact D_p.keep hreg U SG.bound e' m_on Q O dG pG kG fp fd_le_kp
        (YG _ b_mem) ((N_lt_v _ b_mem).trans SG.longer).le ((YG _ b_mem).trans_lt Kbv.lt)
        (D_p.fix_below hreg U SG.bound b_v (fun _ u' => Kbv.le_of_lt u'))
  refine hNoResp ⟨restoreThrough k_p f,
    fun x₁ hx₁ y₁ hy₁ hxy => W.mono x₁ (IB hx₁) y₁ (IB hy₁) hxy,
    fun x₁ hx₁ hxp => W.fix x₁ (IB hx₁) (hxp.trans_le pk), ?_, ?_,
    fun m' u' z_child' hE inB => W.keep m' u' z_child' hE fun j₁ hj₁ => ⟨IB (inB j₁ hj₁).1, IB (inB j₁ hj₁).2⟩⟩
  · intro i₁ hi hyB
    interval_cases i₁
    · exact show restoreThrough k_p f p = p from if_pos pk
    · exact (lt_irrefl b_v (hBlow b_v hyB)).elim
  · intro x₁ hx₁
    change restoreThrough k_p f x₁ < z_child
    rcases le_or_gt x₁ k_p with g | g
    · exact (show restoreThrough k_p f x₁ = x₁ from if_pos g).trans_lt (g.trans_lt kp_lt_v)
    · exact (show restoreThrough k_p f x₁ = f x₁ from if_neg g.not_ge).trans_lt (N_lt_v x₁ (IB hx₁))


include hreg B U Xmax L T in
theorem terminal_interior_descent {u w₀ y_hi : Ω}
    (uw : u<wv) (Hbelow : ∀ a,v<a→a≤u→InteriorFixedBelow d a wv δ)
    (vw₀ : v<w₀) (w₀u : w₀≤u) (Nw₀ : ¬Step w₀) (Fw₀u : FiniteLayer w₀ u)
    (uy : u<y_hi) (yw : y_hi<wv) :
    ∀ z',v<z'→z'≤w₀→¬Step z'→Reach z' w₀→¬Reach z' y_hi→
      ∀ z_blk l_tail,u≤z_blk→z_blk<y_hi→l_tail<y_hi→BlockThrough d z' z_blk l_tail→
      ∃ p_anc z_fin l_cut,v≤p_anc ∧ p_anc≤w₀ ∧ ¬Step p_anc ∧ Reach p_anc y_hi ∧
        u≤z_fin ∧ z_fin<y_hi ∧ l_cut<y_hi ∧ BlockThrough d p_anc z_fin l_cut := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have lvδ : lv<δ := (T.le_l.trans B.top.bound).trans_lt U.base.bound
  have uwt : u≤t := uw.le.trans (T.step.le.trans (T.le_l.trans B.top.bound))
  intro z'
  induction z' using WellFoundedLT.induction with
  | ind z' ih =>
    intro vz' z'w₀ Nz' Rz'w₀ nRz' z_blk l_tail uz_blk zblk_y ltail_y T_tail
    have z'u : z'≤u := z'w₀.trans w₀u
    by_cases Cz' : ReachCofinal z' z'
    · have dz' : d<z' := T.guard_tail.low.trans vz'
      have z't : z'≤t := z'u.trans uwt
      obtain ⟨a_s,m_z,H_s,mt⟩:=Cz'.shared U dz' z't
      have R_z_m := H_s.closed hreg Cz'
      have top_z : IsGreatest {b | Reach z' b} m_z :=
        ⟨R_z_m, fun _ R=>H_s.top.2 (reach_trans H_s.to_limit R)⟩
      have my : m_z<y_hi := by
        by_contra! ym
        exact nRz' (R_z_m.lower (z'u.trans_lt uy).le ym)
      obtain ⟨w₀',Kw₀'⟩:=exists_covBy_of_noMaxOrder w₀
      have Fw₀ : FlatRoof d w₀ := terminal_interior_flat hreg B U L T vw₀
        (w₀u.trans_lt uw) (Hbelow w₀ vw₀ w₀u) Nw₀
      have dw₀ := T.guard_tail.low.trans vw₀
      have Rw₀w₀' : Reach w₀ w₀' := (next_iff Kw₀').mpr
        (Fw₀.recurrent_of_limit dw₀ ((U.limit.reach hreg U.lt.le).2.lower dw₀.le
          (w₀u.trans uwt)) Nw₀)
      have w₀m : w₀<m_z := Kw₀'.lt.trans_le (top_z.2 (reach_trans Rz'w₀ Rw₀w₀'))
      obtain ⟨b,g,bz',Rbz'⟩:=Cz' (max a_s v) (max_lt H_s.below vz')
      have ab := ((le_max_left a_s v).trans_lt g).le
      have vb := (le_max_right a_s v).trans_lt g
      have Nb := no_step_of_reach Rbz' bz'
      have Rb := terminal_interior_guards hreg B U L T Xmax uw Hbelow b vb (bz'.le.trans z'u) Nb
      have top_b : IsGreatest {c | Reach b c} m_z :=
        ⟨H_s.common b (H_s.above.trans_le ab) bz' Rbz',fun _ R=>H_s.sub ab bz'.le R⟩
      have nRby : ¬Reach b y_hi := fun R=>my.not_ge (top_b.2 R)
      have db := T.guard_tail.low.trans vb
      have hk : ∃ k_b,(b=k_b ∨ b⋖k_b) ∧ k_b≤m_z ∧ ¬AnyMotion (o) d k_b := by
        by_cases Mb : AnyMotion (o) d b
        · obtain ⟨k_b,Kb⟩:=exists_covBy_of_noMaxOrder b
          have kbz' := le_of_not_gt (Kb.2 bz')
          exact ⟨k_b,.inr Kb,kbz'.trans (z'w₀.trans w₀m.le),
            QuietObstruction.safe_succ hreg U Mb Kb (kbz'.trans z't)⟩
        exact ⟨b,.inl rfl,bz'.le.trans (z'w₀.trans w₀m.le),Mb⟩
      obtain ⟨k_b,Lkb,kbm,Nkb⟩:=hk
      have bk : b≤k_b := Lkb.elim le_of_eq CovBy.le
      have D_b : RootGuard (o) d b k_b m_z :=
        Rb.restrict db.le top_b.1 (mt.trans_lt U.base.bound) mt Lkb Nkb
      have Tb := (D_b.last_test hreg U mt kbm top_b).block (db.le.trans bk)
      rcases le_or_gt u m_z with um|mu
      · exact ih b bz' vb (bz'.le.trans z'w₀) Nb (reach_trans Rbz' Rz'w₀) nRby
          m_z m_z um my my Tb
      · have Fmu := finiteLayer_from_mid Fw₀u w₀m.le mu.le
        have Tb' : BlockThrough d b u u := (Tb.enlarge Fmu.le).finite Fmu le_rfl
        exact ih b bz' vb (bz'.le.trans z'w₀) Nb (reach_trans Rbz' Rz'w₀) nRby
          u u le_rfl uy uy Tb'
    · obtain ⟨p,vp,Np,P⟩ := terminal_parent_inside hreg B U Xmax L T vz'
        (z'u.trans_lt uw) Cz'
      obtain ⟨m,mw,SG⟩:=terminal_sourceGeometry hreg B U Xmax L T uw vz' z'u Hbelow P vp Nz'
      have my : m<y_hi := lt_of_not_ge fun ym=>nRz' ((show Reach z' m from SG.top.1).lower (z'u.trans_lt uy).le ym)
      have Rp : RowGuard d p m lv := by
        intro n x y i e V s g q R M
        rcases vp.eq_or_lt with rfl|vp
        · exact terminal_row_interior hreg B U L T e (V.trans lvδ) s g (q.trans_lt mw) M
        exact (terminal_interior_guards hreg B U L T Xmax uw Hbelow p vp (P.lt.le.trans z'u) Np)
          e (V.trans lvδ) s g (q.trans SG.bound) R M
      have T_p := terminal_interior_child_block hreg B U Xmax L T uw vz' z'u Hbelow vp Nz' mw Rp SG
      have T_new : BlockThrough d p z_blk (max l_tail m) :=
        (T_tail.enlarge (le_max_left l_tail m)).compose (T_p.enlarge (le_max_right l_tail m))
      by_cases Rpy : Reach p y_hi
      · exact ⟨p,z_blk,max l_tail m,vp,P.lt.le.trans z'w₀,Np,Rpy,
          uz_blk,zblk_y,max_lt ltail_y my,T_new⟩
      · rcases vp.eq_or_lt with rfl|vp
        · exact (Rpy ((show Reach v lv from T.greatest.1).lower
            (vz'.trans (z'u.trans_lt uy)).le (yw.le.trans T.step.le))).elim
        exact ih p P.lt vp (P.lt.le.trans z'w₀) Np (reach_trans P.reach Rz'w₀) Rpy
          z_blk (max l_tail m) uz_blk zblk_y (max_lt ltail_y my) T_new


include hreg B U Xmax L T in
/-- Interior movement is impossible: at its least source all earlier
interior roots have their full guards, and the block descent reaches
the nearest reaching ancestor without crossing the exceptional roof. -/
theorem terminal_no_interior_move {n i : ℕ} {x y : ℕ→Ω}
    (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (vx : v≤x i) (yw : y i<wv) : x i=y i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra ne
  have m := (e.shape.le i s.le).lt_of_ne ne
  have vx' : v<x i := vx.lt_of_ne fun eq=>ne
    ((terminal_row_interior hreg B U L T e V s (vx.trans m.le) yw Md).2 i s.le eq.ge)
  let Bad : Set Ω := {u | v<u ∧ ∃ (n i : ℕ) (x y : ℕ→Ω), E n x y ∧ y n<δ ∧ i<n ∧
    Marked (Response n x y E E) (y n) d d ∧ x i=u ∧ u<y i ∧ y i<wv}
  obtain ⟨u,⟨vu,n',i',x',y',e',V',s',Md',xi',uy,yw'⟩,min⟩ :=
    (@wellFounded_lt Ω _ _).has_min Bad ⟨x i,vx',n,i,x,y,e,V,s,Md,rfl,m,yw⟩
  have uw := uy.trans yw'
  have Hbelow : ∀ z,v<z→z≤u→InteriorFixedBelow d z wv δ := by
    intro z vz zu a b x'' y'' ee VV zn MM ss dx xz wy
    rcases lt_trichotomy (x'' b) v with xv|xv|vx
    · exact (T.fixed_below v T.above_j.le le_rfl) ee VV (vz.le.trans zn) MM ss dx xv
    · exact (terminal_row_interior hreg B U L T ee VV ss
        (xv.ge.trans (ee.shape.le _ ss.le)) wy MM).2 _ ss.le xv.le
    exact (ee.shape.le _ ss.le).eq_or_lt.resolve_right fun move=>
      min _ ⟨vx,a,b,x'',y'',ee,VV,ss,MM,rfl,move,wy⟩ (xz.trans_le zu)
  have vx' : v≤x' i' := xi'.symm ▸ vu.le
  have xl : x' i'≤lv := xi'.symm ▸ (uw.le.trans T.step.le)
  obtain ⟨_,Fix⟩:=terminal_fixThrough_inside hreg B U L T e' V' s' Md' vx' xl (xi'.trans_lt uy)
  obtain ⟨w₀,w₀u,Nw₀,Fw₀u⟩:=exists_nonstep_base_of_finiteLayer u
  have vw₀ : v≤w₀ := by
    by_contra! w₀v
    exact not_step_of_reachCofinal T.cofinal (step_of_finiteLayer_lt
      (finiteLayer_of_le Fw₀u w₀v.le vu.le) w₀v)
  rcases vw₀.eq_or_lt with rfl|vw₀
  · have Z := (terminal_row_interior hreg B U L T e' V' s' (vu.le.trans uy.le) yw' Md').1
    exact (xi'.trans_lt uy).ne (marked_finite e' Z s'.le (xi'.symm ▸ Fw₀u))
  have Rw₀ := terminal_interior_guards hreg B U L T Xmax uw Hbelow w₀ vw₀ w₀u Nw₀
  have y't : y' i'≤t := yw'.le.trans (T.step.le.trans (T.le_l.trans B.top.bound))
  have nRw₀ : ¬Reach w₀ (y' i') := by
    intro R
    have Z := (Rw₀ e' V' s' (w₀u.trans uy.le) y't R Md').1
    exact (xi'.trans_lt uy).ne (marked_finite e' Z s'.le (xi'.symm ▸ Fw₀u))
  have T_init : BlockThrough d w₀ u u :=
    ((blockThrough_refl d w₀).enlarge Fw₀u.le).finite Fw₀u le_rfl
  obtain ⟨p_anc,z_fin,l_cut,vp,pw₀,Np,Rpy,uz_fin,zfin_y,lcut_y,T_blk⟩ :=
    terminal_interior_descent hreg B U Xmax L T uw Hbelow vw₀ w₀u Nw₀ Fw₀u uy yw'
      w₀ vw₀ le_rfl Nw₀ (reach_refl w₀) nRw₀ u u le_rfl uy uy T_init
  have Mp : Marked (Response n' x' y' E E) (y' n') p_anc p_anc := by
    rcases vp.eq_or_lt with rfl|vp
    · exact (terminal_row_interior hreg B U L T e' V' s' (vu.le.trans uy.le) yw' Md').1
    exact ((terminal_interior_guards hreg B U L T Xmax uw Hbelow p_anc vp (pw₀.trans w₀u) Np)
      e' V' s' (pw₀.trans (w₀u.trans uy.le)) y't Rpy Md').1
  obtain ⟨A,LA,WA⟩:=T_blk
  obtain ⟨P,LP,WP⟩:=Mp
  have du := T.guard_tail.low.trans vu
  have yyn := e'.shape.right _ _ s' le_rfl
  let G : Finset Ω := {d,p_anc,z_fin,y' i'} ∪ (A∪P)
  obtain ⟨f,Resp,X⟩:=Fix G (by
    intro z hz
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl|rfl|rfl)|hz|hz
    exacts [du.trans (uy.trans yyn),(pw₀.trans w₀u).trans_lt (uy.trans yyn),
      zfin_y.trans yyn,yyn,(LA z hz).trans_lt (lcut_y.trans yyn),LP z hz])
  have fd : f d=d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x' n') d G f := ⟨Resp.mono,fun _ hz g=>X _ hz g.le,Resp.bound,Resp.keep⟩
  have fp := WP _ _ Resp (fun _ hz=>by simp [G,hz])
  have fz := WA G (fun _ hz=>by simp [G,hz]) _ _ PC fd fp
  have yG : y' i'∈G := by simp [G]
  exact (uz_fin.trans fz).not_gt ((Resp.mono _ (by simp [G]) _ yG zfin_y).trans_eq
    ((Resp.pin _ s'.le yG).trans xi'))


include hreg B U Xmax L T in
theorem terminal_component_immediate :
    ImmediateBetween (o) d j lv := by
  intro p' w' h' jp' Mp' _ Mot_o hlt
  have dp' : d<p' := Mp'.choose_spec.1
  have jh : j≤h' := jp'.trans (Mot_o.1.trans Mot_o.hi).le
  have ht : h'≤t := hlt.le.trans (T.le_l.trans B.top.bound)
  have V : h'<δ := ht.trans_lt U.base.bound
  have wt : w'≤t := Mot_o.hi.le.trans ht
  by_cases Md : Marked (Response 2 (triple (o) p' h') (triple (o) w' h') E E) h' d d
  · exfalso
    rcases lt_or_ge p' v with pv|vp
    · rcases le_or_gt v h' with vh|hv
      · exact Mot_o.1.ne ((T.fixed_below v T.above_j.le le_rfl) Mot_o.2 V vh Md
          (i:=1) (by decide) dp'.le pv)
      exact Mot_o.1.ne ((T.fixed_below h' jh hv.le) Mot_o.2 V le_rfl Md
        (i:=1) (by decide) dp'.le (Mot_o.1.trans Mot_o.hi))
    have ww : w'<wv := Mot_o.hi.trans_le (T.step.le_of_lt hlt)
    exact Mot_o.1.ne (terminal_no_interior_move hreg B U Xmax L T Mot_o.2 V
      (i:=1) (by decide) Md vp ww)
  exact U.immediate hreg (QuietObstruction.exceptional hreg U Mot_o.2 V
    (by decide : 1<2) (dp'.trans Mot_o.1).le wt Md).motion

include hreg B U Xmax L T in
theorem terminal_component_fixed_above {l_next : Ω} (K : lv⋖l_next) :
    FixedBelow d l_next δ := by
  intro n i x y e V yn Md s dx xl
  have xl' : x i≤lv := K.le_of_lt xl
  have far : lv<y n := K.lt.trans_le yn
  rcases lt_or_ge (x i) v with xv|vx
  · exact (T.fixed_below v T.above_j.le le_rfl) e V
      ((T.lt_w.trans T.step.lt).le.trans far.le) Md s dx xv
  rcases lt_trichotomy (y i) wv with yw|yw|wy
  · exact terminal_no_interior_move hreg B U Xmax L T e V s Md vx yw
  · exact terminal_boundary_fixed_unconditional hreg B U L T e V far s Md dx (.inl yw)
  rcases le_or_gt (y i) lv with yl|ly
  · have eq : y i=lv := yl.eq_of_not_lt fun h=>T.step.2 wy h
    exact terminal_boundary_fixed_unconditional hreg B U L T e V far s Md dx (.inr eq)
  exact (terminal_no_crossing hreg B U L T Xmax e V s Md vx xl' ly).elim


#print axioms terminal_parent_inside
#print axioms terminal_sourceRowsBefore
#print axioms terminal_sourceGeometry
#print axioms terminal_no_age_to_child
#print axioms terminal_interior_child_block
#print axioms terminal_interior_descent
#print axioms terminal_no_interior_move
#print axioms terminal_component_immediate
#print axioms terminal_component_fixed_above

end LogicUnity.CrossRepo.DotEClosurePacketTerminal
#print axioms LogicUnity.CrossRepo.DotEClosurePacketGeometry.PacketRoofBand.cover
#print axioms LogicUnity.CrossRepo.DotEClosurePacketGeometry.PacketRoofBand.cover_next
#print axioms LogicUnity.CrossRepo.DotEClosurePacketGeometry.PacketRoofBand.stop
#print axioms LogicUnity.CrossRepo.DotEClosurePacketGeometry.PacketNestedRoof.fixed
#print axioms LogicUnity.CrossRepo.DotEClosurePacketGeometry.PacketNestedRoof.through
