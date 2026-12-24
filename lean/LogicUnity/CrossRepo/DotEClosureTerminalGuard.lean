import LogicUnity.CrossRepo.JointPinsClosureTerminalPin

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
variable {a b c d p q r t w k l v j δ wv lv s z : Ω}
variable {F : Finset Ω} {f : Ω→Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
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
end LogicUnity.CrossRepo.DotEClosureTerminalGuard
