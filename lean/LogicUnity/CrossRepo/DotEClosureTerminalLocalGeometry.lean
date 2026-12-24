import LogicUnity.CrossRepo.DotEClosureTerminalSeal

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
open LogicUnity.CrossRepo.GeminiEClosureHorizon
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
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
  have C : CofinalCover (botElem hreg) d j :=
    cofinalCover_of_noCofinal_below hreg B U L (fun _ jz zj => (jz.not_gt zj).elim)
  obtain ⟨b_pin,br,Pin⟩:=B.pin
  have dlv : d<lv := T.guard_tail.low.trans (T.lt_w.trans T.step.lt)
  have blv : b_pin<lv := br.trans (B.roof.above.trans
    (B.roof.roof_lt.trans (L.lt.trans (T.above_j.trans (T.lt_w.trans T.step.lt)))))
  have R : Reach d lv := (U.limit.reach hreg U.lt.le).2.lower dlv.le (T.le_l.trans B.top.bound)
  obtain ⟨A,Al,HA⟩:=C.exclude hreg Pin blv R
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
end LogicUnity.CrossRepo.DotEClosureTerminalGuard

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
open LogicUnity.CrossRepo.GeminiEClosureHorizon
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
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
end LogicUnity.CrossRepo.DotEClosureTerminalGuard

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
open LogicUnity.CrossRepo.GeminiEClosureHorizon
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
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
theorem terminal_interior_guards (Xmax : MaxCofinalCover (botElem hreg) d r t δ)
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
end LogicUnity.CrossRepo.DotEClosureTerminalGuard
