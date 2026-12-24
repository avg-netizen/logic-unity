import LogicUnity.CrossRepo.DotEClosureTerminalSweepPocket

namespace LogicUnity.CrossRepo.DotEClosureTerminalSweep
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
open LogicUnity.CrossRepo.DotEClosureTerminalGuard
open LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch
open LogicUnity.CrossRepo.GeminiEClosureHorizon
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv u : Ω}

open JointPinsClosureLimitHorizon
variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
variable (U : QuietObstruction q d t δ) (L : LayerEnd c j)
include hreg B U L

variable {cap : Ω}

/-- Reflection through the reached endpoint itself covers the entire
horizon, not just the part before the unique pin target. Any
nonimmediate motion with roof strictly below that endpoint is
excluded by the prior swept prefix. -/
theorem horizon_low_motion_immediate (ju : j<u) (H : SweptPrefix d t δ j u)
    (R_u : Reach u cap) {s z h : Ω} (us : u≤s)
    (hc : h<cap) (ct : cap≤t) (N : Motion (botElem hreg) h s z) : z⋖h := by
  classical
  by_contra nK
  obtain ⟨k,zk,kh⟩ : ∃ k,z<k∧k<h := by
    by_contra! X
    exact nK ⟨N.hi,fun _ g=>(X _ g).not_gt⟩
  have dj : d<j := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans L.lt))
  have ou : botElem hreg<u := (botElem_le hreg _).trans_lt (dj.trans ju)
  have uc : u<cap := us.trans_lt (N.1.trans (N.hi.trans hc))
  let F : Finset Ω := {botElem hreg,d,j,s,z,k,h}
  obtain ⟨f,P⟩:=R_u.respond F (by
    intro x hx
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [ou.trans uc,(dj.trans ju).trans uc,ju.trans uc,
      N.1.trans (N.hi.trans hc),N.hi.trans hc,kh.trans hc,hc])
  let C : PosCopy u u F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have fo : f (botElem hreg)=botElem hreg := P.fix _ (by simp [F]) ou
  have fj : f j=j := P.fix _ (by simp [F]) ju
  have fsj : j<f s := fj.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) (ju.trans_le us))
  have fsu : f s<u := P.bound _ (by simp [F])
  have ht : f h≤t := (P.bound _ (by simp [F])).le.trans (uc.le.trans ct)
  have N' : Motion (botElem hreg) (f h) (f s) (f z) :=
    fo ▸ N.map C (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
  have K := swept_motion_under_prefix hreg B U L H (dj.trans fsj) fsj.le fsu ht N'
  exact K.2 (P.mono _ (by simp [F]) _ (by simp [F]) zk)
    (P.mono _ (by simp [F]) _ (by simp [F]) kh)

theorem horizon_low_param_immediate (ju : j<u) (H : SweptPrefix d t δ j u)
    (R_u : Reach u cap) {s z h : Ω} (us : u≤s)
    (hc : h<cap) (ct : cap≤t) (N : Motion d h s z) : z⋖h :=
  horizon_low_motion_immediate hreg B U L ju H R_u us hc ct
    ⟨N.1,E_lower_param (botElem_le hreg d) N.2⟩

theorem horizon_immediateBetween (ju : j<u) (H : SweptPrefix d t δ j u)
    (R_u : Reach u cap) (ct : cap≤t) : ImmediateBetween (botElem hreg) d u cap := by
  intro s z h us _ _ N hc
  exact horizon_low_motion_immediate hreg B U L ju H R_u us hc ct N

theorem horizon_fixThrough (ju : j<u) (H : SweptPrefix d t δ j u)
    (R_u : Reach u cap) (wl : cap≤l)
    {n i : ℕ} {x y : ℕ→Ω}
    (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u≤x i) (xw : x i≤cap) (m : x i<y i) :
    y i≤l ∧ FixThrough d n x y := by
  classical
  have rc : r<c := B.roof.above.trans B.roof.roof_lt
  have cx : c<x i := L.lt.trans (ju.trans_le ux)
  have rx : r<x i := rc.trans cx
  have dx : d<x i := B.below.low.trans rx
  have xn : x i<y n := m.trans (e.shape.right _ _ s le_rfl)
  have Yt : y i≤t := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx.le)
    (xw.trans (wl.trans B.top.bound))
  have Z : FixThrough d n x y := by
    by_contra N
    obtain ⟨p_base, pc, Q_base⟩ := B.roof.base_pin hreg U
    obtain ⟨b_pin, br, a₁, p₁, w₁, k₁, da₁, _, _, a₁w₁, w₁k₁, k₁b, H_pin, _⟩ := B.pin
    have da : d < a := B.below.low.trans B.roof.above
    have w₁b : w₁ < b_pin := w₁k₁.trans k₁b
    have a₁b : a₁ < b_pin := a₁w₁.trans w₁b
    let F : Finset Ω := {d, a, p_base, a₁, w₁, k₁, b_pin, y i}
    obtain ⟨f, _, PC, df, _, R_fd_x, fyi⟩ :=
      rising_replies hreg U e V s (dx.trans m) Yt Md N F (by
        intro z hz
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [dx.trans xn, (B.roof.roof_lt.trans cx).trans xn, (pc.trans_lt cx).trans xn,
          ((a₁b.trans br).trans rx).trans xn, ((w₁b.trans br).trans rx).trans xn,
          ((k₁b.trans br).trans rx).trans xn,(br.trans rx).trans xn, e.shape.right _ _ s le_rfl])
    have dF : d ∈ F := by simp [F]
    have aF : a ∈ F := by simp [F]
    have pF : p_base ∈ F := by simp [F]
    have a₁F : a₁ ∈ F := by simp [F]
    have w₁F : w₁ ∈ F := by simp [F]
    have k₁F : k₁ ∈ F := by simp [F]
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
    have Mot_d := H'.motion (df.trans fa₁) fa₁_fw₁
    have fbw := fb_lt_x.trans_le xw
    have fbt := fbw.le.trans (wl.trans B.top.bound)
    have K : f w₁⋖f b_pin := by
      rcases lt_or_ge (f a₁) u with fu|uf
      · have VV := fbt.trans_lt U.base.bound
        have MM := QuietObstruction.anchored hreg U le_rfl Mot_d VV (Mot_d.hi.le.trans fbt)
        exact swept_marked_immediate hreg B U L H Mot_d.2 VV MM (i:=1)
          (by decide) (j_le_fd.trans fa₁.le) fu fa₁_fw₁
      exact horizon_low_param_immediate hreg B U L ju H R_u uf fbw (wl.trans B.top.bound) Mot_d
    exact K.2 (PC.mono _ w₁F _ k₁F w₁k₁) (PC.mono _ k₁F _ bF k₁b)
  exact ⟨(B.level hreg U).blocks (age_motion (Z.relative_motion e s dx m)) (xw.trans wl),Z⟩


/-- All marked motions strictly under the entire reached horizon
are immediate. The proof is independent of the number, location,
or existence of pins inside it. -/
theorem horizon_marked_immediate (ju : j<u) (H : SweptPrefix d t δ j u)
    (R_u : Reach u cap) (cl : cap≤l)
    {n i : ℕ} {x y : ℕ→Ω} (e : E n x y) (V : y n<cap) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u≤x i) (m : x i<y i) : y i⋖y n := by
  have V' := V.trans ((cl.trans B.top.bound).trans_lt U.base.bound)
  have xc := (m.trans (e.shape.right _ _ s le_rfl)).le.trans V.le
  obtain ⟨_,Z⟩:=horizon_fixThrough hreg B U L ju H R_u cl e V' s Md ux xc m
  have dx : d<x i := (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans
    (L.lt.trans ju)))).trans_le ux
  exact horizon_low_param_immediate hreg B U L ju H R_u ux V (cl.trans B.top.bound)
    (Z.relative_motion e s dx m)

#print axioms horizon_low_motion_immediate
#print axioms horizon_low_param_immediate
#print axioms horizon_immediateBetween
#print axioms horizon_fixThrough
#print axioms horizon_marked_immediate
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
