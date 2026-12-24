import LogicUnity.CrossRepo.DotEClosureTerminalSweepLimit

namespace LogicUnity.CrossRepo.DotEClosureTerminalSweep
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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

def GlobalGap (d t δ z : Ω) :=
  NoStrictPin z ∧ (¬Step z→RowGuard d z t δ) ∧
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ→Ω⦄, E n x y → y n<δ →
    Marked (Response n x y E E) (y n) d d → i<n → x i=z → x i=y i

/-- Strong form records global fixedness at individual gap sources;
earlier closed pieces contribute only their high fixedness. -/
def SweptPrefix (d t δ j u : Ω) :=
  ∀ z,j≤z→z<u→
    (∃ p c,p≤z ∧ z≤c ∧ c<u ∧ ClosedSealed d t δ p c) ∨ GlobalGap d t δ z

theorem SweptPrefix.ready (H : SweptPrefix d t δ j u) : ReadyBelow d t δ j u := by
  intro z jz zu
  rcases H z jz zu with C|⟨N,G,F⟩
  · exact .inl C
  exact .inr ⟨N,G,fun _ _ _ _ e V _ M s eq=>F e V M s eq⟩

/-- An arbitrary limit of swept prefixes is swept, with no finite
bound on the number of pieces or exceptions. -/
theorem swept_union
    (H : ∀ z,z<u→∃ u',z<u' ∧ u'<u ∧ SweptPrefix d t δ j u') :
    SweptPrefix d t δ j u := by
  intro z jz zu
  obtain ⟨u',z',lt,H'⟩:=H z zu
  rcases H' z jz z' with ⟨p',c',pz,zc,cu,S⟩|G
  · exact .inl ⟨p',c',pz,zc,cu.trans lt,S⟩
  exact .inr G

/-- Extension through one individual gap point. -/
theorem swept_extend_gap {u' : Ω} (H : SweptPrefix d t δ j u)
    (K : u⋖u') (G : GlobalGap d t δ u) : SweptPrefix d t δ j u' := by
  intro z jz zu'
  rcases (K.le_of_lt zu').eq_or_lt with rfl|zu
  · exact .inr G
  rcases H z jz zu with ⟨p',c',pz,zc,cu,S⟩|G'
  · exact .inl ⟨p',c',pz,zc,cu.trans K.lt,S⟩
  exact .inr G'

/-- Extension through an entire sealed component, without enumerating
or otherwise bounding its interior points. -/
theorem swept_extend_piece {u' m : Ω} (H : SweptPrefix d t δ j u)
    (K : m⋖u') (S : ClosedSealed d t δ u m) : SweptPrefix d t δ j u' := by
  intro z jz zu'
  rcases lt_or_ge z u with zu|uz
  · rcases H z jz zu with ⟨p',c',pz,zc,cu,S'⟩|G
    · exact .inl ⟨p',c',pz,zc,cu.trans_le ((reach_le S.top.1).trans K.le),S'⟩
    exact .inr G
  exact .inl ⟨u,m,uz,K.le_of_lt zu',K.lt,S⟩

/-- At a new cut, all preceding inputs are fixed in rows reaching
that cut. The statement makes no claim about the old low roofs. -/
theorem swept_fixed_at_cut (ju : j≤u) (Fj : FixedBelow d j δ)
    (H : SweptPrefix d t δ j u) : FixedBelow d u δ := by
  intro n i x y e V un M s dx xu
  rcases lt_or_ge (x i) j with xj|jx
  · exact Fj e V (ju.trans un) M s dx xj
  rcases H _ jx xu with ⟨p',c',px,xc,cu,C⟩|⟨_,_,G⟩
  · exact C.fixedAbove e V (cu.trans_le un) M s px xc
  exact G e V M s rfl

variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
variable (U : QuietObstruction q d t δ)
variable (L : LayerEnd c j)
variable (Xmax : MaxCofinalCover (botElem hreg) d r t δ)
include hreg B U L Xmax

/-- The first absorbed component establishes the starting sweep. -/
theorem first_swept_prefix (T : TerminalCofinalPin d j l t δ v wv lv)
    {u' : Ω} (K : lv⋖u') : SweptPrefix d t δ j u' := by
  have Closed : ClosedSealed d t δ v lv := by
    refine ⟨first_component_closed_immediate hreg B U L T Xmax,?_⟩
    intro n i x y e V far M s vx xl
    have F := terminal_component_fixed_above hreg B U Xmax L T K
    exact F e V (le_of_not_gt (K.2 far)) M s (T.guard_tail.low.le.trans vx) (xl.trans_lt K.lt)
  intro z jz zu'
  rcases lt_or_ge z v with zv|vz
  · right
    refine ⟨fun w h zw Q=>before_terminal_no_pin hreg B U L T jz zv zw Q, ?_, ?_⟩
    · intro Nz
      have zl : z≤l := zv.le.trans ((T.lt_w.trans T.step.lt).le.trans T.le_l)
      have NT : ¬∃ a w' l',a≤z ∧ TerminalCofinalPin d j l t δ a w' l' := by
        rintro ⟨a,w',l',az,T'⟩
        exact before_terminal_no_pin hreg B U L T T'.above_j.le (az.trans_lt zv) T'.lt_w T'.pin
      exact rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L zl NT
        (fun a ja az=>T.fixed_below a ja (az.trans zv.le)) z jz le_rfl Nz
    intro n i x y e V M s eq
    have dx : d≤x i := (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans
      (L.lt.trans_le jz)))).le.trans_eq eq.symm
    have xn : x i<y n := (e.shape.le _ s.le).trans_lt (e.shape.right _ _ s le_rfl)
    rcases le_or_gt v (y n) with vn|nv
    · exact (T.fixed_below v T.above_j.le le_rfl) e V vn M s dx (eq.trans_lt zv)
    exact (T.fixed_below (y n) (jz.trans (eq.symm.trans_le xn.le)) nv.le) e V le_rfl M s dx xn
  exact .inl ⟨v,lv,vz,K.le_of_lt zu',K.lt,Closed⟩

/-- The next uncovered nonstep root has its full guard if it has
no strict pin. This includes a cofinal limit of already sealed pieces. -/
theorem swept_guard_if_no_pin {u : Ω} (ju : j<u) (ul : u≤l)
    (Fj : FixedBelow d j δ) (H : SweptPrefix d t δ j u)
    (Nu : ¬Step u) (NP : NoStrictPin u) : RowGuard d u t δ := by
  have ut := ul.trans B.top.bound
  by_cases C : ReachCofinal u u
  · intro n x y i e V s uy yt R M
    rcases swept_cofinal_row hreg B U L ju ut H.ready C e V s uy yt R M with A|⟨K,uy',Q⟩
    · exact A
    exact (NP _ _ uy' Q).elim
  obtain ⟨p,loc,Np,P⟩:=reachParent_in_band hreg B U Xmax L ju.le ul C
  have dp : d≤p := by
    rcases loc with rfl|⟨jp,pu⟩
    · exact B.below.low.le
    exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have Rp : RowGuard d p t δ := by
    rcases loc with rfl|⟨jp,pu⟩
    · exact B.guard hreg
    rcases H p jp pu with ⟨a,m,ap,pm,mu,S⟩|⟨_,G,_⟩
    · have Rap : Reach a p := (show Reach a m from S.top.1).lower ap pm
      exact (mu.not_ge (S.top.2 (reach_trans Rap P.reach))).elim
    exact G Np
  exact (swept_fixed_at_cut ju.le Fj H).row P Rp dp

/-- Uniform old-pin exclusion forces FixThrough d for the next
moving input after arbitrarily many earlier sealed components. -/
theorem swept_fixThrough {u : Ω} (ju : j<u) (ul : u≤l)
    (H : SweptPrefix d t δ j u) {n i : ℕ} {x y : ℕ→Ω}
    (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (xi : x i=u) (m : x i<y i) : y i≤l ∧ FixThrough d n x y := by
  classical
  have du : d<u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  have dx : d<x i := xi.symm ▸ du
  have uy : u<y i := xi ▸ m
  have yn := e.shape.right _ _ s le_rfl
  have Yt : y i≤t := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx.le)
    (xi.le.trans (ul.trans B.top.bound))
  have Z : FixThrough d n x y := by
    by_contra N
    obtain ⟨A,Al,HA⟩:=swept_spine_stop hreg B U L ju H.ready
    let G : Finset Ω := {d,y i}∪A
    obtain ⟨f,_,PC,df,_,R,fy⟩:=rising_replies hreg U e V s (dx.trans m) Yt Md N G (by
      intro z hz
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with (rfl|rfl)|hz
      exacts [du.trans (uy.trans yn),yn,(Al _ hz).trans (uy.trans yn)])
    have dG : d∈G := by simp [G]
    have yG : y i∈G := by simp [G]
    have fd : f d<u := (PC.mono _ dG _ yG (du.trans uy)).trans_eq (fy.trans xi)
    have low (z : Ω) (hz : z∈A) : f z<u :=
      (PC.mono _ (by simp [G,hz]) _ yG ((Al _ hz).trans uy)).trans_eq (fy.trans xi)
    exact df.not_ge (HA (by intro z hz; simp [G,hz]) PC low fd (xi ▸ R))
  exact ⟨(B.level hreg U).blocks (age_motion (Z.relative_motion e s dx m)) (xi.le.trans ul),Z⟩

#print axioms SweptPrefix.ready
#print axioms swept_union
#print axioms swept_extend_gap
#print axioms swept_extend_piece
#print axioms swept_fixed_at_cut
#print axioms first_swept_prefix
#print axioms swept_guard_if_no_pin
#print axioms swept_fixThrough
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
