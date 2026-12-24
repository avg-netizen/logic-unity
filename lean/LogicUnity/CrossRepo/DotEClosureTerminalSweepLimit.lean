import LogicUnity.CrossRepo.DotEClosureTerminalSweepBase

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
variable {a b c d p q r t w k l v j δ wv lv : Ω}

def NoStrictPin (z : Ω) := ∀ w h,z<w→¬DirectPin z w h

structure ClosedSealed (d t δ p c : Ω) : Prop extends ClosedImmediate d t δ p c where
  fixedAbove : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ→Ω⦄, E n x y → y n<δ → c<y n →
    Marked (Response n x y E E) (y n) d d → i<n → p≤x i → x i≤c → x i=y i

/-- A previously swept prefix: closed pieces below the new cut or
pin-free individual roots with guards and high fixedness. There is
no assumption of a last piece or bound on multiplicities. -/
def ReadyBelow (d t δ j u : Ω) :=
  ∀ z,j≤z→z<u→
    (∃ p c,p≤z ∧ z≤c ∧ c<u ∧ ClosedSealed d t δ p c) ∨
    (NoStrictPin z ∧ (¬Step z→RowGuard d z t δ) ∧
      ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ→Ω⦄, E n x y → y n<δ → u≤y n →
      Marked (Response n x y E E) (y n) d d → i<n → x i=z → x i=y i)

variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
variable (U : QuietObstruction q d t δ)
variable (L : LayerEnd c j)
include hreg B U L

/-- One finite set works on all sealed and pin-free prior roots.
The old base pin excludes the pin-free case. -/
theorem swept_base_exclusion :
    ∃ A : Finset Ω,(∀ z∈A,z≤c) ∧
      ∀ ⦃F s b f⦄, A⊆F→PosCopy s b F f→
        (ImmediateCovered d t δ (f d) ∨ NoStrictPin (f d))→False := by
  classical
  obtain ⟨A,Al,HA⟩:=covered_base_exclusion hreg B U
  obtain ⟨p_base,pc,Q⟩:=B.roof.base_pin hreg U
  have da : d<a := B.below.low.trans B.roof.above
  have rc : r<c := B.roof.above.trans B.roof.roof_lt
  let G : Finset Ω := A∪{d,a,p_base}
  refine ⟨G,?_,?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact (Al _ h).le.trans rc.le
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    exacts [(B.below.low.trans rc).le,B.roof.roof_lt.le,pc]
  intro F s b f I P H
  rcases H with IC|NP
  · exact HA (Finset.subset_union_left.trans I) P IC
  exact NP _ _ (P.mono _ (I (by simp [G])) _ (I (by simp [G])) da)
    (Q.map P (I (by simp [G])) (I (by simp [G])) (I (by simp [G])))

variable {u : Ω}

/-- A genuine limit spine stop: the witness does not increase with
the number or ordinal arrangement of prior sealed components. -/
theorem swept_spine_stop (ju : j<u) (H : ReadyBelow d t δ j u) : SpineStop d u := by
  classical
  obtain ⟨A,Al,HA⟩:=swept_base_exclusion hreg B U L
  obtain ⟨p_base,pc,Q⟩:=B.roof.base_pin hreg U
  have cu : c<u := L.lt.trans ju
  have ru : r<u := B.roof.above.trans (B.roof.roof_lt.trans cu)
  have da : d<a := B.below.low.trans B.roof.above
  let G : Finset Ω := A∪{d,a,p_base}
  refine ⟨G,?_,?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact (Al _ h).trans_lt cu
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    exacts [B.below.low.trans ru,B.roof.roof_lt.trans cu,pc.trans_lt cu]
  intro F s b f I P low fd R
  by_contra! df
  have Cof := (Q.map P (I (by simp [G])) (I (by simp [G])) (I (by simp [G]))).cofinal
    (P.mono _ (I (by simp [G])) _ (I (by simp [G])) da)
  have rfd : r<f d := (B.below.source_above ru.le df R).lt_of_ne
    (fun e=>B.below.no_cofinal (e.symm ▸ Cof))
  have cfd : c<f d := by
    by_contra! fdc
    have S := B.roof.local_seal hreg U B.below.low
    exact cu.not_ge (S.test.isolates S.low S.reach rfd fdc R)
  have jfd : j≤f d := by
    by_contra! fdj
    have Ffd := (L.all _ fdj).resolve_left cfd.not_gt
    exact not_step_of_reachCofinal Cof (step_of_finiteLayer_lt Ffd cfd)
  apply HA (Finset.subset_union_left.trans I) P
  rcases H _ jfd fd with ⟨p',c',pf,fc,_,C⟩|⟨NP,_,_⟩
  · exact .inl ⟨p',c',pf,fc,C.toClosedImmediate⟩
  exact .inr NP

/-- Every cofinal reaching predecessor of a new limit lies outside
the earlier closed pieces. Those individual roots supply the guard
tail even at an arbitrary accumulation of pieces. -/
theorem swept_guard_tail (ju : j<u) (ut : u≤t) (H : ReadyBelow d t δ j u)
    (C : ReachCofinal u u) : GuardTail d u t δ := by
  have du : d<u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  refine ⟨du,ut,fun z zu=>?_⟩
  obtain ⟨b,g,bu,R⟩:=C (max j z) (max_lt ju zu)
  have jb := (le_max_left j z).trans_lt g
  have zb := (le_max_right j z).trans_lt g
  rcases H b jb.le bu with ⟨p',c',pb,bc,cu,S⟩|⟨_,G,_⟩
  · have Rpb : Reach p' b := (show Reach p' c' from S.top.1).lower pb bc
    exact (cu.not_ge (S.top.2 (reach_trans Rpb R))).elim
  exact ⟨b,zb,bu,R,G (no_step_of_reach R bu)⟩

/-- A limit after arbitrarily many absorbed pieces has the same
moving-coordinate classification as the first cofinal root, but any
immediate pin exception is admitted. In particular no long pin can
originate here. -/
theorem swept_cofinal_row (ju : j<u) (ut : u≤t) (H : ReadyBelow d t δ j u)
    (C : ReachCofinal u u) {n i : ℕ} {x y : ℕ→Ω}
    (e : E n x y) (V : y n<δ) (s : i<n) (uy : u≤y i) (yt : y i≤t)
    (R : Reach u (y i)) (M : Marked (Response n x y E E) (y n) d d) :
    (Marked (Response n x y E E) (y n) u u ∧ ∀ m≤n,x m≤u→x m=y m) ∨
      y i⋖y n ∧ u<y i ∧ DirectPin u (y i) (y n) := by
  have D := swept_guard_tail hreg B U L ju ut H C
  rcases D.dichotomy hreg U (swept_spine_stop hreg B U L ju H) e V s uy yt R M with Z|⟨K,N⟩
  · refine .inl ⟨Z,fun m hm xm=>?_⟩
    rcases xm.lt_or_eq with l|l
    · exact D.before e V s uy yt R M hm l
    exact marked_finite e Z hm (l.symm ▸ FiniteLayer.base u)
  exact .inr ⟨K,N.1,guardTail_pin_unconditional hreg U D N K yt R⟩

/-- No long native pin can originate at the next covered-prefix limit,
regardless of whether the immediate strict targets below its
greatest reach have an accumulation. -/
theorem swept_no_long_pin (ju : j<u) (ut : u≤t) (H : ReadyBelow d t δ j u)
    {z h : Ω} (uz : u<z) (zt : z≤t) (V : h<δ) (Q : DirectPin u z h) :
    z⋖h := by
  have C := Q.cofinal uz
  have du := (swept_guard_tail hreg B U L ju ut H C).low
  have Mot := Q.motion du uz
  have M := QuietObstruction.anchored hreg U le_rfl Mot V zt
  rcases swept_cofinal_row hreg B U L ju ut H C Mot.2 V (i:=1)
    (by decide) uz.le zt Q.reach M with A|⟨K,_,_⟩
  · exact (uz.ne (A.2 1 (by decide) le_rfl)).elim
  exact K

#print axioms swept_base_exclusion
#print axioms swept_spine_stop
#print axioms swept_guard_tail
#print axioms swept_cofinal_row
#print axioms swept_no_long_pin
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
