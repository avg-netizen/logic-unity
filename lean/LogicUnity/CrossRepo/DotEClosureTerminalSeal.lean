import LogicUnity.CrossRepo.DotEClosureTerminalBand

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
end LogicUnity.CrossRepo.DotEClosureTerminalGuard
