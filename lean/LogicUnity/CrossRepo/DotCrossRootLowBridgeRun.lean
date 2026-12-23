import LogicUnity.CrossRepo.DotCrossRootLowBridgeCompiler
import LogicUnity.CrossRepo.DotCrossRootLowCutRun
import R1Calculator.Ordinal
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootLowBridgeRun
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open DotCrossRootLowBridge DotCrossRootLowCut DotCrossRootLowCutCompiler DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootWideSumCompiler DotCrossRootJunkWord
open DotCrossRootIterEpsLibrary DotCrossRootZetaNames
open scoped Ordinal
private abbrev O := Ordinal.{0}

def H : Pat := base++[nodeRow 0 3,bridgeRow 4]
def C : Pat := base++[nodeRow 0 3,nodeRow 3 4,([0,1,2,3,4,5,6],3)]
def C1 : Pat := base++[nodeRow 0 3,nodeRow 3 4,([3,4,5,6],1)]
def G : Pat := base++[nodeRow 0 3,nodeRow 3 4,nodeRow 4 5]
def D : Pat := [nodeRow 0 3,nodeRow 3 4]
def P : Pat := bridgeAt (H.length+1) (inflate H D)

theorem vH : Valid H := valid_iff_syntax.mpr (by decide)
theorem vC : Valid C := valid_iff_syntax.mpr (by decide)
theorem vC1 : Valid C1 := valid_iff_syntax.mpr (by decide)
theorem vG : Valid G := valid_iff_syntax.mpr (by decide)
theorem vD : Valid (base++D) := valid_iff_syntax.mpr (by decide)
theorem cG : Clear G := (noMOK_iff _ vG).mp (by decide)
theorem cD : Clear (base++D) := (noMOK_iff _ vD).mp (by decide)
theorem eH : canonical H=C := by decide
theorem eD : canonical (base++D)=base++D := by decide
theorem H_unstable : ¬Stable H := by
  intro h
  have e := stable_fixed h (canonical_path H)
  rw [eH] at e
  exact (by decide : H≠C) e

theorem H_completed_rank : HasRankRaw (canonical H) (rawNote G).repr := by
  rw [eH]
  have r : HasRankRaw C1 (rawNote G).repr := .trans (by decide) (by decide) (rawNote_exact vG cG)
  exact .trans (by decide) (by decide) r

def oneNote := NONote.ofNat 1
def omegaNote : NONote := pow oneNote
def omegaOmegaNote : NONote := pow omegaNote
def expectedNote : NONote := omegaOmegaNote+omegaNote*(NONote.ofNat 4)
def afterNote : NONote := expectedNote+oneNote
def outsideNote : NONote := afterNote+oneNote

theorem one_repr : oneNote.repr=(1:O) := by change (ONote.ofNat 1).repr=1;simpa using ONote.repr_ofNat 1
theorem omega_repr : omegaNote.repr=(ω:O) := by rw [omegaNote,repr_pow,one_repr,opow_one]
theorem omegaOmega_repr : omegaOmegaNote.repr=(ω:O)^ω := by rw [omegaOmegaNote,repr_pow,omega_repr]
theorem expected_repr : expectedNote.repr=(ω:O)^ω+ω*4 := by
  rw [expectedNote,NONote.repr_add,NONote.repr_mul,omegaOmega_repr,omega_repr]
  change (ω:O)^ω+ω*(ONote.ofNat 4).repr=_
  rw [ONote.repr_ofNat]
  rfl
theorem G_note : rawNote G=omegaOmegaNote := by decide
theorem D_note : rawNote (base++D)=omegaNote := by decide

theorem P_rank : HasRankRaw P ((ω:O)^ω+ω*4) := by
  have w : InternalTree (canonical (base++D)) := eD.symm ▸ clear_internal cD
  have h := H_completed_rank
  rw [G_note,omegaOmega_repr] at h
  have q := rawNote_exact vD cD
  rw [D_note,omega_repr] at q
  exact bridge_rank_canon vH vD (by decide) w h (eD.symm ▸ q)

theorem P_endpoint : R1Calculator.endpoint expectedNote.val=afterNote.val := by decide
theorem P_interval : R1Calculator.intervalCheck expectedNote afterNote=true := by decide
theorem P_outside : R1Calculator.intervalCheck expectedNote outsideNote=false := by decide
theorem canonH_endpoint : R1Calculator.endpoint omegaOmegaNote.val=(omegaOmegaNote+omegaNote+oneNote).val := by decide
theorem canonH_interval : R1Calculator.intervalCheck omegaOmegaNote (omegaOmegaNote+omegaNote+oneNote)=true := by decide
theorem canonH_outside : R1Calculator.intervalCheck omegaOmegaNote (omegaOmegaNote+omegaNote+oneNote+oneNote)=false := by decide
#print axioms canonH_endpoint
#print axioms canonH_interval
#print axioms canonH_outside
theorem omega_endpoint : R1Calculator.endpoint omegaNote.val=(omegaNote+oneNote).val := by decide
theorem omega_interval : R1Calculator.intervalCheck omegaNote (omegaNote+oneNote)=true := by decide
theorem omega_outside : R1Calculator.intervalCheck omegaNote (omegaNote+oneNote+oneNote)=false := by decide

theorem H_in : JointInput WideG (canonical H) := by
  rw [eH]
  have j : JointInput WideG G := .extra vG (.inr (.inl cG))
  exact .back (.back j vC1 (by decide : Unary C1 G)) vC (by decide : Unary C C1)

theorem D_in : JointInput WideG (canonical (base++D)) := by
  rw [eD];exact .extra vD (.inr (.inl cD))

theorem P_in : JointInput (BridgeLevel WideG 1) P :=
  .extra (bridgeAt_valid (inflate_valid vH vD) (by decide) (by decide))
    (.inr (.inr (.inr ⟨H,D,rfl,vH,vD,by decide,⟨0,by decide⟩,H_in,D_in⟩)))

theorem P_target : Target P ((ω:O)^ω+ω*4) := by
  have eP : expectedNote.repr<ε₀ := LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon expectedNote.val
  rw [expected_repr] at eP
  exact ⟨P_in.valid,P_rank,(eP.trans (a_lt_zeta 1)).trans (denotesE_lt epsilon_jump zetaAddr_sound)⟩

theorem P_total : ∃ N,∀ f,N≤f → (nameBridgeWith allC f P).isSome=true := by
  obtain ⟨N,h⟩ := nameBridgeWith_total allC_sound allC_settles P_in P_target
  exact ⟨N,fun f hf=>Option.isSome_iff_exists.mpr (by obtain ⟨i,e,d⟩ := h f hf;exact ⟨i,e⟩)⟩

#eval (bridgeNameAt (compJ allC 16 5) 16 P H.length).isSome
#eval (nameBridgeWith allC 16 P).isSome
#print axioms P_rank
#print axioms P_total
#print axioms H_unstable
#print axioms P_endpoint
#print axioms P_interval
#print axioms P_outside

#print axioms omega_endpoint
end LogicUnity.CrossRepo.DotCrossRootLowBridgeRun
