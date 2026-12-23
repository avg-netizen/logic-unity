import LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler
import LogicUnity.CrossRepo.DotCrossRootLowCutRun
import LogicUnity.CrossRepo.DotCrossRootLowBridgeRun
import R1Calculator.Ordinal
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootInternalComposeRun
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open DotCrossRootLowCut DotCrossRootLowCutCompiler DotCrossRootInternalCompose DotCrossRootInternalComposeCompiler
open DotCrossRootWideSeam DotCrossRootWideSeamCompiler DotCrossRootWideSum DotCrossRootWideSumCompiler DotCrossRootJunkWord
open DotCrossRootIterEpsLibrary DotCrossRootZetaNames
open scoped Ordinal
private abbrev O := Ordinal.{0}

abbrev D := DotCrossRootLowCutRun.D
abbrev B := DotCrossRootLowCutRun.B
abbrev P1 := DotCrossRootLowCutRun.P
def E : Pat := P1.drop 2
def P2 : Pat := omegaPointer E

theorem e1 : base++E=P1 := by decide
theorem v1 : Valid P1 := omega_valid DotCrossRootLowCutRun.validB (by decide)
theorem vE : Valid (base++E) := e1.symm ▸ v1
theorem canon1 : canonical P1=P1 := by decide
theorem not_clear1 : ¬Clear P1 := fun h=>(by decide : noMOK P1≠true) ((noMOK_iff _ v1).mpr h)
theorem old_cert_fails (n : ℕ) : certifyInternal n P1=false := by
  have a : noMOK P1=false := by decide
  have b : wideOK (P1.drop 2)=false := by decide
  have c : Raw.case P1=.limit := by decide
  cases n <;> simp [certifyInternal,a,b,c]

theorem new_cert1 : composeCert 2 P1=true := by decide
theorem internal1 : InternalTree P1 := composeCert_sound 2 v1 new_cert1

theorem P2_rank : HasRankRaw P2 ((ω:O)*ω) := by
  have r : HasRankRaw (base++E) (ω:O) := e1.symm ▸ DotCrossRootLowCutRun.P_rank_omega
  have w : InternalTree (base++E) := e1.symm ▸ internal1
  have c : canonical (base++E)=base++E := by rw [e1,canon1]
  have rr := omega_not_clear_internal vE w (by decide) (c.symm ▸ w) (e1.symm ▸ not_clear1) r (c.symm ▸ r)
  have le : (ω:O) ≤ ω*ω := Ordinal.le_mul_left _ omega0_pos
  simpa only [P2,max_eq_left le] using rr

theorem P1_in : JointInput (ComposeLevel WideG 1) P1 :=
  .extra v1 (.inr (.inl
    ⟨D,rfl,DotCrossRootLowCutRun.validB,⟨1,old_cert_retained (by decide)⟩,
      fun _=>DotCrossRootLowCutRun.B_norm.symm ▸ (show ComposeCertifiable B from ⟨1,old_cert_retained (by decide)⟩),
      by decide,DotCrossRootLowCutRun.B_in,fun _=>DotCrossRootLowCutRun.B_norm.symm ▸ DotCrossRootLowCutRun.B_in⟩))

theorem P2_in : JointInput (ComposeLevel WideG 2) P2 := by
  have e : canonical (base++E)=P1 := by rw [e1,canon1]
  exact .extra (omega_valid vE (by decide)) (.inr (.inl
    ⟨E,rfl,vE,e1.symm ▸ (show ComposeCertifiable P1 from ⟨2,new_cert1⟩),
      fun _=>e.symm ▸ (show ComposeCertifiable P1 from ⟨2,new_cert1⟩),
      by decide,e1.symm ▸ P1_in,fun _=>e.symm ▸ P1_in⟩))

def omegaNote := DotCrossRootLowBridgeRun.omegaNote
def omegaSquareNote := omegaNote*omegaNote
def oneNote := NONote.ofNat 1

theorem omegaSquare_repr : omegaSquareNote.repr=(ω:O)*ω := by
  rw [omegaSquareNote,NONote.repr_mul]
  exact congrArg₂ (·*·) DotCrossRootLowBridgeRun.omega_repr DotCrossRootLowBridgeRun.omega_repr

theorem P2_target : Target P2 ((ω:O)*ω) := by
  have e := LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon omegaSquareNote.val
  change omegaSquareNote.repr < ε₀ at e
  rw [omegaSquare_repr] at e
  exact ⟨P2_in.valid,P2_rank,(e.trans (a_lt_zeta 1)).trans (denotesE_lt epsilon_jump zetaAddr_sound)⟩

theorem P2_total : ∃ N,∀ f,N ≤ f → (nameComposeWith allC f P2).isSome=true := by
  obtain ⟨N,h⟩ := nameComposeWith_total allC_sound allC_settles P2_in P2_target
  exact ⟨N,fun f hf=>Option.isSome_iff_exists.mpr (by obtain ⟨i,e,d⟩ := h f hf;exact ⟨i,e⟩)⟩

theorem old_direct_outer_reject (rec : Pat → Option CutAddr) (n : ℕ) :
    omegaInternal rec n P2=none := by
  unfold omegaInternal
  have e : P2.dropLast.drop 2=E := by decide
  dsimp only
  rw [e,e1,old_cert_fails]
  simp

#eval (omegaCompose (compJ (composeSupply allC 1) 16 5) 16 P2).isSome

abbrev H := DotCrossRootLowBridgeRun.H
def Ptr : Pat := pointerAt H D

theorem Ptr_rank : HasRankRaw Ptr ((ω:O)^ω+ω) := by
  have k : (2:O)*ω=ω := Ordinal.mul_omega0 (by norm_num) (natCast_lt_omega0 2)
  have h : (2:O) ≤ ω := (natCast_lt_omega0 2).le
  have hr := DotCrossRootLowBridgeRun.H_completed_rank
  rw [DotCrossRootLowBridgeRun.G_note,DotCrossRootLowBridgeRun.omegaOmega_repr] at hr
  have rr := pointerAt_rank_reset DotCrossRootLowBridgeRun.vH DotCrossRootLowCutRun.validB (by decide)
    DotCrossRootLowCutRun.B_certified (DotCrossRootLowCutRun.B_norm.symm ▸ DotCrossRootLowCutRun.B_certified)
    DotCrossRootLowCutRun.B_not_clear hr DotCrossRootLowCutRun.B_rank
    (DotCrossRootLowCutRun.B_norm.symm ▸ DotCrossRootLowCutRun.B_rank)
  simpa only [Ptr,k,max_eq_left h] using rr

theorem Ptr_in : JointInput (ComposeLevel WideG 2) Ptr := by
  have h := DotCrossRootLowBridgeRun.vH
  have v := DotCrossRootLowCutRun.validB
  have e : base++omegaBody D=P1 := by decide
  have q : Valid (base++omegaBody D) := e.symm ▸ v1
  have p : prefixFor H (omegaBody D)=canonical H := by
    rw [prefixFor_omegaBody v (by decide)]
    have no : noMOK (base++D)=false := by decide
    simp [prefixFor,no]
  have H1 : JointInput (ComposeLevel WideG 1) (canonical H) :=
    DotCrossRootLowBridgeRun.H_in.mono (fun _ h=>Or.inl h)
  have t : Ptr=inflate H (omegaBody D) := pointerAt_eq h
  exact t.symm ▸ .extra (inflate_valid h q) (.inr (.inr (.inl
    ⟨H,omegaBody D,rfl,h,q,e.symm ▸ (show ComposeCertifiable P1 from ⟨2,new_cert1⟩),
      by decide,by decide,p.symm ▸ H1,e.symm ▸ P1_in⟩)))

def ptrNote := DotCrossRootLowBridgeRun.omegaOmegaNote+omegaNote
theorem ptr_repr : ptrNote.repr=(ω:O)^ω+ω := by
  rw [ptrNote,NONote.repr_add,DotCrossRootLowBridgeRun.omegaOmega_repr]
  exact congrArg ((ω:O)^ω+·) DotCrossRootLowBridgeRun.omega_repr

theorem Ptr_target : Target Ptr ((ω:O)^ω+ω) := by
  have e := LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon ptrNote.val
  change ptrNote.repr < ε₀ at e
  rw [ptr_repr] at e
  exact ⟨Ptr_in.valid,Ptr_rank,(e.trans (a_lt_zeta 1)).trans (denotesE_lt epsilon_jump zetaAddr_sound)⟩

theorem Ptr_total : ∃ N,∀ f,N ≤ f → (nameComposeWith allC f Ptr).isSome=true := by
  obtain ⟨N,h⟩ := nameComposeWith_total allC_sound allC_settles Ptr_in Ptr_target
  exact ⟨N,fun f hf=>Option.isSome_iff_exists.mpr (by obtain ⟨i,e,d⟩ := h f hf;exact ⟨i,e⟩)⟩

#eval (sumCompose (compJ (composeSupply allC 1) 16 5) 16 Ptr H.length).isSome
theorem omegaSquare_endpoint : R1Calculator.endpoint omegaSquareNote.val=(omegaSquareNote+NONote.ofNat 2).val := by decide
theorem omegaSquare_interval : R1Calculator.intervalCheck omegaSquareNote (omegaSquareNote+NONote.ofNat 2)=true := by decide
theorem omegaSquare_outside : R1Calculator.intervalCheck omegaSquareNote (omegaSquareNote+NONote.ofNat 3)=false := by decide
#print axioms omegaSquare_endpoint
#print axioms omegaSquare_interval
#print axioms omegaSquare_outside
theorem ptr_endpoint : R1Calculator.endpoint ptrNote.val=(ptrNote+oneNote).val := by decide
theorem ptr_outside : R1Calculator.intervalCheck ptrNote (ptrNote+oneNote+oneNote)=false := by decide

#print axioms old_cert_fails
#print axioms internal1
#print axioms P2_rank
#print axioms P2_total
#print axioms old_direct_outer_reject
#print axioms Ptr_rank
#print axioms Ptr_total
#print axioms ptr_endpoint
#print axioms ptr_outside
end LogicUnity.CrossRepo.DotCrossRootInternalComposeRun
