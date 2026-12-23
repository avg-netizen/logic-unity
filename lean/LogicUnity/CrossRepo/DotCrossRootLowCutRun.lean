import LogicUnity.CrossRepo.DotCrossRootLowCutCompiler
import LogicUnity.CrossRepo.DotCrossRootWideSumRun
import R1Calculator.Ordinal
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootLowCutRun
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open DotCrossRootLowCut DotCrossRootLowCutCompiler DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootWideSeamCompiler DotCrossRootWideSumCompiler DotCrossRootJunkWord
open DotCrossRootIterEpsLibrary DotCrossRootZetaNames
open scoped Ordinal
private abbrev O := Ordinal.{0}

def D : Pat := [([0,3,4],1),nodeRow 0 4,([3,4,5,6],1)]
def B : Pat := base++D
def G : Pat := base++[([0,3,4],1),nodeRow 0 4,nodeRow 0 5]
def P : Pat := omegaPointer D

theorem validB : Valid B := valid_iff_syntax.mpr (by decide)
theorem validG : Valid G := valid_iff_syntax.mpr (by decide)
theorem B_not_clear : ¬Clear B := fun h=>h B (.refl _) (by decide)
theorem B_not_wide : ¬WideBody D := fun h=>(by decide : wideOK D≠true) ((wideOK_iff validB).mpr h)
theorem B_not_sum : ¬SumBody D := fun h=>h.elim B_not_clear B_not_wide
theorem B_cert : Certifiable B := ⟨1,by decide⟩
theorem B_norm : canonical B=B := by decide
theorem B_certified : InternalTree B := cert_sound validB B_cert
theorem B_cert_zero_fails : certifyInternal 0 B=false := by decide
theorem G_clear : Clear G := (noMOK_iff _ validG).mp (by decide)

theorem B_rank : HasRankRaw B (2:O) := by
  have r := rawNote_exact validG G_clear
  rw [show rawNote G=NONote.ofNat 2 by decide] at r
  have e : (NONote.ofNat 2).repr=(2:O) := by change (ONote.ofNat 2).repr=(2:O);exact ONote.repr_ofNat 2
  exact .trans (by decide) (by decide) (e ▸ r)

theorem P_rank_formula : HasRankRaw P (max ((2:O)*ω) 2) :=
  omega_not_clear_internal validB B_certified (by decide) (B_norm.symm ▸ B_certified) B_not_clear B_rank (B_norm.symm ▸ B_rank)

theorem P_rank_omega : HasRankRaw P (ω:O) := by
  have K : (2:O)*ω=ω := Ordinal.mul_omega0 (by norm_num) (natCast_lt_omega0 2)
  have h : (2:O)≤ω := (natCast_lt_omega0 2).le
  simpa only [K,max_eq_left h] using P_rank_formula

def omegaNote : NONote := NONote.oadd (NONote.ofNat 1) 1 (NONote.ofNat 0) (by exact .zero)
def omegaPlusOneNote : NONote := NONote.oadd (NONote.ofNat 1) 1 (NONote.ofNat 1) (by
  change ONote.NFBelow (ONote.oadd 0 1 0) (NONote.ofNat 1).repr
  apply ONote.NFBelow.oadd' (eb:=0) .zero .zero
  change (0:O)<(ONote.ofNat 1).repr
  rw [ONote.repr_ofNat]
  norm_num)
def omegaPlusTwoNote : NONote := NONote.oadd (NONote.ofNat 1) 1 (NONote.ofNat 2) (by
  change ONote.NFBelow (ONote.oadd 0 2 0) (NONote.ofNat 1).repr
  apply ONote.NFBelow.oadd' (eb:=0) .zero .zero
  change (0:O)<(ONote.ofNat 1).repr
  rw [ONote.repr_ofNat]
  norm_num)
theorem omega_endpoint : R1Calculator.endpoint omegaNote.val=omegaPlusOneNote.val := by decide
theorem omega_interval : R1Calculator.intervalCheck omegaNote omegaPlusOneNote=true := by decide
theorem omega_reject_next : R1Calculator.intervalCheck omegaNote omegaPlusTwoNote=false := by decide
#print axioms omega_endpoint
#print axioms omega_interval
#print axioms omega_reject_next
#print axioms P_rank_omega
theorem finite2_endpoint : R1Calculator.endpoint (NONote.ofNat 2).val=(NONote.ofNat 2).val := by decide
theorem finite2_reject3 : R1Calculator.intervalCheck (NONote.ofNat 2) (NONote.ofNat 3)=false := by decide

theorem B_in : JointInput WideG B :=
  .back (.extra validG (.inr (.inl G_clear))) validB (by decide : Unary B G)

theorem P_in : JointInput (InternalLevel WideG 1) P :=
  .extra (omega_valid validB (by decide)) (.inr (.inl
    ⟨D,rfl,validB,B_cert,fun _=>B_norm.symm ▸ B_cert,by decide,B_in,fun _=>B_norm.symm ▸ B_in⟩))

theorem P_target : ∃ x,Target P x := by
  have h : (2:O)<ε₀ := (show (2:O)<ω by exact natCast_lt_omega0 2).trans (omega0_lt_epsilon _)
  have bound : max ((2:O)*ω) 2<ε₀ := by
    apply max_lt
    · have m := isPrincipal_mul_omega0_opow_opow ε₀
      rw [omega0_opow_epsilon,omega0_opow_epsilon] at m
      exact m h (omega0_lt_epsilon _)
    · exact h
  exact ⟨_,P_in.valid,P_rank_formula,(bound.trans (a_lt_zeta 1)).trans (denotesE_lt epsilon_jump zetaAddr_sound)⟩

theorem P_total : ∃ N,∀ f,N≤f→(nameInternalWith allC f P).isSome=true := by
  obtain ⟨x,t⟩ := P_target
  obtain ⟨N,h⟩ := nameInternalWith_total allC_sound allC_settles P_in t
  exact ⟨N,fun f hf=>Option.isSome_iff_exists.mpr (by obtain ⟨i,e,d⟩ := h f hf;exact ⟨i,e⟩)⟩

theorem old_omega_reject (rec : Pat→Option CutAddr) (n : ℕ) :
    omegaNew rec n P=none := by
  unfold omegaNew
  have e : P.dropLast.drop 2=D := by decide
  dsimp only
  rw [e]
  have w : wideOK D=false := by decide
  simp [w]

#eval (omegaInternal (compJ allC 16 5) 16 P).isSome
#eval (nameInternalWith allC 16 P).isSome
#print axioms P_total
#print axioms P_rank_formula
#print axioms old_omega_reject
#print axioms B_not_sum
#print axioms B_certified
#print axioms finite2_endpoint
#print axioms finite2_reject3
end LogicUnity.CrossRepo.DotCrossRootLowCutRun
