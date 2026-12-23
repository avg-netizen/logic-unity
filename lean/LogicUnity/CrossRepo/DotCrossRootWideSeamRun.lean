import LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler
import LogicUnity.CrossRepo.DotCrossRootZetaNames
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSeamRun
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open DotCrossRootWideSeam DotCrossRootWideSeamCompiler DotCrossRootJunkWord
open DotCrossRootIterEpsLibrary DotCrossRootZetaNames
open scoped Ordinal
private abbrev O := Ordinal.{0}

def prefixBody : Pat := [nodeRow 0 3,nodeRow 0 4,nodeRow 4 5,nodeRow 0 6]
def B : Pat := base++prefixBody++[([1,2,3,5,6,7,8],3)]
def D : Pat := B.drop 2
def P : Pat := omegaPointer D
def C : Pat := base++prefixBody++[([1,2,3,4,5,6,7,8],4),([1,2,3,4,5,6,7,8,9],4)]
def X : Pat := base++prefixBody++[([0,5,6,7,8],2),([0,5,6,8,9],2)]
def Y : Pat := base++prefixBody++[([1,2,3,4,5,6,7,8],4),([0,5,6,8,9],2)]
def Z : Pat := Y.dropLast
def T : Pat := base++prefixBody++[([0,5,6,7,8],2)]

theorem vB : Valid B := valid_iff_syntax.mpr (by decide)
theorem wD : WideBody D := (wideOK_iff (show Valid (base++D) from vB)).mp (by decide)

theorem not_isolated : ¬Isolated D := by
  intro h
  have p := h ([1,2,3,5,6,7,8],3) (by decide)
  -- Old Shell has a high head or all three low names as a header.
  cases p with
  | high hi => have s := hi 1 (by simp);omega

theorem canon : canonical B=C := by decide

theorem unstable : ¬Stable B := by
  intro s
  have e := stable_fixed s (canonical_path B)
  rw [canon] at e
  exact (by decide : B≠C) e

theorem not_clear : ¬Clear B := fun h=>h B (.refl _) (by decide)

theorem raw_in : JointInput WideG B :=
  .back (.extra (valid_iff_syntax.mpr (by decide))
    (.inr (.inl ((noMOK_iff _ (valid_iff_syntax.mpr (by decide))).mp (by decide)))))
    vB (by decide : Unary B X)

theorem norm_in : JointInput WideG C := by
  have t : JointInput WideG T :=
    .extra (valid_iff_syntax.mpr (by decide)) (.inr (.inl ((noMOK_iff _ (valid_iff_syntax.mpr (by decide))).mp (by decide))))
  have z := JointInput.back t (valid_iff_syntax.mpr (by decide)) (by decide : Unary Z T)
  have y := JointInput.back z (valid_iff_syntax.mpr (by decide)) (by decide : Unary Y Z)
  exact .back y (valid_iff_syntax.mpr (by decide)) (by decide : Unary C Y)

theorem P_in : JointInput (Level 1) P := by
  have bv : Valid (base++D) := vB
  have q : JointInput (Level 0) (base++D) := raw_in
  have z : JointInput (Level 0) (canonical (base++D)) := by change JointInput WideG (canonical B);rw [canon];exact norm_in
  exact .extra (omega_valid bv (by decide)) (.inr ⟨D,rfl,bv,wD,by decide,q,fun _=>z⟩)

theorem P_target : ∃ x,Target P x := by
  have vx : Valid X := valid_iff_syntax.mpr (by decide)
  have vt : Valid T := valid_iff_syntax.mpr (by decide)
  have cx : Clear X := (noMOK_iff _ vx).mp (by decide)
  have ct : Clear T := (noMOK_iff _ vt).mp (by decide)
  have rb : HasRankRaw B (rawNote X).repr :=
    .trans (by decide) (by decide) (rawNote_exact vx cx)
  have rz : HasRankRaw Z (rawNote T).repr :=
    .trans (by decide) (by decide) (rawNote_exact vt ct)
  have ry : HasRankRaw Y (rawNote T).repr := .del (by decide) rz
  have rc : HasRankRaw C (rawNote T).repr := .trans (by decide) (by decide) ry
  have r := omega_not_clear_wide (show Valid (base++D) from vB) wD (by decide)
    (show ¬Clear (base++D) from not_clear) rb (canon.symm ▸ rc)
  have ex : (ω:O)^ε₀=ε₀ := omega0_opow_epsilon _
  have bound : max ((rawNote T).repr*ω) (rawNote X).repr<ε₀ := by
    apply max_lt
    · have m := isPrincipal_mul_omega0_opow_opow ε₀
      rw [ex,ex] at m
      exact m (clear_below_epsilon vt ct (rawNote_exact vt ct)) (omega0_lt_epsilon _)
    · exact clear_below_epsilon vx cx (rawNote_exact vx cx)
  exact ⟨_,P_in.valid,r,(bound.trans (a_lt_zeta 1)).trans (denotesE_lt epsilon_jump zetaAddr_sound)⟩

theorem P_name_total : ∃ N,∀ f,N≤f→(nameWide f P).isSome=true := by
  obtain ⟨x,t⟩ := P_target
  obtain ⟨N,h⟩ := nameWide_total P_in t
  exact ⟨N,fun f hf=>Option.isSome_iff_exists.mpr (by obtain ⟨i,e,d⟩ := h f hf;exact ⟨i,e⟩)⟩

-- Actual execution on a non-isolated AND unstable body.
#eval (omegaNew (compJ allC 16 5) 16 P).isSome
#eval (nameWide 16 P).isSome

/-! Sharp boundary: a head-2 caller meets the positive cut/image
tests, but its first successful completion creates a low-cut M.
The very next raw M distinguishes two prefixes and does not
transport by affine inflation. -/
def H : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 0 6,([2,3,4,6,7,8],2)]
def Hfirst : Pat := (M H).get (by decide)
def Hnext : Pat := (M Hfirst).get (by decide)
def U : Pat := base++[nodeRow 0 3]
theorem h_valid : Valid H := valid_iff_syntax.mpr (by decide)
theorem h_internal : 3≤cutLo (H.getLastD ([],0)) ∧
    3≤(H.getLastD ([],0)).1.getD (H.getLastD ([],0)).2 0 ∧
    (H.getLastD ([],0)).1.headD 0=2 := by decide
theorem h_escapes : Raw.case Hfirst=.M ∧ cutLo (Hfirst.getLastD ([],0))=2 := by decide
theorem h_first_transports : M (inflate U (H.drop 2))=some (inflate U (Hfirst.drop 2)) := by decide
theorem h_second_fails : M (inflate U (Hfirst.drop 2))≠some (inflate U (Hnext.drop 2)) := by decide
theorem h_stable_prefix : Stable U := stable_of_local (by decide)

#print axioms not_isolated
#print axioms unstable
#print axioms P_target
#print axioms P_name_total
#print axioms h_internal
#print axioms h_escapes
#print axioms h_first_transports
#print axioms h_second_fails
end LogicUnity.CrossRepo.DotCrossRootWideSeamRun
