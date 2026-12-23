import LogicUnity.CrossRepo.DotCrossRootUnstableOmegaCompiler
import LogicUnity.CrossRepo.DotCrossRootZetaNames
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRun
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open DotCrossRootUnstableOmegaSimple DotCrossRootUnstableOmegaCompiler DotCrossRootJunkWord
open DotCrossRootIterEpsLibrary DotCrossRootZetaNames
open scoped Ordinal
private abbrev O := Ordinal.{0}

def prefixBody : Pat := [nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 5 6]
def B : Pat := base++prefixBody++[([3,4,6,7,8],2)]
def D : Pat := B.drop 2
def P : Pat := omegaPointer D
def C : Pat := base++prefixBody++[([3,4,5,6,7,8],3),([3,4,5,6,7,8,9],3)]
def X : Pat := base++prefixBody++[nodeRow 0 7,nodeRow 0 8]
def Y : Pat := base++prefixBody++[([3,4,5,6,7,8],3),nodeRow 0 8]
def Z : Pat := Y.dropLast
def T : Pat := base++prefixBody++[nodeRow 0 7]

theorem vB : Valid B := valid_iff_syntax.mpr (by decide)
theorem iD : Isolated D := by
  intro r h
  simp only [D,B,prefixBody,base,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero,
    List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact .root (z:=[3,4]) rfl (by intro a x;simp at x;omega)
  · exact .root (z:=[4,5]) rfl (by intro a x;simp at x;omega)
  · exact .root (z:=[5,6]) rfl (by intro a x;simp at x;omega)
  · exact .node (z:=[5,6,7]) rfl (by intro a x;simp at x;omega)
  · exact .high (by intro a x;simp at x;omega)
theorem canon : canonical B=C := by decide
theorem unstable : ¬Stable B := by
  intro s
  have e := stable_fixed s (canonical_path B)
  rw [canon] at e
  exact (by decide : B≠C) e
theorem not_clear : ¬Clear B := fun h=>h B (.refl _) (by decide)
theorem raw_in : JointInput WideG B :=
  .back (.extra (valid_iff_syntax.mpr (by decide)) (.inr (.inl ((noMOK_iff _ (valid_iff_syntax.mpr (by decide))).mp (by decide)))))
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
  exact .extra (omega_valid bv (by decide)) (.inr ⟨D,rfl,bv,iD,by decide,q,fun _=>z⟩)

theorem P_target : ∃ x,Target P x := by
  have vx : Valid X := valid_iff_syntax.mpr (by decide)
  have vt : Valid T := valid_iff_syntax.mpr (by decide)
  have cx : Clear X := (noMOK_iff _ vx).mp (by decide)
  have ct : Clear T := (noMOK_iff _ vt).mp (by decide)
  have rb : HasRankRaw B (rawNote X).repr :=
    .trans (by decide) (by decide) (rawNote_exact vx cx)
  have rz : HasRankRaw Z (rawNote T).repr :=
    .trans (by decide) (by decide) (rawNote_exact vt ct)
  have ry : HasRankRaw Y ((rawNote T).repr+1) := .succ (by decide) rz
  have rc : HasRankRaw C ((rawNote T).repr+1) := .trans (by decide) (by decide) ry
  have r := omega_not_clear_rank (show Valid (base++D) from vB) iD (by decide)
    (show ¬Clear (base++D) from not_clear) rb (canon.symm ▸ rc)
  have ex : (ω:O)^ε₀=ε₀ := omega0_opow_epsilon _
  have bound : max (((rawNote T).repr+1)*ω) (rawNote X).repr<ε₀ := by
    apply max_lt
    · have ha := isPrincipal_add_omega0_opow ε₀
      rw [ex] at ha
      have m := isPrincipal_mul_omega0_opow_opow ε₀
      rw [ex,ex] at m
      exact m (ha (clear_below_epsilon vt ct (rawNote_exact vt ct)) (one_lt_omega0.trans (omega0_lt_epsilon _))) (omega0_lt_epsilon _)
    · exact clear_below_epsilon vx cx (rawNote_exact vx cx)
  exact ⟨_,P_in.valid,r,(bound.trans (a_lt_zeta 1)).trans (denotesE_lt epsilon_jump zetaAddr_sound)⟩

theorem P_name_total : ∃ N,∀ f,N≤f→(nameUnstable f P).isSome=true := by
  obtain ⟨x,t⟩ := P_target
  obtain ⟨N,h⟩ := nameUnstable_total P_in t
  exact ⟨N,fun f hf=>Option.isSome_iff_exists.mpr (by obtain ⟨i,e,d⟩ := h f hf;exact ⟨i,e⟩)⟩

-- Direct execution on a body whose completion genuinely inserts a row.
#eval (omegaNew (compJ allC 16 5) 16 P).isSome
#eval (nameJ (supply 1) 16 P).isSome
#eval (nameUnstable 16 P).isSome

#print axioms unstable
#print axioms P_target
#print axioms P_name_total
end LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRun
