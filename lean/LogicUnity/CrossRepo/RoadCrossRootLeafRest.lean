import LogicUnity.CrossRepo.RoadCrossRootLeafJoin

/-!
# CROSS-ROOT: two rows on one chain base, one inside the class and one outside

On the self-position base of level 0 the closing over the ε-step is in a chain cone (`epsT_path`),
hence in `OrdK`. The smallest interior row is in no chain cone (`innT_path`, a kernel run of the
endpoint search at its sufficient budget) and outside `OrdK` (**`innT_out`**), although it is in
`JointInput WideZ` with a rank below the height.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (unLift childOf)
variable {U P Q : Pat} {x y : O} {n k : ℕ}

/-- The closing over the ε-step on the base of level 0 is reached by a chain. -/
theorem epsT_path : ∃ n, Reaches (family epsStep n) epsT := by
  have h : (endpointQ 40 epsT).isSome = true := by decide +kernel
  rw [endpointQ_eq] at h
  obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp h
  exact (endpointE_iff epsilon_jump).mp ⟨_,i,h⟩

theorem epsT_in : OrdK epsT := .path epsT_path.choose_spec

/-- The smallest interior row there is in no chain cone. -/
theorem innT_path : ¬ ∃ n, Reaches (family epsStep n) innT := by
  rw [← pathK]
  decide +kernel

theorem core_gap : ε_ ε₀ < (coreBound : O) := by
  have h : ε_ (coreBound : O) = coreBound := expr_fixed .seed
  conv_rhs => rw [← h]
  refine epsilon_jump.normal.strictMono ?_
  exact lt_of_le_of_lt (epsilon_jump.normal.strictMono.monotone (bot_le)) power_lt_core

theorem GapT.rank (h : GapT P) (r : HasRankRaw P x) : x < coreBound := by
  obtain ⟨e,h⟩ := h
  obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp h
  have a := gapT_reads hA
  have b := a.2.rank
  rw [← e] at b
  rw [hasRankRaw_unique r b]
  exact (DotCrossRootGapTerm.gapLimit_omega (DotCrossRootGapTerm.all_low a.1)).trans core_gap

theorem innT_leaf : leafK innT = false := by
  rw [Bool.eq_false_iff]
  intro h
  have no := innT_outside.2
  have t := innT_outside.1
  rcases (leafK_iff t.1).mp h with h|h|h|⟨U,x,e,h⟩|h|h|h
  · exact no (mixed_tree h).ordZ
  · exact innT_path h
  · exact no (.clear t.1 (pure_clear t.1 h))
  · exact no (e ▸ .block h)
  · exact no h.ordZ
  · exact no (.clear t.1 h)
  · have a := h.rank t.2.1
    have b : (coreBound : O) ≤ ε_ (Calc.zr εF 1 + (ω:O)^(ω:O)) :=
      core_lt_zr.le.trans (le_self_add.trans epsilon_jump.normal.strictMono.le_apply)
    exact absurd a (not_lt.mpr b)

/-- **The class does not contain every limit clause**: the smallest interior row on the
self-position base of level 0 is in `JointInput WideZ`, has a rank below the height, and is
outside. -/
theorem innT_out : ¬ OrdK innT := by
  intro h
  refine askB_cls (cls_iff.mpr h) 1 ?_
  have a : omegaB (askB leafK 0) innT = some false := by decide +kernel
  have b : anyT (sumB (askB leafK 0) innT) innT.length = some false := by decide +kernel
  have c : backB (askB leafK 0) innT = some false := by decide +kernel
  rw [askB,if_pos (valid_iff_syntax.mp innT_outside.1.1),if_neg (by rw [innT_leaf]; exact Bool.false_ne_true),
    a,b,c]
  rfl

theorem innT_rest : RestK innT :=
  ⟨innT_limit,.inl (.inl (.inl (.inr (.inr (.inr (.inr innT_covered)))))),
    .inl ⟨_,_,⟨.seed,0,0,rfl,by rw [gBase,seqB_zero]⟩,.epsInner,rfl⟩⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.epsT_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innT_path
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innT_leaf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innT_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innT_rest
