import LogicUnity.CrossRepo.DotCompilerNextPair

/-! A single executable epsilon-successor operator on positive bounded
atoms, then complete compilation through the next limit of atom indices. -/
namespace LogicUnity.CrossRepo.DotCompilerEpsilonSuccessor

open Ordinal OriginalProblems.Patterns Proofs.N61
open RnCanonicalValueLimit RnKappaRecursion RnGeneralCoreHierarchy RnGeneralKappaRecursion
open EffectiveSelfIndexedEpsilon DotCompilerSerialAll UnitNotationCompilerPowOmega
open DotCompilerEpsilonAlphabet DotCompilerEpsCnfIndex DotCompilerInverse DotCompilerNextBand
open DotCompilerSeedSupply DotCompilerNextPair
open scoped Ordinal
private abbrev O := Ordinal.{0}

structure ExactAtom (c : ℕ) (α : O) : Prop where
  good : pattern 2 c
  positive : HasZeroEdge c
  index : valueIndex (asValue c good) = ε_ α
  cap : canonicalValue 2 c < ε_ (α+1)

def succCode (c : ℕ) : ℕ := layer (appendCode c) 0

theorem append_pattern {c : ℕ} (hc : pattern 2 c) : pattern 2 (appendCode c) := by
  rw [append_eq]; exact addIsolatedTop_pattern hc

private theorem append_positive {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c) :
    HasZeroEdge (appendCode c) := by
  obtain ⟨j,hj,hjn,he⟩ := hz
  rw [append_eq]
  exact ⟨j,hj,by rw [addIsolatedTop_size];omega,
    (addIsolatedTop_rel_lt (by decide) (by decide) hc.1 hjn).2 he⟩

private theorem append_top {c : ℕ} (hc : pattern 2 c) :
    canonicalValue 2 (appendCode c) = canonicalValue 2 c+1 := by
  rw [append_eq,canonicalValue_addIsolatedTop_eq hc]

private theorem append_index {c : ℕ} (hc : pattern 2 c) :
    valueIndex (asValue (appendCode c) (append_pattern hc)) =
      valueIndex (asValue c hc)+1 := by
  let v := asValue c hc
  have h := valueIndex_lt_answer v
  have h' := canonicalAnswer_add_one_lt h
  have T := append_top hc
  have eq : asValue (appendCode c) (append_pattern hc) =
      ⟨lhVal (valueIndex v+1),lhVal_mem h'⟩ := by
    apply Subtype.ext
    change canonicalValue 2 (appendCode c) = lhVal (valueIndex v+1)
    rw [T]
    have sv := lhValN_succ h
    rw [lhValN_two_eq,lhValN_two_eq,lhVal_valueIndex v] at sv
    exact sv.symm
  rw [eq,valueIndex_lhVal h']

theorem ExactAtom.toSeed {c : ℕ} {β : O} (S : ExactAtom c β) :
    SeedAt (appendCode c) (β+1) := by
  refine ⟨append_pattern S.good,append_positive S.good S.positive,?_ ,?_⟩
  · rw [append_top S.good]; exact RnSigmaOmegaOmega.add_one_lt_epsilon S.cap
  · rw [append_index S.good,S.index]
    have h := epsilon_succ_eq_nfp β
    rw [Order.succ_eq_add_one,Order.succ_eq_add_one] at h
    exact h.symm

theorem ExactAtom.succ {c : ℕ} {β : O} (S : ExactAtom c β) :
    ExactAtom (succCode c) (β+1) := by
  have I := (append_index S.good).trans (congrArg (fun a : O => a+1) S.index)
  exact ⟨layer_pattern S.toSeed.pat 0,positive_layer_zeroEdge _,
    layer_index_of_seed S.toSeed I,
    (layer_top_of_seed S.toSeed (zero_lt_one.trans_le le_add_self)).trans_lt
      (RnSigmaExactUnconditional.eps_mul_omega_add_one_lt_eps_succ _ )⟩

theorem edge_exact : ExactAtom edgeCode ((ω : O)^ω) := by
  have hz : HasZeroEdge edgeCode :=
    ⟨1,by decide,by change 1<size RnSigmaOmegaBound.sOmegaCode;rw [RnSigmaOmegaBound.sOmegaCode_size];decide,
      (RnSigmaOmegaBound.sOmegaCode_first (by decide) (by decide)).2 (Or.inr (Or.inl rfl))⟩
  have ht : canonicalValue 2 (appendCode edgeCode) < bandEnd := by
    rw [append_eq]
    exact DotCompilerNextWall.seed_top_lt
  exact ⟨edge_pattern,hz,edge_index,(lt_add_one _).trans (append_top edge_pattern ▸ ht)⟩

def iterAtom : ℕ → ℕ
  | 0 => edgeCode
  | n+1 => succCode (iterAtom n)

theorem iterAtom_exact (n : ℕ) : ExactAtom (iterAtom n) ((ω : O)^ω+(n : O)) := by
  induction n with
  | zero => simpa only [iterAtom,Nat.cast_zero,add_zero] using edge_exact
  | succ n ih => simpa only [iterAtom,Nat.cast_succ,←add_assoc] using ih.succ

noncomputable abbrev limitIndex : O := (ω : O)^ω+ω
noncomputable abbrev nextLimit : O := ε_ limitIndex

private def offsetSyntax (n : ℕ) : Code :=
  .node DotCompilerFiniteEpsAtoms.omegaSyntax 1 (DotCompilerFiniteEpsAtoms.natSyntax n)

private theorem offset_eval (n : ℕ) : eval (offsetSyntax n) = (ω : O)^ω+(n:O) := by
  simp [offsetSyntax,eval,DotCompilerFiniteEpsAtoms.omegaSyntax_eval,
    DotCompilerFiniteEpsAtoms.natSyntax_eval]

private theorem offset_good (n : ℕ) : (offsetSyntax n).Good := by
  refine ⟨DotCompilerFiniteEpsAtoms.omegaSyntax_good,DotCompilerFiniteEpsAtoms.natSyntax_good n,
    by decide,?_ ,?_⟩
  · rw [DotCompilerFiniteEpsAtoms.natSyntax_eval,DotCompilerFiniteEpsAtoms.omegaSyntax_eval]
    exact (natCast_lt_omega0 _).trans_le (right_le_opow _ one_lt_omega0)
  · simp [DotCompilerFiniteEpsAtoms.omegaSyntax,Code.IsAtom]

def readOffset : Code → ℕ
  | .node _ _ r => readNat r
  | _ => 0

private theorem offset_read (n : ℕ) : readOffset (offsetSyntax n) = n := by
  cases n <;> rfl

def omegaAlphabet (i : Code) : ℕ :=
  if less i edgeIndexSyntax then cnfAlphabet i else iterAtom (readOffset i)

theorem omega_atom {i : Code} (hg : i.Good) (h : eval i < limitIndex) :
    ∃ p : pattern 2 (omegaAlphabet i), valueIndex (asValue (omegaAlphabet i) p) = eval (.eps i) := by
  have cmp : less i edgeIndexSyntax = true ↔ eval i < (ω : O)^ω := by
    rw [(semantic_lt_and_eq i _ hg edgeIndexSyntax_good).1,edgeIndexSyntax_eval]
  by_cases lo : eval i < (ω : O)^ω
  · simpa only [omegaAlphabet,if_pos ((cmp).2 lo)] using cnf_atom hg lo
  · have hi := le_of_not_gt lo
    have eq := Ordinal.add_sub_cancel_of_le hi
    have lim : eval i - (ω : O)^ω < ω := (add_lt_add_iff_left _).1 (eq ▸ h)
    obtain ⟨n,hn⟩ := lt_omega0.1 lim
    have ei : eval i = (ω : O)^ω+(n:O) := eq.symm.trans (congrArg _ hn)
    have es : i = offsetSyntax n :=
      (semantic_lt_and_eq _ _ hg (offset_good n)).2.1 (ei.trans (offset_eval n).symm)
    have hn' : ¬ less i edgeIndexSyntax = true := fun a => lo (cmp.1 a)
    have ix := iterAtom_exact n
    have p : omegaAlphabet i = iterAtom n := by
      rw [omegaAlphabet,if_neg hn',es,offset_read]
    refine ⟨p.symm ▸ ix.good,?_⟩
    have ep : asValue (omegaAlphabet i) (p.symm ▸ ix.good) = asValue (iterAtom n) ix.good :=
      Subtype.ext (congrArg (canonicalValue 2) p)
    rw [ep,ix.index,eval,ei]

theorem nextLimit_lt_segmentTop : nextLimit < segmentTop := by
  obtain ⟨a,ea⟩ := epsilon_in_range top_power_fixed
  have hi : (ω : O)^ω < segmentTop :=
    ((isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon a)).trans_eq
      ((omega0_opow_epsilon a).trans ea)
  have hw : (ω : O) < segmentTop := ea ▸ omega0_lt_epsilon a
  have hA : IsPrincipal (·+·) segmentTop := top_power_fixed ▸ isPrincipal_add_omega0_opow segmentTop
  exact ((veblen_right_strictMono 1) (hA hi hw)).trans_eq top_epsilon_fixed

def compileOmega : Code → ℕ := compile omegaAlphabet

theorem compileOmega_exact : ExactBelow compileOmega nextLimit := by
  apply compile_from_atoms (nextLimit_lt_segmentTop.trans
    RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer).le
  intro i hi h
  exact omega_atom hi ((veblen_right_strictMono 1).lt_iff_lt.1 h)

theorem covers_nextLimit {x : O} (hx : x < nextLimit) :
    ∃ t : Code, t.Good ∧ eval t = x ∧
      ∃ hc : pattern 2 (compileOmega t), valueIndex (asValue (compileOmega t) hc) = x := by
  obtain ⟨t,hg,he⟩ := represent_below_top x (hx.trans nextLimit_lt_segmentTop)
  exact ⟨t,hg,he,he ▸ compileOmega_exact t hg (he.symm ▸ hx)⟩

#print axioms ExactAtom.succ
#print axioms iterAtom_exact
#print axioms omega_atom
#print axioms compileOmega_exact
#print axioms covers_nextLimit
end LogicUnity.CrossRepo.DotCompilerEpsilonSuccessor
