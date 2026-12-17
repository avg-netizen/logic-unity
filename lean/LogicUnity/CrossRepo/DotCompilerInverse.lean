import LogicUnity.CrossRepo.DotCompilerEpsCnfIndex
import LogicUnity.CrossRepo.RnNuExact
import LogicUnity.CrossRepo.RnII3Canonical313
import Mathlib.Data.Nat.Pairing

/-! Effective reverse translation on the initial Carlson index segment.
Equality uses the original finite comparison, not an ordinal oracle. -/
namespace LogicUnity.CrossRepo.DotCompilerInverse

open Ordinal OriginalProblems.Patterns Proofs.N61
open EffectiveSelfIndexedEpsilon RnCanonicalValueLimit
open DotCompilerSerialAll DotCompilerEpsilonAlphabet DotCompilerEpsCnfIndex
open scoped Ordinal
abbrev O := Ordinal.{0}

def edgeCode : ℕ := RnSigmaOmegaBound.sOmegaCode
theorem edge_pattern : pattern 2 edgeCode := RnSigmaOmegaBound.sOmegaCode_pattern
noncomputable abbrev edge : O := ε_ ((ω : O)^ω)

theorem edge_index : valueIndex (asValue edgeCode edge_pattern) = edge := by
  have hR := RnWilken313.presents_rows
  have hn := RnNu.next hR
  exact (RnSigmaExactUnconditional.exact_nu_index hR _ 
    (show IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val}
      (asValue edgeCode edge_pattern) from
    ⟨hn.2.1.1.2, fun w hw => hn.2.1.2 ⟨w.2,hw⟩⟩)).1

def edgeIndexSyntax : Code := .node DotCompilerFiniteEpsAtoms.omegaSyntax 1 .zero
def edgeSyntax : Code := .eps edgeIndexSyntax
theorem edgeIndexSyntax_eval : eval edgeIndexSyntax = (ω : O)^ω := by
  simp [edgeIndexSyntax,eval,DotCompilerFiniteEpsAtoms.omegaSyntax_eval]
theorem edgeIndexSyntax_good : edgeIndexSyntax.Good := by
  change DotCompilerFiniteEpsAtoms.omegaSyntax.Good ∧ True ∧ 0 < (1:ℕ) ∧
    (0:O) < ω^eval DotCompilerFiniteEpsAtoms.omegaSyntax ∧
    ¬ (DotCompilerFiniteEpsAtoms.omegaSyntax.IsAtom ∧ 1=1 ∧ Code.zero=.zero)
  exact ⟨DotCompilerFiniteEpsAtoms.omegaSyntax_good,trivial,by decide,
    opow_pos _ omega0_pos,by simp [DotCompilerFiniteEpsAtoms.omegaSyntax,Code.IsAtom]⟩
theorem edgeSyntax_eval : eval edgeSyntax = edge := by
  exact congrArg (veblen 1) edgeIndexSyntax_eval

def compiled (t : Code) : ℕ :=
  if t = edgeSyntax then edgeCode else compile cnfAlphabet t

theorem compiled_exact {t : Code} (ht : t.Good) (h : eval t ≤ edge) :
    ∃ hc : pattern 2 (compiled t), valueIndex (asValue (compiled t) hc) = eval t := by
  by_cases eq : t = edgeSyntax
  · subst t
    simpa only [compiled,if_pos rfl,if_true,edgeSyntax_eval] using
      (show ∃ hc : pattern 2 edgeCode, valueIndex (asValue edgeCode hc) = edge from
        ⟨edge_pattern,edge_index⟩)
  have lt : eval t < edge := lt_of_le_of_ne h fun hEq =>
    eq ((semantic_lt_and_eq _ _ ht (show edgeSyntax.Good from edgeIndexSyntax_good)).2.1 (hEq.trans edgeSyntax_eval.symm))
  simpa only [compiled,if_neg eq] using compile_below_epsPowOmega ht lt

def encode : Code → ℕ
  | .zero => 0
  | .eps i => 2 * encode i + 1
  | .node e n r => 2 * Nat.pair (encode e) (Nat.pair n (encode r)) + 2

private theorem unpack_right_lt (n : ℕ) (h : 2 ≤ n) :
    (Nat.unpair (Nat.unpair ((n-2)/2)).2).2 < n := by
  have e := (Nat.unpair_right_le _).trans (Nat.unpair_right_le ((n-2)/2))
  omega

private theorem unpack_left_lt (n : ℕ) (h : 2 ≤ n) : 
    (Nat.unpair ((n-2)/2)).1 < n := by
  have e := Nat.unpair_left_le ((n-2)/2)
  omega

def decode (n : ℕ) : Code :=
  if h : n = 0 then .zero else if n % 2 = 1 then
    .eps (decode (n/2)) else
    .node (decode (Nat.unpair ((n-2)/2)).1)
      (Nat.unpair (Nat.unpair ((n-2)/2)).2).1
      (decode (Nat.unpair (Nat.unpair ((n-2)/2)).2).2)
termination_by n
decreasing_by
  · omega
  · exact unpack_left_lt n (by omega)
  · exact unpack_right_lt n (by omega)

theorem decode_encode (t : Code) : decode (encode t) = t := by
  induction t with
  | zero => rw [encode,decode]; rfl
  | eps i ih =>
    rw [encode,decode]
    simp only [dif_neg (by omega : ¬2*encode i+1=0), if_pos (by omega : (2*encode i+1)%2=1),
      show (2*encode i+1)/2=encode i by omega,ih]
  | node e n r he hr =>
    let k := Nat.pair (encode e) (Nat.pair n (encode r))
    change decode (2*k+2) = .node e n r
    rw [decode]
    simp only [dif_neg (by omega : ¬2*k+2=0),if_neg (by omega : ¬(2*k+2)%2=1),
      show (2*k+2-2)/2=k by omega,k,Nat.unpair_pair,he,hr]

def leEdge (c : ℕ) : Bool := RnCarlson313.test (c,edgeCode)

theorem leEdge_iff {c : ℕ} (hc : pattern 2 c) :
    leEdge c = true ↔ valueIndex (asValue c hc) ≤ edge := by
  rw [leEdge,RnII3Canonical313.test_canonical hc edge_pattern,← edge_index]
  exact (valueIndex_le_iff (asValue c hc) (asValue edgeCode edge_pattern)).symm

def matchCode (c : ℕ) (t : Code) : Bool :=
  valid t && !(less edgeSyntax t) &&
  RnCarlson313.test (c,compiled t) && RnCarlson313.test (compiled t,c)

theorem matches_iff {c : ℕ} (hc : pattern 2 c) (t : Code) :
    matchCode c t = true ↔ t.Good ∧ eval t ≤ edge ∧ eval t = valueIndex (asValue c hc) := by
  have cap (ht : t.Good) : less edgeSyntax t = false ↔ eval t ≤ edge := by
    have eq := (semantic_lt_and_eq _ _ (show edgeSyntax.Good from edgeIndexSyntax_good) ht).1
    exact Bool.eq_false_iff.trans (eq.not.trans (edgeSyntax_eval ▸ not_lt))
  have eqv (ht : t.Good) (hd : eval t ≤ edge) :
      RnCarlson313.test (c,compiled t) = true ∧ RnCarlson313.test (compiled t,c) = true ↔
      eval t = valueIndex (asValue c hc) := by
    obtain ⟨p,ep⟩ := compiled_exact ht hd
    rw [RnII3Canonical313.test_canonical hc p,RnII3Canonical313.test_canonical p hc]
    change ((asValue c hc).val ≤ (asValue (compiled t) p).val ∧
      (asValue (compiled t) p).val ≤ (asValue c hc).val) ↔ _
    rw [←valueIndex_le_iff (asValue c hc) (asValue (compiled t) p),
      ←valueIndex_le_iff (asValue (compiled t) p) (asValue c hc),ep]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge,h.le⟩⟩
  simp only [matchCode,Bool.and_eq_true,Bool.not_eq_true',valid_iff]
  constructor
  · rintro ⟨⟨⟨ht,h⟩,a⟩,b⟩
    exact ⟨ht,(cap ht).1 h,(eqv ht ((cap ht).1 h)).1 ⟨a,b⟩⟩
  · rintro ⟨ht,hd,h⟩
    obtain ⟨a,b⟩ := (eqv ht hd).2 h
    exact ⟨⟨⟨ht,(cap ht).2 hd⟩,a⟩,b⟩

def found (c n : ℕ) : Prop := matchCode c (decode n) = true
instance (c : ℕ) : DecidablePred (found c) := fun n => inferInstanceAs
  (Decidable (matchCode c (decode n) = true))

theorem find_exists {c : ℕ} (hc : pattern 2 c) (h : leEdge c = true) :
    ∃ n, found c n := by
  have hb := (leEdge_iff hc).1 h
  obtain hl | he := lt_or_eq_of_le hb
  · obtain ⟨t,ht,et,_⟩ := covers_below_epsPowOmega hl
    refine ⟨encode t,?_⟩
    rw [found,decode_encode]
    exact (matches_iff hc t).2 ⟨ht,et ▸ hb,et⟩
  · refine ⟨encode edgeSyntax,?_⟩
    rw [found,decode_encode]
    exact (matches_iff hc edgeSyntax).2
      ⟨edgeIndexSyntax_good,edgeSyntax_eval.symm ▸ le_rfl,edgeSyntax_eval.trans he.symm⟩

def recover (c : ℕ) (hc : pattern 2 c) : Option Code :=
  if h : leEdge c = true then some (decode (Nat.find (find_exists hc h))) else none

theorem recover_spec {c : ℕ} (hc : pattern 2 c) (t : Code) :
    recover c hc = some t ↔
    t.Good ∧ eval t ≤ edge ∧ eval t = valueIndex (asValue c hc) := by
  have uniq {s : Code} (h : matchCode c s = true) (ht : t.Good)
      (he : eval t = valueIndex (asValue c hc)) : s=t := by
    obtain ⟨hs,_,se⟩ := (matches_iff hc s).1 h
    exact (semantic_lt_and_eq _ _ hs ht).2.1 (se.trans he.symm)
  unfold recover
  split
  · next h =>
    have hf := Nat.find_spec (find_exists hc h)
    change matchCode c (decode (Nat.find (find_exists hc h))) = true at hf
    constructor
    · intro eq
      exact (matches_iff hc t).1 ((Option.some.inj eq) ▸ hf)
    · rintro ⟨ht,_,he⟩
      exact congrArg some (uniq hf ht he)
  · next h =>
    constructor
    · simp
    · rintro ⟨_,ht,he⟩
      exact (h ((leEdge_iff hc).2 (he ▸ ht))).elim

theorem recover_none_iff {c : ℕ} (hc : pattern 2 c) :
    recover c hc = none ↔ edge < valueIndex (asValue c hc) := by
  simp only [recover, dite_eq_right_iff, Option.some_ne_none, imp_false,
    leEdge_iff hc, not_le]

theorem roundtrip {t : Code} (hg : t.Good) (h : eval t ≤ edge)
    (hc : pattern 2 (compiled t)) :
    recover (compiled t) hc = some t := by
  exact (recover_spec hc t).2 ⟨hg,h,(compiled_exact hg h).choose_spec.symm⟩

theorem recover_compare {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d)
    {t u : Code} (ht : recover c hc = some t) (hu : recover d hd = some u) :
    less t u = true ↔ RnCarlson313.test (d,c) = false := by
  obtain ⟨tg,_,te⟩ := (recover_spec hc t).1 ht
  obtain ⟨ug,_,ue⟩ := (recover_spec hd u).1 hu
  rw [(semantic_lt_and_eq _ _ tg ug).1,te,ue]
  have eq : RnCarlson313.test (d,c) = true ↔
      valueIndex (asValue d hd) ≤ valueIndex (asValue c hc) :=
    (RnII3Canonical313.test_canonical hd hc).trans
      (valueIndex_le_iff (asValue d hd) (asValue c hc)).symm
  exact not_le.symm.trans (eq.not.symm.trans Bool.eq_false_iff.symm)

#print axioms edge_index
#print axioms compiled_exact
#print axioms decode_encode
#print axioms leEdge_iff
#print axioms recover_spec
#print axioms recover_none_iff
#print axioms roundtrip
#print axioms recover_compare
end LogicUnity.CrossRepo.DotCompilerInverse
