import LogicUnity.CrossRepo.DotCompilerInverse
import LogicUnity.CrossRepo.RnPhiTwoZero
import LogicUnity.CrossRepo.UnitForestNormalization
import LogicUnity.CrossRepo.RnEncoderUnitForest

/-! The native S_ω atom suffices for the whole next open epsilon band.
For the full φ(2,0) target, supplying exact epsilon atoms is necessary
and sufficient; the serial and power algebra needs no more hypotheses. -/
namespace LogicUnity.CrossRepo.DotCompilerNextBand

open Ordinal OriginalProblems.Patterns Proofs.N61 LogicUnity.TrackA
open RnCanonicalValueLimit EffectiveSelfIndexedEpsilon RnEncoderUnitForest
open UnitForestNormalization DotCompilerSerialAll DotCompilerEpsilonAlphabet DotCompilerEpsCnfIndex
open DotCompilerInverse
open scoped Ordinal
abbrev O := Ordinal.{0}

noncomputable abbrev bandEnd : O := ε_ ((ω : O)^ω+1)

def nextAlphabet (i : Code) : ℕ :=
  if i = edgeIndexSyntax then edgeCode else cnfAlphabet i

theorem next_atom {i : Code} (hg : i.Good) (h : eval i ≤ (ω : O)^ω) :
    ∃ p : pattern 2 (nextAlphabet i),
      valueIndex (asValue (nextAlphabet i) p) = eval (.eps i) := by
  by_cases hi : i = edgeIndexSyntax
  · subst i
    simpa only [nextAlphabet,if_pos rfl,if_true,edgeIndexSyntax_eval,eval] using
      (show ∃ p : pattern 2 edgeCode, valueIndex (asValue edgeCode p) = edge from
        ⟨edge_pattern,edge_index⟩)
  have lt : eval i < (ω : O)^ω := lt_of_le_of_ne h fun e =>
    hi ((semantic_lt_and_eq _ _ hg edgeIndexSyntax_good).2.1 (e.trans edgeIndexSyntax_eval.symm))
  simpa only [nextAlphabet,if_neg hi] using cnf_atom hg lt

theorem alphabet_of_atoms (atom : Code → ℕ) {bound : O}
    (atoms : ∀ i : Code, i.Good → eval (.eps i) < bound →
      ∃ h : pattern 2 (atom i), valueIndex (asValue (atom i) h) = eval (.eps i)) :
    ∀ t : Code, t.Good → eval t < bound → HasAlphabet atom t := by
  intro t
  induction t with
  | zero => exact fun _ _ => trivial
  | eps i _ => exact atoms i
  | node e n r ie ir =>
    intro hG ht
    obtain ⟨he,hr,hp,_,_⟩ := hG
    have h1 : (1 : O) ≤ (n : O) := by exact_mod_cast hp
    have hpow : (ω : O)^eval e ≤ eval (.node e n r) :=
      ((mul_one _).symm.trans_le (mul_le_mul_right h1 _)).trans le_self_add
    exact ⟨ie he ((Ordinal.right_le_opow (eval e) Ordinal.one_lt_omega0).trans_lt
      (hpow.trans_lt ht)), ir hr (le_add_self.trans_lt ht)⟩

theorem bandEnd_lt_segmentTop : bandEnd < segmentTop := by
  obtain ⟨a,ea⟩ := epsilon_in_range top_power_fixed
  have w : (ω : O)^ω < segmentTop :=
    ((isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon a)).trans_eq
      ((omega0_opow_epsilon a).trans ea)
  have upper : (ω : O)^ω + 1 < segmentTop := by
    rw [←ea] at w ⊢
    exact RnSigmaOmegaOmega.add_one_lt_epsilon w
  exact ((isNormal_veblen 1).strictMono upper).trans_eq top_epsilon_fixed

def bandCode : Code → ℕ := compile nextAlphabet

theorem band_exact {t : Code} (hg : t.Good) (hlt : eval t < bandEnd) :
    ∃ h : pattern 2 (bandCode t), valueIndex (asValue (bandCode t) h) = eval t := by
  have A : HasAlphabet nextAlphabet t := by
    apply alphabet_of_atoms nextAlphabet (bound:=bandEnd) _ t hg hlt
    intro i hi li
    apply next_atom hi
    have li' := (veblen_right_strictMono 1).lt_iff_lt.1 li
    exact (Order.lt_add_one_iff).1 li'
  exact compile_correct nextAlphabet t hg A
    (hlt.trans (bandEnd_lt_segmentTop.trans RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer))

theorem band_covers {x : O} (hx : x < bandEnd) :
    ∃ t : Code, t.Good ∧ eval t = x ∧
      ∃ hc : pattern 2 (bandCode t), valueIndex (asValue (bandCode t) hc) = x := by
  obtain ⟨t,hg,he⟩ := represent_below_top x (hx.trans bandEnd_lt_segmentTop)
  exact ⟨t,hg,he,he ▸ band_exact hg (he.symm ▸ hx)⟩

def unitCode (u : U) : ℕ := bandCode (normalizeU u)

theorem unitExact {u : U} (h : U.t u < bandEnd) :
    ∃ hc : pattern 2 (unitCode u), HasValueU 2 u (asValue (unitCode u) hc) := by
  obtain ⟨hc,he⟩ := band_exact (normalizeU_good u) (by rwa [normalizeU_eval])
  exact ⟨hc,(hasValueU_iff _ _).2 (he.trans (normalizeU_eval u))⟩

def ExactBelow (f : Code → ℕ) (B : O) : Prop :=
  ∀ t : Code, t.Good → eval t < B →
    ∃ hc : pattern 2 (f t), valueIndex (asValue (f t) hc) = eval t

def EpsilonAlphabet (atom : Code → ℕ) (B : O) : Prop :=
  ∀ i : Code, i.Good → eval (.eps i) < B →
    ∃ h : pattern 2 (atom i), valueIndex (asValue (atom i) h) = eval (.eps i)

theorem compile_from_atoms {f : Code → ℕ} {B : O} (hB : B ≤ canonicalAnswer 2)
    (hf : EpsilonAlphabet f B) : ExactBelow (compile f) B :=
  fun t hg ht => compile_correct f t hg (alphabet_of_atoms f hf t hg ht) (ht.trans_le hB)

theorem atoms_from_compile {f : Code → ℕ} {B : O} (hf : ExactBelow f B) :
    EpsilonAlphabet (fun i => f (.eps i)) B :=
  fun i hi h => hf (.eps i) hi h

#print axioms next_atom
#print axioms band_exact
#print axioms band_covers
#print axioms unitExact
#print axioms compile_from_atoms
#print axioms atoms_from_compile
end LogicUnity.CrossRepo.DotCompilerNextBand
