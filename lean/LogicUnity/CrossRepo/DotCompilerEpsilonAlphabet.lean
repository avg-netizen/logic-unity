import LogicUnity.CrossRepo.DotCompilerOmegaPower
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal

/-! Compose the executable original-code operations on normalized Cantor
terms, treating epsilon atoms as an explicit, individually certified
input alphabet. -/
namespace LogicUnity.CrossRepo.DotCompilerEpsilonAlphabet

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open EffectiveSelfIndexedEpsilon UnitNotationCompilerPowOmega
open DotCompilerSerialAll DotCompilerOmegaPower RnKappaRecursion RnCanonicalValueLimit
open scoped Ordinal

abbrev O := Ordinal.{0}

theorem zero_pattern : pattern 2 pointCode := pointCode_pureR1.1

theorem zero_index : valueIndex (asValue pointCode zero_pattern) = 0 := by
  have h : (0 : O) < canonicalAnswer 2 := zero_lt_canonicalAnswer_two
  have e : asValue pointCode zero_pattern = ⟨lhVal 0,lhVal_mem h⟩ :=
    Subtype.ext (show canonicalValue 2 pointCode = lhVal 0 from
      pointCode_canonicalValue.trans lhVal_zero.symm)
  rw [e,valueIndex_lhVal h]

def repeatAdd (c : ℕ) : ℕ → ℕ
  | 0 => pointCode
  | n+1 => serialAll (repeatAdd c n) c

theorem repeat_pattern {c : ℕ} (hc : pattern 2 c) : ∀ n, pattern 2 (repeatAdd c n)
  | 0 => zero_pattern
  | n+1 => (serialAll_correct (repeat_pattern hc n) hc).1

theorem repeat_index {c : ℕ} (hc : pattern 2 c) (n : ℕ) :
    valueIndex (asValue (repeatAdd c n) (repeat_pattern hc n)) =
      valueIndex (asValue c hc) * (n : O) := by
  induction n with
  | zero => simpa only [repeatAdd,repeat_pattern,Nat.cast_zero,mul_zero] using zero_index
  | succ n ih =>
    rw [Nat.cast_succ,mul_add_one,←ih]
    exact serialAll_index (repeat_pattern hc n) hc

def compile (atom : Code → ℕ) : Code → ℕ
  | .zero => pointCode
  | .eps i => atom i
  | .node e n r => serialAll (repeatAdd (omegaPowerCode (compile atom e)) n) (compile atom r)

/-- Admission asks for witnesses only for the epsilon atoms that occur
in the expression. Index syntax inside the atom is not recursively
compiled: its witness is supplied wholesale. -/
def HasAlphabet (atom : Code → ℕ) : Code → Prop
  | .zero => True
  | .eps i => ∃ h : pattern 2 (atom i), valueIndex (asValue (atom i) h) = eval (.eps i)
  | .node e _ r => HasAlphabet atom e ∧ HasAlphabet atom r

theorem compile_correct (atom : Code → ℕ) : ∀ t : Code, t.Good →
    HasAlphabet atom t → eval t < canonicalAnswer 2 →
    ∃ h : pattern 2 (compile atom t), valueIndex (asValue (compile atom t) h) = eval t := by
  intro t
  induction t with
  | zero => intro _ _ _; exact ⟨zero_pattern,zero_index⟩
  | eps i _ => intro _ hi _; exact hi
  | node e n r ie ir =>
    intro hG hA hT
    obtain ⟨he,hr,hp,_,_⟩ := hG
    have hpowLe : (ω : O)^eval e ≤ eval (.node e n r) := by
      have h1 : (1 : O) ≤ (n : O) := by exact_mod_cast hp
      calc
        (ω : O)^eval e = (ω : O)^eval e * 1 := (mul_one _).symm
        _ ≤ (ω : O)^eval e * n := mul_le_mul_right h1 _
        _ ≤ eval (.node e n r) := le_self_add
    have hpow := hpowLe.trans_lt hT
    have hE := (Ordinal.right_le_opow (eval e) Ordinal.one_lt_omega0).trans_lt hpow
    have hrr : eval r ≤ eval (.node e n r) := le_add_self
    obtain ⟨ec,ev⟩ := ie he hA.1 hE
    obtain ⟨rc,rv⟩ := ir hr hA.2 (hrr.trans_lt hT)
    have good : (ω : O)^valueIndex (asValue (compile atom e) ec) < canonicalAnswer 2 := by
      rwa [ev]
    have powC := (omegaPower_correct ec good).1
    have powV := omegaPower_index ec good
    have mulC := repeat_pattern powC n
    refine ⟨(serialAll_correct mulC rc).1,?_⟩
    have eq := serialAll_index mulC rc
    rw [repeat_index powC n,powV,ev,rv] at eq
    exact eq

theorem comparator_preserved (atom : Code → ℕ) {a b : Code}
    (ha : a.Good) (hb : b.Good) (aa : HasAlphabet atom a) (ab : HasAlphabet atom b)
    (ba : eval a < canonicalAnswer 2) (bb : eval b < canonicalAnswer 2) :
    less a b = true ↔ canonicalValue 2 (compile atom a) < canonicalValue 2 (compile atom b) := by
  obtain ⟨hA,eA⟩ := compile_correct atom a ha aa ba
  obtain ⟨hB,eB⟩ := compile_correct atom b hb ab bb
  rw [(semantic_lt_and_eq a b ha hb).1, ←eA, ←eB]
  exact valueIndex_lt_iff _ _

def firstAlphabet (_ : Code) : ℕ := RnCompositionalCode.serialCode 1 0

private theorem epsZeroCode :
    ∃ h : pattern 2 (firstAlphabet .zero),
      valueIndex (asValue (firstAlphabet .zero) h) = ε_ 0 := by
  have h := RnCompositionalCode.serialCode_pattern (k:=1) (n:=0) (by decide)
  refine ⟨h,?_⟩
  have e : asValue (firstAlphabet .zero) h = RnIndexCalibration.Pv := by
    apply Subtype.ext
    change RnCompositionalCode.value 1 0 = RnSerialCalibration.P
    rw [RnSerialCalibration.value_eq RnWilken313.presents_rows (by decide : 0 < 1) 0,
      RnIndexCalibration.Bw_eq_mul]
    simp
  rw [e,RnIndexCalibration.valueIndex_P]

theorem alphabet_below_epsilon_one : ∀ t : Code, t.Good → eval t < ε_ 1 →
    HasAlphabet firstAlphabet t := by
  intro t
  induction t with
  | zero => exact fun _ _ => trivial
  | eps i _ =>
    intro hg hlt
    have lt : eval i < (1 : O) :=
      (isNormal_veblen 1).strictMono.lt_iff_lt.1 hlt
    have ie : eval i = 0 := by
      by_contra nz
      exact lt.not_ge (Order.one_le_iff_pos.2 (lt_of_le_of_ne zero_le (fun e => nz e.symm)))
    have iz : i = .zero := (semantic_lt_and_eq i .zero hg trivial).2.1 ie
    subst i
    exact epsZeroCode
  | node e n r ie ir =>
    intro hG hlt
    obtain ⟨he,hr,hp,_,_⟩ := hG
    have h1 : (1 : O) ≤ (n : O) := by exact_mod_cast hp
    have hpw : (ω : O)^eval e ≤ eval (.node e n r) :=
      ((mul_one _).symm.trans_le (mul_le_mul_right h1 _)).trans le_self_add
    exact ⟨ie he ((Ordinal.right_le_opow (eval e) Ordinal.one_lt_omega0).trans_lt
      (hpw.trans_lt hlt)), ir hr (le_add_self.trans_lt hlt)⟩

theorem epsilon_one_admitted : ε_ (1 : O) ≤ canonicalAnswer 2 := by
  obtain ⟨a,ea⟩ := epsilon_in_range RnCarlsonRecurrence.canonicalAnswer_two_epsilon
  have a0 : 0 < a := by
    by_contra! no
    have az := le_antisymm no (zero_le (a:=a))
    rw [az] at ea
    exact (lt_canonicalAnswer_of_le_eps0 le_rfl).ne ea
  exact ((isNormal_veblen 1).monotone (Order.one_le_iff_pos.2 a0)).trans_eq ea

theorem compile_first_band {t : Code} (hg : t.Good) (hlt : eval t < ε_ 1) :
    ∃ h : pattern 2 (compile firstAlphabet t),
      valueIndex (asValue (compile firstAlphabet t) h) = eval t :=
  compile_correct firstAlphabet t hg (alphabet_below_epsilon_one t hg hlt)
    (hlt.trans_le epsilon_one_admitted)

theorem covers_first_band {x : O} (hx : x < ε_ 1) :
    ∃ t : Code, t.Good ∧ eval t=x ∧
      ∃ h : pattern 2 (compile firstAlphabet t),
        valueIndex (asValue (compile firstAlphabet t) h) = x := by
  have seg : ε_ (1 : O) < segmentTop := by
    have w : (1 : O) < segmentTop := by
      obtain ⟨a,ea⟩ := epsilon_in_range top_power_fixed
      exact (one_lt_omega0.trans (omega0_lt_epsilon a)).trans_eq ea
    exact ((isNormal_veblen 1).strictMono w).trans_eq top_epsilon_fixed
  obtain ⟨t,hg,e⟩ := represent_below_top x (hx.trans seg)
  exact ⟨t,hg,e,e ▸ compile_first_band hg (e.symm ▸ hx)⟩

#print axioms compile_correct
#print axioms comparator_preserved
#print axioms compile_first_band
#print axioms covers_first_band
end LogicUnity.CrossRepo.DotCompilerEpsilonAlphabet
