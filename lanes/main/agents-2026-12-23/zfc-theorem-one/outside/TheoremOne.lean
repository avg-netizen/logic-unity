import SigmaPath
import LogicUnity.CrossRepo.QiForm
import LogicUnity.CrossRepo.RawValidCallOrder

/-! Not part of our library (needs outside modules, see `zfc-total-f/outside/OutsideBridge.lean`).

"Every valid tape has a rank" as a sentence of second order arithmetic: every non-empty set of numbers has an element none of whose calls lies
in the set; an element is called by e if e is the number of a valid tape and it is the number of one of the tapes called by it.

**`calls_form`**: there is an arithmetical formula for the relation "is called by", and this sentence is true if and only if every valid tape has a
rank. **`ranks_not_provable`**: for every arithmetical formula with this relation, Z₂ with further axioms `HasPath` does not derive the sentence. -/
namespace QiOutside

open LogicUnity LogicUnity.CrossRepo LogicUnity.CrossRepo.BoundedForm LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawMacroLeaves
open LogicUnity.CrossRepo.OmegaLinedSeeds LogicUnity.CrossRepo.RoadCrossRoot.Comp
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Z2BM4.DiagramFormula (N S)

/-- The relation of φ contains the calls of all tapes in the class `K`; `code` assigns tapes to numbers. -/
def HasCallsOn (K : Pat → Prop) (code : ℕ → Option Pat) (φ : FormulaR) : Prop :=
  ∀ e T, code e = some T → K T → ∀ i T', rawStep T i = some T' → ∃ e', code e' = some T' ∧ Rel fullModel φ e' e

/-- The same for all valid tapes. -/
abbrev HasCalls (code : ℕ → Option Pat) (φ : FormulaR) : Prop := HasCallsOn Valid code φ

theorem rank_le {K : Pat → Prop} (closed : ∀ T i T', K T → rawStep T i = some T' → K T') {code : ℕ → Option Pat} {φ : FormulaR}
    (hφ : HasCallsOn K code φ) {T : Pat} {α : Ordinal.{0}} (h : HasRankRaw T α) :
    K T → ∀ e, code e = some T → ∀ a : Acc (Rel fullModel φ) e, α ≤ a.rank := by
  have child : ∀ {T T' : Pat} {i : ℕ}, rawStep T i = some T' → ∀ {β : Ordinal.{0}},
      (K T' → ∀ e, code e = some T' → ∀ a : Acc (Rel fullModel φ) e, β ≤ a.rank) → K T →
      ∀ e, code e = some T → ∀ a : Acc (Rel fullModel φ) e, β < a.rank := by
    intro T T' i st β ih vT e he a
    obtain ⟨e', h1, h2⟩ := hφ e T he vT i T' st
    exact (ih (closed T i T' vT st) e' h1 (a.inv h2)).trans_lt (Acc.rank_lt_of_rel a h2)
  induction h with
  | zero _ => intro _ _ _ _; exact zero_le
  | @del p α c _ ih => intro vT e he a; exact (child (i := 0) (by simp [rawStep, c]) ih vT e he a).le
  | @succ p α c _ ih =>
    intro vT e he a
    exact Order.add_one_le_of_lt (child (i := 0) (by simp [rawStep, c]) ih vT e he a)
  | @lim p f q c hq _ ih =>
    intro vT e he a
    exact Ordinal.iSup_le fun m => (child (i := m) (by simp [rawStep, c, hq]) (ih m) vT e he a).le
  | @trans p q α c hq _ ih => intro vT e he a; exact (child (i := 0) (by simp [rawStep, c, hq]) ih vT e he a).le

/-- **Theorem 1.** A theory that consists of Z₂ and axioms `HasPath` does not derive that the calls of the valid tapes are well-founded: not for any
coding of the tapes by numbers and any arithmetical formula whose relation contains the calls. -/
theorem ranks_not_provable {T : Sentence sig → Prop} (hT : ∀ s, T s → HasPath s) {code : ℕ → Option Pat}
    (onto : ∀ T, Valid T → ∃ e, code e = some T) {φ : FormulaR} (ar : Arithmetic φ) (hφ : HasCalls code φ) :
    ¬ Nonempty (HilbertDerivation (Plus T) [] (sentence φ)) := by
  rintro ⟨D⟩
  obtain ⟨o, ho, bd⟩ := bounded_of_proof hT ar D
  obtain ⟨r, h1, _, h3⟩ := rankWitness_cofinal
  obtain ⟨K, hK⟩ := h3 o ho
  have v : Valid (MatrixTape.rankWitness (K + 2)) := MatrixTape.rankWitness_valid (by omega)
  obtain ⟨e, he⟩ := onto _ v
  obtain ⟨a, ha⟩ := bd e
  exact absurd ((rank_le (fun _ _ _ v st => raw_call_valid v st) hφ (h1 K) v e he a).trans ha) (not_le.2 hK)

/-! ### The sentence -/

theorem tval_full {n : ℕ} (v : Fin n → ℕ) (t : Tm n) : tval (M := fullModel) v t = t.val v := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ia ib => exact congrArg₂ Nat.add ia ib
  | mul a b ia ib => exact congrArg₂ Nat.mul ia ib

/-- A bounded formula, for the numbers. -/
theorem fm_of_bdd {n : ℕ} {R : (Fin n → ℕ) → Prop} (h : Bdd R) : ∃ p : Fm n, ∀ P v, p.holds (M := fullModel) P v ↔ R v := by
  induction h with
  | eq a b => exact ⟨.eq a b, fun P v => by simp only [Fm.holds, tval_full]⟩
  | not _ ih => obtain ⟨p, h⟩ := ih; exact ⟨.neg p, fun P v => not_congr (h P v)⟩
  | and _ _ ih jh => obtain ⟨p, h⟩ := ih; obtain ⟨q, g⟩ := jh; exact ⟨.conj p q, fun P v => and_congr (h P v) (g P v)⟩
  | @ex n R c _ ih =>
    obtain ⟨p, h⟩ := ih
    refine ⟨.neg (.all (.neg (.conj (.neg (.all (.neg (.eq (.add (.var 1) (.var 0)) (.var c.succ.succ))))) p))), fun P v => ?_⟩
    simp only [Fm.holds, not_forall, not_not, h, tval_full]
    refine exists_congr fun x => and_congr ?_ Iff.rfl
    exact ⟨fun ⟨d, e⟩ => Nat.le.intro e, fun h => Nat.le.dest h⟩

theorem fm_of_sg {n : ℕ} {R : (Fin n → ℕ) → Prop} (h : Sg R) : ∃ p : Fm n, ∀ P v, p.holds (M := fullModel) P v ↔ R v := by
  obtain ⟨Q, h, e⟩ := h
  obtain ⟨p, h⟩ := fm_of_bdd h
  exact ⟨.neg (.all (.neg p)), fun P v => by simp only [Fm.holds, not_forall, not_not, h, e]⟩

/-- `e'` is the number of a tape called by the valid tape with the number `e`. -/
def Called (e' e : ℕ) : Prop := ∃ T T' i, QiUnprovable.code e = some T ∧ Valid T ∧ rawStep T i = some T' ∧ e' = Encodable.encode T'

def callFun (q : ℕ × ℕ) : Option ℕ :=
  (QiUnprovable.code q.1).bind fun T => if patternSyntax T = true then (rawStep T q.2).map Encodable.encode else none

theorem callFun_iff {e i e' : ℕ} : callFun (e, i) = some e' ↔
    ∃ T T', QiUnprovable.code e = some T ∧ Valid T ∧ rawStep T i = some T' ∧ e' = Encodable.encode T' := by
  unfold callFun
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨T, h1, h2⟩
    split_ifs at h2 with c
    obtain ⟨T', h3, h4⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨T, T', h1, valid_iff_syntax.2 c, h3, h4.symm⟩
  · rintro ⟨T, T', h1, h2, h3, rfl⟩
    exact ⟨T, h1, by rw [if_pos (valid_iff_syntax.1 h2), h3]; rfl⟩

theorem code_computable : Computable QiUnprovable.code := Computable.decode (α := Pat)

attribute [local irreducible] QiUnprovable.code in
theorem callFun_computable : Computable callFun := by
  have a : Computable fun q : (ℕ × ℕ) × Pat => if patternSyntax q.2 = true then (rawStep q.2 q.1.2).map Encodable.encode else none := by comp
  have b : Computable fun q : ℕ × ℕ => QiUnprovable.code q.1 := code_computable.comp .fst
  exact Computable.option_bind b a.to₂

/-- **"Every valid tape has a rank" is a sentence of the calculus**, with an arithmetical formula for the calls. -/
theorem calls_form : ∃ φ : FormulaR, Arithmetic φ ∧ (∀ e' e : ℕ, Rel fullModel φ e' e ↔ Called e' e) := by
  have pr : Partrec fun q : ℕ × ℕ => (callFun q : Part ℕ) := callFun_computable.ofOption
  have g : Nat.Partrec fun x => (callFun (Nat.unpair x) : Part ℕ) := Partrec.nat_iff.1 (pr.comp Computable.unpair)
  have s : Sg (n := 2) fun v => Called (v 0) (v 1) := by
    refine (((sg_pair (n := 4) (.var 3) (.var 1) (.var 0)).and ((sg_of_partrec g).at 0 2)).ex.ex).of_iff fun v => ?_
    change _ ↔ ∃ i x, Nat.pair (v 1) i = x ∧ v 0 ∈ (callFun (Nat.unpair x) : Part ℕ)
    constructor
    · rintro ⟨T, T', i, h⟩
      refine ⟨i, _, rfl, ?_⟩
      rw [Nat.unpair_pair]
      exact Part.mem_ofOption.2 (callFun_iff.2 ⟨T, T', h⟩)
    · rintro ⟨i, _, rfl, h⟩
      rw [Nat.unpair_pair] at h
      obtain ⟨T, T', h⟩ := callFun_iff.1 (Part.mem_ofOption.1 h)
      exact ⟨T, T', i, h⟩
  obtain ⟨p, hp⟩ := fm_of_sg s
  obtain ⟨φ, h1, h2⟩ := Df.formula (Φ := fun M P v => p.holds (M := M) P v) ⟨p, fun _ _ _ => Iff.rfl⟩
  exact ⟨φ, h1, fun e' e => (h2 fullModel e' e).trans (hp _ _)⟩

/-- The sentence is true exactly if every valid tape has a rank. -/
theorem calls_true {φ : FormulaR} (h : ∀ e' e : ℕ, Rel fullModel φ e' e ↔ Called e' e) :
    (sentence φ).TrueIn fullModel ↔ ∀ T, Valid T → Ranked T := by
  rw [mins_read, mins_full]
  constructor
  · intro acc T vT
    rw [ranked_iff_acc vT]
    obtain ⟨e₀, he⟩ := QiUnprovable.code_onto T
    have key : ∀ e' : ℕ, Acc (Rel fullModel φ) e' → ∀ T, QiUnprovable.code e' = some T → Valid T → Acc (StepR rawStep) T := fun _ a => by
      induction a with
      | intro e _ ih =>
        intro T he vT
        refine ⟨_, fun T' ⟨i, st⟩ => ih (Encodable.encode T' : ℕ) ((h _ _).2 ⟨T, T', i, he, vT, st, rfl⟩) T' (Encodable.encodek T') (raw_call_valid vT st)⟩
    exact key e₀ (acc e₀) T he vT
  · intro ra x
    refine ⟨_, fun y hy => ?_⟩
    obtain ⟨T, T', i, _, vT, st, rfl⟩ := (h _ _).1 hy
    have key : ∀ T, Acc (StepR rawStep) T → Valid T → Acc (Rel fullModel φ) (Encodable.encode T : ℕ) := fun T a => by
      induction a with
      | intro T _ ih =>
        intro vT
        refine ⟨_, fun y hy => ?_⟩
        obtain ⟨T₁, T₂, i, h1, _, st, rfl⟩ := (h _ _).1 hy
        obtain rfl : T = T₁ := Option.some.inj ((Encodable.encodek T).symm.trans h1)
        exact ih T₂ ⟨i, st⟩ (raw_call_valid vT st)
    exact key T' ((ranked_iff_acc (raw_call_valid vT st)).1 (ra T' (raw_call_valid vT st))) (raw_call_valid vT st)

theorem hasCalls_of_called {φ : FormulaR} (h : ∀ e' e : ℕ, Rel fullModel φ e' e ↔ Called e' e) : HasCalls QiUnprovable.code φ :=
  fun e T he vT i T' st => ⟨Encodable.encode T', Encodable.encodek T', (h _ _).2 ⟨T, T', i, he, vT, st, rfl⟩⟩

/-- **There is a sentence of second order arithmetic that is true if and only if every valid tape has a rank, and that is not derivable from Z₂ with
axioms `HasPath`**, in particular not with all true arithmetical sentences (`hasPath_arithmetic`). -/
theorem theorem_one {T : Sentence sig → Prop} (hT : ∀ s, T s → HasPath s) : ∃ φ : FormulaR, Arithmetic φ ∧
    ((sentence φ).TrueIn fullModel ↔ ∀ T, Valid T → Ranked T) ∧ ¬ Nonempty (HilbertDerivation (Plus T) [] (sentence φ)) := by
  obtain ⟨φ, h1, h2⟩ := calls_form
  exact ⟨φ, h1, calls_true h2, ranks_not_provable hT (fun T _ => QiUnprovable.code_onto T) h1 (hasCalls_of_called h2)⟩

/-- **Theorem 1 for Z₂ with all true Σ¹₁ sentences**, for any coding of the tapes and any arithmetical formula whose relation contains the calls. -/
theorem sigma_not_proves {code : ℕ → Option Pat} (onto : ∀ T, Valid T → ∃ e, code e = some T) {φ : FormulaR} (ar : Arithmetic φ)
    (hφ : HasCalls code φ) : ¬ Nonempty (HilbertDerivation (Plus fun s => Sigma11 s ∧ s.TrueIn fullModel) [] (sentence φ)) :=
  ranks_not_provable (fun _ h => hasPath_sigma h.1 h.2) onto ar hφ

/-- **There is a sentence of second order arithmetic that is true if and only if every valid tape has a rank, and that is not derivable from Z₂ with
all true Σ¹₁ sentences as further axioms.** -/
theorem main_ranks : ∃ s : Sentence sig, (s.TrueIn fullModel ↔ ∀ T, Valid T → Ranked T) ∧
    ¬ Nonempty (HilbertDerivation (Plus fun s => Sigma11 s ∧ s.TrueIn fullModel) [] s) := by
  obtain ⟨φ, _, h1, h2⟩ := theorem_one (T := fun s => Sigma11 s ∧ s.TrueIn fullModel) fun _ h => hasPath_sigma h.1 h.2
  exact ⟨sentence φ, h1, h2⟩

/-! ### Two consequences -/

/-- Arithmetical sentences are among the Σ¹₁ sentences here. So in `main_ranks` all true arithmetical sentences may be added, among them "f is total",
if f is total. -/
theorem sigma_of_arithmetic {s : Sentence sig} (h : Arithmetic s) : Sigma11 s := by
  have : ∀ {B F : SortContext sig} (A : Formula sig B F), Arithmetic A → NoSets A := by
    intro B F A
    induction A with
    | falsum | truth | rel => exact fun _ => trivial
    | equal => exact id
    | neg _ ih => exact ih
    | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
    | forallE _ _ ih | existsE _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  exact .base (this s h)

/-- **One tape.** Let the tape T have a rank α that is not less than the ordinal of Z₂ (no such T is known here). Then Z₂ with all true Σ¹₁ sentences
does not derive that the calls in a class K with T, closed under calls, are well-founded; K may consist of the tapes reached from T. -/
theorem one_tape {T : Pat} {α : Ordinal.{0}} (h : HasRankRaw T α) (big : Z2BM4.z2Ordinal ≤ α) {K : Pat → Prop} (hT : K T)
    (closed : ∀ T i T', K T → rawStep T i = some T' → K T') {code : ℕ → Option Pat} {e : ℕ} (he : code e = some T) {φ : FormulaR}
    (ar : Arithmetic φ) (hφ : HasCallsOn K code φ) :
    ¬ Nonempty (HilbertDerivation (Plus fun s => Sigma11 s ∧ s.TrueIn fullModel) [] (sentence φ)) := by
  rintro ⟨D⟩
  obtain ⟨o, ho, bd⟩ := bounded_of_true_sigma ar D
  obtain ⟨a, ha⟩ := bd e
  exact absurd ((big.trans (rank_le closed hφ h hT e he a)).trans ha) (not_le.2 ho)

end QiOutside

#print axioms QiOutside.sigma_of_arithmetic
#print axioms QiOutside.one_tape
