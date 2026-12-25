import Forms
import OrdinalZ2

/-! Not part of our library (needs outside modules, see `zfc-total-f/outside/OutsideBridge.lean`).

**`bounded_of_proof`**: let φ(y, x) be an arithmetical formula, and let Z₂ with further axioms, each true and of the form "the arithmetical relation χ
has a non-empty set without minimal element", derive the minimum principle for φ. Then the relation of φ on the numbers is well-founded, and
its ranks are bounded by an ordinal below that of Z₂.

Without further axioms this is a corollary of the theorem of the outside project z2_eq_bm4 that a proof of the minimum principle gives a strictly
decreasing map into the matrices below one seed (`Item1IntrinsicSourceRanking.rankClosed`). The further axioms are removed one after another by a
product of relations, an argument of Kreisel. -/
namespace QiOutside

open LogicUnity.CrossRepo.BoundedForm (Tm)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Relation Ordinal
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence externalP)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open YesMetaZFC.BMS.StabilityFrame (GeneratedArray GeneratedStrictDescent)

variable {M : Str}

/-- The relation of φ in a structure. -/
abbrev Rel (M : Str) (φ : FormulaR) (y x : Num M) : Prop := φ.satisfies (Item1ArithmeticRoot.Order.endpoints (N := N) M y x)

/-- Every non-empty set (of the structure) has a minimal element. -/
def Mins (M : Str) (φ : FormulaR) : Prop :=
  ∀ P : Real M, (∃ x, member x P) → ∃ x, member x P ∧ ∀ y, Rel M φ y x → ¬ member y P

theorem mins_read (φ : FormulaR) (M : Str) : (sentence φ).TrueIn M ↔ Mins M φ :=
  (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership φ M).symm.trans
    (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership φ M)

/-- In the standard structure: well-founded. -/
theorem mins_full (φ : FormulaR) : Mins fullModel φ ↔ ∀ x : ℕ, Acc (Rel fullModel φ) x := by
  constructor
  · intro h x
    by_contra no
    obtain ⟨x, h1, h2⟩ := h (fun x => ¬ Acc (Rel fullModel φ) x) ⟨x, no⟩
    exact h1 ⟨_, fun y hy => not_not.1 (h2 y hy)⟩
  · rintro h P ⟨x, hx⟩
    induction h x with
    | intro x _ ih =>
      by_cases c : ∃ y, Rel fullModel φ y x ∧ member (M := fullModel) y P
      · obtain ⟨y, h1, h2⟩ := c; exact ih y h1 h2
      · exact ⟨x, hx, fun y h1 h2 => c ⟨y, h1, h2⟩⟩

/-- Well-founded, with ranks bounded by an ordinal below that of Z₂. -/
def Bounded (R : ℕ → ℕ → Prop) : Prop := ∃ o < Z2BM4.z2Ordinal, ∀ x, ∃ h : Acc R x, h.rank ≤ o

theorem bounded_of_map {R : ℕ → ℕ → Prop} (f : ℕ → GeneratedArray) (s : GeneratedArray) (h1 : ∀ x, GeneratedStrictDescent (f x) s)
    (h2 : ∀ {x y}, R y x → GeneratedStrictDescent (f y) (f x)) : Bounded R := by
  letI : IsWellOrder GeneratedArray GeneratedStrictDescent := generated_iso.toRelEmbedding.isWellOrder
  refine ⟨typein GeneratedStrictDescent s, ?_, fun x => ?_⟩
  · have : Z2BM4.z2Ordinal = type GeneratedStrictDescent := Z2BM4.z2_eq_bm4
    rw [this]; exact typein_lt_type _ _
  · have acc : ∀ x, Acc R x := fun x => by
      have : ∀ a, ∀ x, f x = a → Acc R x := fun a => by
        induction a using (IsWellFounded.wf : WellFounded GeneratedStrictDescent).induction with
        | _ a ih => rintro x rfl; exact ⟨_, fun y hy => ih _ (h2 hy) y rfl⟩
      exact this _ x rfl
    have key : ∀ x, ∀ h : Acc R x, h.rank ≤ typein GeneratedStrictDescent (f x) := fun x h => by
      induction h with
      | intro x hx ih =>
        rw [Acc.rank_eq]
        exact Ordinal.iSup_le fun ⟨y, hy⟩ => Order.succ_le_of_lt ((ih y hy).trans_lt ((typein_lt_typein _).2 (h2 hy)))
    exact ⟨acc x, (key x _).trans ((typein_lt_typein _).2 (h1 x)).le⟩

/-- **From a proof in Z₂.** -/
theorem bounded_of_derivation {φ : FormulaR} (ar : Arithmetic φ) (D : HilbertDerivation Z2 [] (sentence φ)) : Bounded (Rel fullModel φ) := by
  let cmd := Item1IntrinsicZ2Ranking.closedCommand ar D (R := Rel fullModel φ) fun _ _ h => h
  obtain ⟨f, h1, h2⟩ := Item1IntrinsicSourceRanking.rankClosed Z2BM4.bm4WellOrdered
    Item1IntrinsicDescriptorHeap.fullSupply externalP (Item1IntrinsicZ2Ranking.proofCap ar D) _ cmd.1 cmd.2
  exact bounded_of_map f _ h1 h2

/-- The product of two relations, on pairs. -/
theorem product {φ χ : FormulaR} (h1 : Arithmetic φ) (h2 : Arithmetic χ) : ∃ ψ : FormulaR, Arithmetic ψ ∧ ∀ (M : Str) (z w : Num M),
    Rel M ψ z w ↔ ∃ y t x s, z = pair y t ∧ w = pair x s ∧ Rel M φ y x ∧ Rel M χ t s := by
  obtain ⟨ψ, h, h3⟩ := (((df_eq (.var 4) (tpair (.var 3) (.var 2))).and ((df_eq (.var 5) (tpair (.var 1) (.var 0))).and
    ((df_formula h1 (.var 3) (.var 1)).and (df_formula h2 (.var 2) (.var 0))))).ex.ex.ex.ex : Df (n := 2) _).formula
  exact ⟨ψ, h, fun M z w => (h3 M z w).trans Iff.rfl⟩

/-- **Kreisel's step.** True axioms "χ has a non-empty set without minimal element" do not help. -/
theorem bounded_of_entails (l : List FormulaR) : (∀ χ ∈ l, Arithmetic χ ∧ ¬ Mins fullModel χ) → ∀ φ : FormulaR, Arithmetic φ →
    (∀ M : Str, Theory.Models M Z2 → (∀ χ ∈ l, ¬ Mins M χ) → Mins M φ) → Bounded (Rel fullModel φ) := by
  induction l with
  | nil =>
    intro _ φ ar h
    exact bounded_of_derivation ar (Z2BM4.NativeCompleteness.derive fun M hM => (mins_read φ M).2 (h M hM (by simp)))
  | cons χ l ih =>
    intro hl φ ar h
    obtain ⟨arχ, noχ⟩ := hl χ (by simp)
    obtain ⟨ψ, arψ, hψ⟩ := product ar arχ
    obtain ⟨o, ho, bd⟩ := ih (fun χ' h => hl χ' (List.mem_cons_of_mem _ h)) ψ arψ fun M hM hl' P ⟨w, hw⟩ => by
      by_cases c : Mins M χ
      · obtain ⟨Q, hQ⟩ := (((df_mem (tpair (.var 0) (.var 1))).ex : Df (n := 4) _)).set hM P (zero M) (zero M) (zero M)
        have hQ : ∀ s, member s Q ↔ ∃ x, member (pair x s) P := hQ
        by_cases e : ∃ s, member s Q
        · obtain ⟨s, h1, h2⟩ := c Q e
          obtain ⟨x, hx⟩ := (hQ s).1 h1
          refine ⟨_, hx, fun z hz hzP => ?_⟩
          obtain ⟨y, t, x', s', rfl, e, _, r⟩ := (hψ M _ _).1 hz
          obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM e
          exact h2 t r ((hQ t).2 ⟨y, hzP⟩)
        · refine ⟨w, hw, fun z hz _ => ?_⟩
          obtain ⟨_, _, x, s, _, rfl, _⟩ := (hψ M _ _).1 hz
          exact e ⟨s, (hQ s).2 ⟨x, hw⟩⟩
      · have m := h M hM fun χ' h' => by
          rcases List.mem_cons.1 h' with rfl | h'
          · exact c
          · exact hl' χ' h'
        obtain ⟨Q, hQ⟩ := (((df_mem (tpair (.var 1) (.var 0))).ex : Df (n := 4) _)).set hM P (zero M) (zero M) (zero M)
        have hQ : ∀ x, member x Q ↔ ∃ s, member (pair x s) P := hQ
        by_cases e : ∃ x, member x Q
        · obtain ⟨x, h1, h2⟩ := m Q e
          obtain ⟨s, hs⟩ := (hQ x).1 h1
          refine ⟨_, hs, fun z hz hzP => ?_⟩
          obtain ⟨y, t, x', s', rfl, e, r, _⟩ := (hψ M _ _).1 hz
          obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM e
          exact h2 y r ((hQ y).2 ⟨t, hzP⟩)
        · refine ⟨w, hw, fun z hz _ => ?_⟩
          obtain ⟨_, _, x, s, _, rfl, _⟩ := (hψ M _ _).1 hz
          exact e ⟨x, (hQ x).2 ⟨s, hw⟩⟩
    -- a set without minimal element for χ
    simp only [Mins, not_forall] at noχ
    obtain ⟨P, ⟨s₀, hs₀⟩, no⟩ := noχ
    have next : ∀ s, member (M := fullModel) s P → ∃ t, Rel fullModel χ t s ∧ member (M := fullModel) t P := fun s hs => by
      by_contra c
      exact no ⟨s, hs, fun y h1 h2 => c ⟨y, h1, h2⟩⟩
    have key : ∀ w, ∀ hw : Acc (Rel fullModel ψ) w, ∀ x s : Num fullModel, w = pair x s → member (M := fullModel) s P →
        ∃ h : Acc (Rel fullModel φ) x, h.rank ≤ hw.rank := fun w hw => by
      induction hw with
      | intro w hw ih =>
        intro x s e hs
        obtain ⟨t, h1, h2⟩ := next s hs
        have sub : ∀ y, Rel fullModel φ y x → ∃ h : Acc (Rel fullModel φ) y, h.rank < (Acc.intro w hw).rank := fun y hy => by
          have r : Rel fullModel ψ (pair y t) w := (hψ _ _ _).2 ⟨y, t, x, s, rfl, e, hy, h1⟩
          obtain ⟨h, g⟩ := ih _ r y t rfl h2
          exact ⟨h, g.trans_lt (Acc.rank_lt_of_rel _ r)⟩
        refine ⟨⟨_, fun y hy => (sub y hy).1⟩, ?_⟩
        rw [Acc.rank_eq]
        exact Ordinal.iSup_le fun ⟨y, hy⟩ => Order.succ_le_of_lt (sub y hy).2
    refine ⟨o, ho, fun x => ?_⟩
    obtain ⟨h1, h2⟩ := bd (pair (M := fullModel) x s₀)
    obtain ⟨h3, h4⟩ := key _ h1 x s₀ rfl hs₀
    exact ⟨h3, h4.trans h2⟩

/-! ### Further axioms -/

/-- Z₂ with the sentences of a class as further axioms. -/
def Plus (T : Sentence sig → Prop) : Theory sig := fun s => Z2 s ∨ T s

theorem plus_mono {T T' : Sentence sig → Prop} (h : ∀ s, T s → T' s) {F} {φ : OpenFormula sig F} (D : HilbertDerivation (Plus T) F φ) :
    Nonempty (HilbertDerivation (Plus T') F φ) := by
  induction D with
  | logical_axiom a => exact ⟨.logical_axiom a⟩
  | theory_axiom a => exact ⟨.theory_axiom (a.imp_right (h _))⟩
  | modus_ponens _ _ i j => obtain ⟨i⟩ := i; obtain ⟨j⟩ := j; exact ⟨.modus_ponens i j⟩
  | forall_generalization _ i => obtain ⟨i⟩ := i; exact ⟨.forall_generalization i⟩
  | free_strengthening _ i => obtain ⟨i⟩ := i; exact ⟨.free_strengthening i⟩
  | free_substitution s _ i => obtain ⟨i⟩ := i; exact ⟨.free_substitution s i⟩

/-- A derivation uses finitely many axioms. -/
theorem finite_plus {T : Sentence sig → Prop} {F} {φ : OpenFormula sig F} (D : HilbertDerivation (Plus T) F φ) :
    ∃ l : List (Sentence sig), (∀ s ∈ l, T s) ∧ Nonempty (HilbertDerivation (Plus (· ∈ l)) F φ) := by
  induction D with
  | logical_axiom a => exact ⟨[], by simp, ⟨.logical_axiom a⟩⟩
  | @theory_axiom _ s a =>
    rcases a with a | a
    · exact ⟨[], by simp, ⟨.theory_axiom (.inl a)⟩⟩
    · exact ⟨[s], by simpa using a, ⟨.theory_axiom (.inr (by simp))⟩⟩
  | modus_ponens _ _ i j =>
    obtain ⟨l, hl, ⟨i⟩⟩ := i; obtain ⟨l', hl', ⟨j⟩⟩ := j
    obtain ⟨i⟩ := plus_mono (T' := (· ∈ l ++ l')) (fun s h => List.mem_append_left _ h) i
    obtain ⟨j⟩ := plus_mono (T' := (· ∈ l ++ l')) (fun s h => List.mem_append_right _ h) j
    exact ⟨l ++ l', fun p hp => (List.mem_append.1 hp).elim (hl p) (hl' p), ⟨.modus_ponens i j⟩⟩
  | forall_generalization _ i => obtain ⟨l, hl, ⟨i⟩⟩ := i; exact ⟨l, hl, ⟨.forall_generalization i⟩⟩
  | free_strengthening _ i => obtain ⟨l, hl, ⟨i⟩⟩ := i; exact ⟨l, hl, ⟨.free_strengthening i⟩⟩
  | free_substitution s _ i => obtain ⟨l, hl, ⟨i⟩⟩ := i; exact ⟨l, hl, ⟨.free_substitution s i⟩⟩

/-- `s` is true and follows in Z₂ from a true sentence "the arithmetical relation χ has a non-empty set without minimal element". -/
def HasPath (s : Sentence sig) : Prop :=
  ∃ χ : FormulaR, Arithmetic χ ∧ ¬ Mins fullModel χ ∧ ∀ M : Str, Theory.Models M Z2 → ¬ Mins M χ → s.TrueIn M

/-- **A proof of the minimum principle bounds the ranks below the ordinal of Z₂.** -/
theorem bounded_of_proof {T : Sentence sig → Prop} (hT : ∀ s, T s → HasPath s) {φ : FormulaR} (ar : Arithmetic φ)
    (D : HilbertDerivation (Plus T) [] (sentence φ)) : Bounded (Rel fullModel φ) := by
  obtain ⟨l, hl, ⟨D⟩⟩ := finite_plus D
  have hl' : ∀ s ∈ l, HasPath s := fun s h => hT s (hl s h)
  choose χ h1 h2 h3 using hl'
  refine bounded_of_entails (l.attach.map fun s => χ s.1 s.2) ?_ φ ar fun M hM no => ?_
  · intro χ' h
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 h
    exact ⟨h1 _ _, h2 _ _⟩
  · refine (mins_read φ M).1 (D.sound (M := M) ?_ Env.empty)
    rintro s (h | h)
    · exact hM s h
    · exact h3 s h M hM (no _ (List.mem_map.2 ⟨⟨s, h⟩, List.mem_attach _ _, rfl⟩))

/-- A true arithmetical sentence is such an axiom. -/
theorem hasPath_arithmetic {s : Sentence sig} (ar : Arithmetic s) (h : s.TrueIn fullModel) : HasPath s := by
  obtain ⟨p, hp⟩ := df_of_arithmetic s ar (n := 2) (fun x => nomatch x) (fun x => nomatch x)
  have : Df (n := 2) fun M _ _ => s.TrueIn M := ⟨p, fun M P v => hp M P v Env.empty ⟨fun x => (nomatch x), fun x => (nomatch x)⟩⟩
  obtain ⟨χ, h1, h2⟩ := this.formula
  refine ⟨χ, h1, fun m => ?_, fun M hM no => ?_⟩
  · obtain ⟨x, _, hx⟩ := m (fun _ => True) ⟨(0 : ℕ), trivial⟩
    exact hx x ((h2 _ _ _).2 h) trivial
  · by_contra c
    exact no fun P ⟨x, hx⟩ => ⟨x, hx, fun y hy => (c ((h2 M y x).1 hy)).elim⟩

end QiOutside

#print axioms QiOutside.bounded_of_proof
