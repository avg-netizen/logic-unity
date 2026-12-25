import OutsideBridge
import FiniteSearch
import Z2Controlled
import Z2BM4.Converse.MatrixWellOrder

/-! Not part of our library (see `OutsideBridge.lean`).

**`Z2_not_proves`**: let `C` be a bounded formula in the language of arithmetic such that `C(a, b)` implies, for the numbers, that b bounds the
values f(T, m) of Qi's function for all tapes `T` with code `≤ a` and all `m ≤ a`. Then Z₂ does not prove `∀ a ∃ b C(a, b)`.
**`true_not_proves`**: nor does Z₂ with all true sentences `∀ z p(z)`, `p` bounded, as additional axioms.

From the outside projects: the calculus and Z₂ (Goucher, z2_eq_bm4, fd800ecc), completeness and soundness for it, the minimum principle for a search
(`minimumProof`) and the certificate that a proof of it gives (`certificate_of_proof`; both hzyhhzy, laver-table-results, e293216d). From us:
that there is no certificate, with everything on f and on matrices that this needs. -/
namespace QiOutside

open LogicUnity.CrossRepo
open LaverZ2.Search YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N)
open Z2BM4.DiagramColumns (Num zero succ)

/-- `C(a, b)` for the numbers. -/
abbrev Holds (C : Pred) (a b : ℕ) : Prop := Cert (M := fullModel) C a b

def square : LaverZ2.CompilerBounds.NatPolynomial := .add (.mul .input .input) .input

/-- A proof in Z₂ that the search for `C` ends gives a certificate for the search. -/
theorem certificate (C : Pred) (D : HilbertDerivation Z2 [] (universal C)) :
    QiUnprovable.Certified (QiUnprovable.SearchEdge (Holds C)) fun z => z * z + z := by
  have h := LaverZ2.CompilerComparison.certificate_of_proof Z2BM4.RowReflection.matrixWellOrder.wellFounded
    (edgeFormula C 1) (edge_arithmetic C 1) (Edge (M := fullModel) C 1)
    (fun y x h => (edge_read (M := fullModel) C 1 y x).mpr h) (fun m y x _ hy _ => edge_guard C 1 m y x hy) (minimumProof C 1 D) square
  obtain ⟨M, s, n₀, h⟩ := certified h
  refine QiUnprovable.CertifiedN.certified ⟨M, s, n₀, ?_⟩
  intro n hn a L h1 h2
  refine h n hn a L h1 fun i hi => ?_
  obtain ⟨k, hk, j, hj, e1, e2, no⟩ := h2 i hi
  refine ⟨k, (standard_le _ _).2 hk, j, (standard_le _ _).2 hj, e1, e2, ?_⟩
  rintro ⟨c, hc, ok, _⟩
  exact no ⟨c, (standard_le _ _).1 hc, ok⟩

/-- **Z₂ does not prove the bounds of Qi's f.** -/
theorem Z2_not_proves (C : Pred) (hC : QiUnprovable.BoundsF QiUnprovable.code (Holds C)) :
    ¬ Nonempty (HilbertDerivation Z2 [] (universal C)) := by
  rintro ⟨D⟩
  exact QiUnprovable.no_certificate (fun T _ => QiUnprovable.code_onto T) hC (certificate C D)

/-! ### True Π⁰₁ sentences as axioms -/

/-- `∀ z p(z)`; the other free variables of `p` are 0. -/
def allSentence (p : Pred) : Sentence sig := .forallE N (certAt p (.bvar .here) zeroT)

theorem all_read (p : Pred) (M : Structure.{0,0,0,0} sig) : (allSentence p).TrueIn M ↔ ∀ z : Num M, Cert p z (zero M) :=
  forall_congr' fun _ => cert_read ..

/-- Z₂ with the axioms `∀ z p(z)` for the `p` in a class. -/
def With (S : Pred → Prop) : Theory sig := fun s => Z2 s ∨ ∃ p, S p ∧ s = allSentence p

/-- Z₂ with all true sentences `∀ z p(z)`, `p` bounded. -/
def TrueZ2 : Theory sig := With fun p => ∀ z : ℕ, Holds p z 0

theorem HilbertDerivation.mono {T T' : Theory sig} (h : ∀ s, T s → T' s) {F} {φ : OpenFormula sig F} (D : HilbertDerivation T F φ) :
    Nonempty (HilbertDerivation T' F φ) := by
  induction D with
  | logical_axiom a => exact ⟨.logical_axiom a⟩
  | theory_axiom a => exact ⟨.theory_axiom (h _ a)⟩
  | modus_ponens _ _ i j => obtain ⟨i⟩ := i; obtain ⟨j⟩ := j; exact ⟨.modus_ponens i j⟩
  | forall_generalization _ i => obtain ⟨i⟩ := i; exact ⟨.forall_generalization i⟩
  | free_strengthening _ i => obtain ⟨i⟩ := i; exact ⟨.free_strengthening i⟩
  | free_substitution s _ i => obtain ⟨i⟩ := i; exact ⟨.free_substitution s i⟩

/-- A derivation uses finitely many axioms. -/
theorem finite_axioms {S : Pred → Prop} {F} {φ : OpenFormula sig F} (D : HilbertDerivation (With S) F φ) :
    ∃ l : List Pred, (∀ p ∈ l, S p) ∧ Nonempty (HilbertDerivation (With (· ∈ l)) F φ) := by
  induction D with
  | logical_axiom a => exact ⟨[], by simp, ⟨.logical_axiom a⟩⟩
  | theory_axiom a =>
    rcases a with a | ⟨p, hp, e⟩
    · exact ⟨[], by simp, ⟨.theory_axiom (.inl a)⟩⟩
    · exact ⟨[p], by simpa using hp, ⟨.theory_axiom (.inr ⟨p, by simp, e⟩)⟩⟩
  | modus_ponens _ _ i j =>
    obtain ⟨l, hl, ⟨i⟩⟩ := i; obtain ⟨l', hl', ⟨j⟩⟩ := j
    obtain ⟨i⟩ := HilbertDerivation.mono (T' := With (· ∈ l ++ l'))
      (fun s h => h.imp_right fun ⟨p, hp, e⟩ => ⟨p, List.mem_append_left _ hp, e⟩) i
    obtain ⟨j⟩ := HilbertDerivation.mono (T' := With (· ∈ l ++ l'))
      (fun s h => h.imp_right fun ⟨p, hp, e⟩ => ⟨p, List.mem_append_right _ hp, e⟩) j
    exact ⟨l ++ l', fun p hp => (List.mem_append.1 hp).elim (hl p) (hl' p), ⟨.modus_ponens i j⟩⟩
  | forall_generalization _ i => obtain ⟨l, hl, ⟨i⟩⟩ := i; exact ⟨l, hl, ⟨.forall_generalization i⟩⟩
  | free_strengthening _ i => obtain ⟨l, hl, ⟨i⟩⟩ := i; exact ⟨l, hl, ⟨.free_strengthening i⟩⟩
  | free_substitution s _ i => obtain ⟨l, hl, ⟨i⟩⟩ := i; exact ⟨l, hl, ⟨.free_substitution s i⟩⟩

def conjAll : List Pred → Pred
  | [] => .eq .zero .zero
  | p :: l => .conj p (conjAll l)

theorem conjAll_holds {M : Structure.{0,0,0,0} sig} (v : ℕ → Num M) (l : List Pred) : (conjAll l).holds v ↔ ∀ p ∈ l, p.holds v := by
  induction l with
  | nil => simp [conjAll, Pred.holds]
  | cons p l ih => simp [conjAll, Pred.holds, ih]

/-- `C(a, b)` or some `z ≤ b` with not `q(z)`. -/
def orFails (C q : Pred) : Pred := .neg (.conj (.neg C) (.neg (.ex 0 1 (.ex 1 2 (.neg q)))))

theorem le_zero {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2) {x : Num M} (h : le x (zero M)) : x = zero M := by
  obtain ⟨d, e⟩ := h
  have pred : d = zero M ∨ ∃ k, d = succ k := hM _ .predecessor d
  rcases pred with rfl | ⟨k, rfl⟩
  · exact (hM _ .addZero x).symm.trans e
  · exact absurd ((hM _ .addSucc x k).symm.trans e) (hM _ .nonzero _)

theorem orFails_holds {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2) (C q : Pred) (a b : Num M) :
    Cert (orFails C q) a b ↔ Cert C a b ∨ ∃ z, le z b ∧ ¬ Cert q z (zero M) := by
  have e : ∀ z : Num M, update (update (slots (zero M) a b) 0 z) 1 (zero M) = slots (zero M) z (zero M) := fun z => by
    funext j; rcases j with _ | _ | j <;> simp [update, slots]
  have in2 : ∀ z : Num M, (∃ x, le x (update (slots (zero M) a b) 0 z 2) ∧
      ¬ q.holds (update (update (slots (zero M) a b) 0 z) 1 x)) ↔ ¬ Cert q z (zero M) := fun z => by
    have c : update (slots (zero M) a b) 0 z 2 = zero M := by simp [update, slots]
    rw [c]
    constructor
    · rintro ⟨x, hx, h⟩; rw [le_zero hM hx, e] at h; exact h
    · intro h; exact ⟨zero M, ⟨zero M, hM _ .addZero _⟩, by rw [e]; exact h⟩
  have : Cert (orFails C q) a b ↔ ¬ (¬ C.holds (slots (zero M) a b) ∧ ¬ ∃ z, le z b ∧ ∃ x, le x (update (slots (zero M) a b) 0 z 2) ∧
      ¬ q.holds (update (update (slots (zero M) a b) 0 z) 1 x)) := Iff.rfl
  rw [this]
  simp only [in2]
  change ¬ (¬ Cert C a b ∧ _) ↔ _
  rw [not_and_or, not_not, not_not]

/-- **Z₂ with all true sentences `∀ z p(z)`, `p` bounded, does not prove the bounds of Qi's f.** -/
theorem true_not_proves (C : Pred) (hC : QiUnprovable.BoundsF QiUnprovable.code (Holds C)) :
    ¬ Nonempty (HilbertDerivation TrueZ2 [] (universal C)) := by
  rintro ⟨D⟩
  obtain ⟨l, hl, ⟨D⟩⟩ := finite_axioms D
  refine Z2_not_proves (orFails C (conjAll l)) (fun a b h => hC a b ?_) ⟨Z2BM4.NativeCompleteness.derive fun M hM => ?_⟩
  · rcases (orFails_holds fullModel_models C _ a b).1 h with h | ⟨z, _, hz⟩
    · exact h
    · exact absurd ((conjAll_holds _ l).2 fun p hp => hl p hp z) hz
  · rw [universal_read]
    intro a
    by_cases all : ∀ z : Num M, Cert (conjAll l) z (zero M)
    · have models : Theory.Models M (With (· ∈ l)) := by
        rintro s (h | ⟨p, hp, rfl⟩)
        · exact hM s h
        · exact (all_read p M).2 fun z => (conjAll_holds _ l).1 (all z) p hp
      obtain ⟨b, hb⟩ := (universal_read C M).1 (D.sound models Env.empty) a
      exact ⟨b, (orFails_holds hM C _ a b).2 (.inl hb)⟩
    · obtain ⟨z, hz⟩ := not_forall.1 all
      exact ⟨z, (orFails_holds hM C _ a z).2 (.inr ⟨z, ⟨zero M, hM _ .addZero _⟩, hz⟩)⟩

end QiOutside

#print axioms QiOutside.Z2_not_proves
#print axioms QiOutside.true_not_proves
