import LogicUnity.CrossRepo.RoadWeakBaseChain
import Mathlib.Computability.RE

/-!
# WEAK BASE: ℕ with the computable sets is a model of RCA₀

Simpson, section I.7: the ω-model REC. `computable_model` proves the axioms. A bounded formula whose set parameters are computable has a computable truth value (`Sig0.decidable`); so a Σ⁰₁ formula is
recursively enumerable, and a set that is Σ⁰₁ and Π⁰₁ is computable (Post).
-/

namespace LogicUnity.CrossRepo.WeakBase

/-- ℕ with the computable sets. -/
def recursive : Model.{0} where
  N := ℕ
  sets := {X | ComputablePred fun x => x ∈ X}

theorem comp_iff {α : Type} [Primcodable α] {p : α → Prop} : ComputablePred p ↔ ∃ f : α → Bool, Computable f ∧ ∀ a, f a = true ↔ p a := by
  classical
  constructor
  · rintro ⟨d, h⟩; exact ⟨_, h, fun a => decide_eq_true_iff⟩
  · rintro ⟨f, h, k⟩
    exact ⟨fun _ => Classical.dec _, h.of_eq fun a => by rw [Bool.eq_iff_iff, k, decide_eq_true_iff]⟩

/-- A bounded universal quantifier in front of a computable predicate gives a computable predicate. -/
theorem comp_ball {α : Type} [Primcodable α] {p : α × ℕ → Prop} (h : ComputablePred p) {t : α → ℕ} (k : Computable t) : ComputablePred fun a => ∀ x, x < t a → p (a, x) := by
  obtain ⟨f, cf, hf⟩ := comp_iff.mp h
  refine comp_iff.mpr ⟨fun a => Nat.rec true (fun x b => b && f (a, x)) (t a), ?_, fun a => ?_⟩
  · refine Computable.nat_rec (σ := Bool) (h := fun a q => q.2 && f (a, q.1)) k (Computable.const true) ?_
    exact Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd) (cf.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
  · change (Nat.rec true (fun x b => b && f (a, x)) (t a) : Bool) = true ↔ _
    generalize t a = m
    induction m with
    | zero => exact ⟨fun _ x hx => absurd hx (Nat.not_lt_zero x), fun _ => rfl⟩
    | succ n ih =>
      refine (Bool.and_eq_true_iff.trans (and_congr ih (hf _))).trans ?_
      exact ⟨fun ⟨l, r⟩ x hx => by rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl; exacts [l x hx, r], fun w => ⟨fun x hx => w x (Nat.lt_succ_of_lt hx), w n (Nat.lt_succ_self n)⟩⟩

theorem comp_eq {α : Type} [Primcodable α] {f g : α → ℕ} (h : Computable f) (k : Computable g) : ComputablePred fun a => f a = g a :=
  comp_iff.mpr ⟨_, Primrec.eq.decide.to_comp.comp h k, fun _ => decide_eq_true_iff⟩
theorem comp_lt {α : Type} [Primcodable α] {f g : α → ℕ} (h : Computable f) (k : Computable g) : ComputablePred fun a => f a < g a :=
  comp_iff.mpr ⟨_, Primrec.nat_lt.decide.to_comp.comp h k, fun _ => decide_eq_true_iff⟩

theorem TermFn.computable {n : ℕ} {t : (Fin n → recursive.N) → recursive.N} (h : TermFn recursive t) {α : Type} [Primcodable α] {e : α → Fin n → ℕ} (c : ∀ i, Computable fun a => e a i) : Computable (σ := ℕ) fun a => t (e a) := by
  induction h with
  | var i => exact c i
  | const a => exact Computable.const (σ := ℕ) a
  | add _ _ a b => exact Primrec.nat_add.to_comp.comp a b
  | mul _ _ a b => exact Primrec.nat_mul.to_comp.comp a b

/-- **Bounded formulas with computable parameters are decided by a program.** -/
theorem Sig0.decidable {n : ℕ} {P : (Fin n → recursive.N) → Prop} (h : Sig0 recursive P) {α : Type} [Primcodable α] {e : α → Fin n → ℕ} (c : ∀ i, Computable fun a => e a i) : ComputablePred fun a => P (e a) := by
  induction h generalizing α with
  | eq a b => exact comp_eq (a.computable c) (b.computable c)
  | lt a b => exact comp_lt (a.computable c) (b.computable c)
  | mem X a =>
    obtain ⟨f, cf, hf⟩ := comp_iff.mp X
    exact comp_iff.mpr ⟨_, cf.comp (a.computable c), fun _ => hf _⟩
  | not _ a =>
    obtain ⟨f, cf, hf⟩ := comp_iff.mp (a c)
    exact comp_iff.mpr ⟨_, Primrec.not.to_comp.comp cf, fun x => by simp [← hf]⟩
  | and _ _ a b =>
    obtain ⟨f, cf, hf⟩ := comp_iff.mp (a c)
    obtain ⟨g, cg, hg⟩ := comp_iff.mp (b c)
    exact comp_iff.mpr ⟨_, Primrec.and.to_comp.comp cf cg, fun x => by simp [← hf, ← hg]⟩
  | @ball n t P a _ b =>
    refine comp_ball (p := fun q : α × ℕ => P (Fin.cons q.2 (e q.1))) (b fun i => ?_) (a.computable c)
    refine Fin.cases ?_ (fun j => ?_) i
    exacts [Computable.snd, (c j).comp Computable.fst]

theorem Sig1.re {P : ℕ → Prop} (h : Sig1 recursive fun v : Fin 1 → ℕ => P (v 0)) : REPred P := by
  obtain ⟨θ, b, k⟩ := h
  have d : ComputablePred fun q : ℕ × ℕ => θ (Fin.cons q.2 fun _ => q.1) := b.decidable (e := fun q : ℕ × ℕ => Fin.cons q.2 fun _ => q.1) fun i => by
    refine Fin.cases ?_ (fun j => ?_) i; exacts [Computable.snd, Computable.fst]
  obtain ⟨f, cf, hf⟩ := comp_iff.mp d
  refine (Partrec.dom_re (Partrec.rfind (p := fun a x => Part.some (f (a, x))) cf.partrec)).of_eq fun a => ?_
  refine Iff.trans ?_ (k fun _ => a).symm
  rw [Nat.rfind_dom]
  exact ⟨fun ⟨x, hx, _⟩ => ⟨x, (hf (a, x)).mp (Part.mem_some_iff.mp hx).symm⟩, fun ⟨x, hx⟩ => ⟨x, Part.mem_some_iff.mpr ((hf (a, x)).mpr hx).symm, fun _ => trivial⟩⟩

/-- **ℕ with the computable sets is a model of RCA₀.** -/
instance computable_model : RCA0 recursive where
  succ_ne_zero := Nat.succ_ne_zero
  succ_inj _ _ := Nat.succ.inj
  add_zero := Nat.add_zero
  add_succ := Nat.add_succ
  mul_zero := Nat.mul_zero
  mul_succ := Nat.mul_succ
  not_lt_zero := Nat.not_lt_zero
  lt_succ _ _ := Nat.lt_succ_iff_lt_or_eq
  induction P _ z s x := Nat.rec (motive := P) z s x
  comprehension P h k := by
    refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨Sig1.re h, Sig1.re ?_⟩
    obtain ⟨θ, b, e⟩ := k
    exact ⟨_, b.not, fun v => (not_congr (e v)).trans not_forall⟩

end LogicUnity.CrossRepo.WeakBase
