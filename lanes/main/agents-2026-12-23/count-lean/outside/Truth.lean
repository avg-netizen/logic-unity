import CountGoal
import ModelChains

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**True arithmetic may be assumed, and moved to a model.** For a structure M for the language of second order arithmetic:

* `Tru M`: each sentence with number quantifiers only that is true in ℕ is true in M;
* `guard_of_true`: what holds in all models of `theory n` with `Tru` holds in all models of `theory n` that satisfy one true arithmetical sentence;
* `sr M R`, `sf₁ M F`, `sf₂ M F`: an arithmetical relation R, a function F on ℕ, read in M;
* `Q`: "these two statements, one on ℕ and one on M, are given by one formula", with a rule for each connective, and `Q.transfer`. The tactic
  `transfer h` proves a statement on M from the statement h on ℕ. -/
namespace QiOutside

open LogicUnity.CrossRepo.BoundedForm (Tm)
open LogicUnity.Strength (HasType)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open LaverZ2.Search (add mul)
open BMSBounds (theory)
open BMSBounds.RealSubmodel (Family)

variable {M : Str} {n m k : ℕ}

/-! ### 1. All true arithmetical sentences at once -/

abbrev noSet (M : Str) : Num M → Prop := fun _ => False

/-- Each true sentence with number quantifiers only is true in M. -/
class Tru (M : Str) : Prop where
  out : ∀ p : Fm 0, p.holds (noSet fullModel) (Fin.elim0 : Fin 0 → ℕ) → p.holds (noSet M) (Fin.elim0 : Fin 0 → Num M)

/-- The sentence. -/
def Fm.sen (p : Fm 0) : Sentence sig := p.write none Fin.elim0

theorem Fm.sen_read (p : Fm 0) (M : Str) : p.sen.TrueIn M ↔ p.holds (noSet M) (Fin.elim0 : Fin 0 → Num M) := by
  refine (p.read none Fin.elim0 (Env.empty (M := M))).trans (Iff.of_eq ?_)
  congr 1
  funext i; exact i.elim0

/-- The conjunction of a list. -/
def Fm.big : List (Fm 0) → Fm 0
  | [] => .eq .zero .zero
  | p :: l => .conj p (big l)

theorem Fm.big_holds (P : Num M → Prop) (v : Fin 0 → Num M) (l : List (Fm 0)) : (Fm.big l).holds P v ↔ ∀ p ∈ l, p.holds P v := by
  induction l with
  | nil => simp [Fm.big, Fm.holds]
  | cons p l ih => simp only [Fm.big, Fm.holds, ih, List.forall_mem_cons]

def TrueS (p : Fm 0) : Prop := p.holds (noSet fullModel) (Fin.elim0 : Fin 0 → ℕ)

/-- `theory n` with the sentences of X. -/
def WithS (n : ℕ) (X : Fm 0 → Prop) : Theory sig := fun a => theory n a ∨ ∃ p, X p ∧ a = p.sen

/-- A derivation uses only finitely many of the added axioms. -/
theorem finite_use {X : Fm 0 → Prop} {F : SortContext sig} {φ : OpenFormula sig F} (d : HilbertDerivation (WithS n X) F φ) :
    ∃ l : List (Fm 0), (∀ p ∈ l, X p) ∧ Nonempty (HilbertDerivation (WithS n (· ∈ l)) F φ) := by
  have mono : ∀ {l l' : List (Fm 0)}, (∀ p ∈ l, p ∈ l') → ∀ {a}, WithS n (· ∈ l) a → WithS n (· ∈ l') a := fun h _ g =>
    g.imp id fun ⟨p, a, b⟩ => ⟨p, h p a, b⟩
  induction d with
  | logical_axiom h => exact ⟨[], by simp, ⟨.logical_axiom h⟩⟩
  | theory_axiom h =>
    rcases h with h | ⟨p, h, e⟩
    · exact ⟨[], by simp, ⟨.theory_axiom (.inl h)⟩⟩
    · exact ⟨[p], by simpa using h, ⟨.theory_axiom (.inr ⟨p, by simp, e⟩)⟩⟩
  | modus_ponens _ _ ih jh =>
    obtain ⟨l, hl, ⟨d⟩⟩ := ih
    obtain ⟨l', hl', ⟨d'⟩⟩ := jh
    refine ⟨l ++ l', fun p hp => (List.mem_append.1 hp).elim (hl p) (hl' p), ⟨.modus_ponens
      (BMSBounds.mapDerivation (mono fun p hp => List.mem_append_left _ hp) d) (BMSBounds.mapDerivation (mono fun p hp => List.mem_append_right _ hp) d')⟩⟩
  | forall_generalization _ ih => obtain ⟨l, hl, ⟨d⟩⟩ := ih; exact ⟨l, hl, ⟨.forall_generalization d⟩⟩
  | free_strengthening _ ih => obtain ⟨l, hl, ⟨d⟩⟩ := ih; exact ⟨l, hl, ⟨.free_strengthening d⟩⟩
  | free_substitution s _ ih => obtain ⟨l, hl, ⟨d⟩⟩ := ih; exact ⟨l, hl, ⟨.free_substitution s d⟩⟩

open YesMetaZFC.Automation.SyntaxNatCoding in
private def coding : SymbolCoding sig where
  sort := ⟨fun s => match s with | .num => 0 | .set => 1, by intro a b h; cases a <;> cases b <;> simp_all⟩
  function := ⟨fun f => match f with | .zero => 0 | .succ => 1 | .add => 2 | .mul => 3, by intro a b h; cases a <;> cases b <;> simp_all⟩
  relation := ⟨fun _ => 0, by intro a b _; cases a; cases b; rfl⟩

/-- **One true sentence is enough.** -/
theorem guard_of_true {s : Sentence sig} (h : ∀ M : Str, Theory.Models M (theory n) → Tru M → s.TrueIn M) :
    ∃ g : Sentence sig, Arithmetic g ∧ g.TrueIn fullModel ∧ ∀ M : Str, Theory.Models M (theory n) → g.TrueIn M → s.TrueIn M := by
  have ent : ∀ M : Str, Theory.Models M (WithS n TrueS) → s.TrueIn M := fun M hM =>
    h M (fun a ha => hM a (.inl ha)) ⟨fun p hp => (p.sen_read M).1 (hM _ (.inr ⟨p, hp, rfl⟩))⟩
  obtain ⟨d⟩ := Completeness.strong_completeness (YesMetaZFC.Automation.SyntaxNatCoding.schedule coding) ent
  obtain ⟨l, hl, ⟨d⟩⟩ := finite_use d
  refine ⟨(Fm.big l).sen, (Fm.big l).arithmetic _, ((Fm.big l).sen_read _).2 ((Fm.big_holds _ _ l).2 hl), fun M hM hg => ?_⟩
  have g := (Fm.big_holds _ _ l).1 (((Fm.big l).sen_read M).1 hg)
  refine d.sound (M := M) (fun a ha => ?_) Env.empty
  rcases ha with ha | ⟨p, hp, rfl⟩
  · exact hM _ ha
  · exact (p.sen_read M).2 (g p hp)

/-- As `Count`, with all true arithmetic in the place of one true sentence. -/
def CountT (R : ℕ → ℕ → ℕ → Prop) : Prop := ∀ k, ∃ φ : FormulaR, Arithmetic φ ∧ (∀ x y : ℕ, Rel fullModel φ x y ↔ R k x y ∧ x ≠ y) ∧
  ∀ M : Str, Theory.Models M (theory 2) → Tru M → ∀ P : Real M, ∃ C : Family M, C.belongs P ∧ Mins (BMSBounds.RealSubmodel.model C) φ

theorem derivations_true {R : ℕ → ℕ → ℕ → Prop} (c : CountT R) : Derivable R := fun k => by
  obtain ⟨φ, h1, h2, h3⟩ := c k
  obtain ⟨g, a, b, h⟩ := guard_of_true (n := 2) (s := sentence φ) fun M hM hT =>
    BMSBounds.RealSubmodel.minimum_of_local_domains φ h1 fun P => by
      obtain ⟨C, a, b⟩ := h3 M hM hT P
      exact ⟨C, a, (mins_read φ _).2 b⟩
  exact ⟨BMSBounds.guardFormula g φ, ⟨BMSBounds.arithmetic_subst _ _ a, h1⟩,
    fun x y => (BMSBounds.guard_read (M := fullModel) g φ x y).trans ((and_iff_right b).trans (h2 x y)), ⟨BMSBounds.guardedProof g φ h⟩⟩

/-! ### 2. Arithmetical relations -/

/-- R has a definition with number quantifiers. -/
def Ari (R : (Fin n → ℕ) → Prop) : Prop := ∃ p : Fm n, ∀ v : Fin n → ℕ, p.holds (noSet fullModel) v ↔ R v

/-- **R read in M.** -/
noncomputable def sr (M : Str) (R : (Fin n → ℕ) → Prop) (v : Fin n → Num M) : Prop := by
  classical exact if h : Ari R then h.choose.holds (noSet M) v else False

theorem Fm.all_closed : ∀ {n : ℕ} (p : Fm n), ∃ q : Fm 0, ∀ M : Str, q.holds (noSet M) (Fin.elim0 : Fin 0 → Num M) ↔ ∀ v, p.holds (noSet M) v
  | 0, p => ⟨p, fun M => ⟨fun h v => by rwa [Subsingleton.elim v Fin.elim0], fun h => h _⟩⟩
  | n + 1, p => by
    obtain ⟨q, hq⟩ := Fm.all_closed (.all p)
    refine ⟨q, fun M => (hq M).trans ⟨fun h v => ?_, fun h v x => h _⟩⟩
    have := h (Fin.tail v) (v 0)
    rwa [Fin.cons_self_tail] at this

/-- Two formulas that agree in ℕ agree in M. -/
theorem Fm.agree [T : Tru M] {p q : Fm n} (h : ∀ v : Fin n → ℕ, p.holds (noSet fullModel) v ↔ q.holds (noSet fullModel) v) (v : Fin n → Num M) :
    p.holds (noSet M) v ↔ q.holds (noSet M) v := by
  obtain ⟨r, hr⟩ := Fm.all_closed (.conj (.neg (.conj p (.neg q))) (.neg (.conj q (.neg p))))
  have a := (hr M).1 (T.out r ((hr fullModel).2 fun v => by
    have h := h v
    simp only [Fm.holds]; tauto)) v
  simp only [Fm.holds] at a; tauto

theorem sr_iff [Tru M] {R : (Fin n → ℕ) → Prop} {p : Fm n} (h : ∀ v : Fin n → ℕ, p.holds (noSet fullModel) v ↔ R v) (v : Fin n → Num M) :
    p.holds (noSet M) v ↔ sr M R v := by
  have a : Ari R := ⟨p, h⟩
  have e : sr M R v ↔ a.choose.holds (noSet M) v := by unfold sr; rw [dif_pos a]
  rw [e]
  exact Fm.agree (fun v => (h v).trans (a.choose_spec v).symm) v

/-! ### 3. Statements on ℕ and on M given by one formula -/

/-- The variables of a statement: D on the side of M, E on the side of ℕ. -/
structure Cx (M : Str) where
  n : ℕ
  D : Type
  E : Type
  vD : D → Fin n → Num M
  vE : E → Fin n → ℕ

namespace Cx
abbrev more (C : Cx M) : Cx M := ⟨C.n + 1, C.D × Num M, C.E × ℕ, fun d => Fin.cons d.2 (C.vD d.1), fun e => Fin.cons e.2 (C.vE e.1)⟩
abbrev nil (M : Str) : Cx M := ⟨0, Unit, Unit, fun _ => Fin.elim0, fun _ => Fin.elim0⟩
end Cx

variable {C : Cx M}

def Q (C : Cx M) (G : C.E → Prop) (G' : C.D → Prop) : Prop :=
  ∃ p : Fm C.n, (∀ e, p.holds (noSet fullModel) (C.vE e) ↔ G e) ∧ ∀ d, p.holds (noSet M) (C.vD d) ↔ G' d

/-- The same for functions: the graph. -/
def Qt (C : Cx M) (f : C.E → ℕ) (f' : C.D → Num M) : Prop := Q C.more (fun e => e.2 = f e.1) fun d => d.2 = f' d.1

namespace Q
variable {G H : C.E → Prop} {G' H' : C.D → Prop}

theorem not (a : Q C G G') : Q C (fun e => ¬ G e) fun d => ¬ G' d := by
  obtain ⟨p, h, g⟩ := a; exact ⟨.neg p, fun e => not_congr (h e), fun d => not_congr (g d)⟩
theorem and (a : Q C G G') (b : Q C H H') : Q C (fun e => G e ∧ H e) fun d => G' d ∧ H' d := by
  obtain ⟨p, h, g⟩ := a; obtain ⟨q, h', g'⟩ := b
  exact ⟨.conj p q, fun e => and_congr (h e) (h' e), fun d => and_congr (g d) (g' d)⟩
theorem congr {K : C.E → Prop} {K' : C.D → Prop} (a : Q C G G') (h : ∀ e, G e ↔ K e) (g : ∀ d, G' d ↔ K' d) : Q C K K' := by
  obtain ⟨p, h', g'⟩ := a; exact ⟨p, fun e => (h' e).trans (h e), fun d => (g' d).trans (g d)⟩
theorem or (a : Q C G G') (b : Q C H H') : Q C (fun e => G e ∨ H e) fun d => G' d ∨ H' d :=
  (a.not.and b.not).not.congr (fun _ => by tauto) fun _ => by tauto
theorem imp (a : Q C G G') (b : Q C H H') : Q C (fun e => G e → H e) fun d => G' d → H' d :=
  (a.and b.not).not.congr (fun _ => by tauto) fun _ => by tauto
theorem iff (a : Q C G G') (b : Q C H H') : Q C (fun e => G e ↔ H e) fun d => G' d ↔ H' d :=
  ((a.imp b).and (b.imp a)).congr (fun _ => by tauto) fun _ => by tauto
theorem const (C : Cx M) (p : Prop) : Q C (fun _ => p) fun _ => p := by
  by_cases h : p
  · exact ⟨.eq .zero .zero, fun _ => by simp [Fm.holds, h], fun _ => by simp [Fm.holds, h]⟩
  · exact ⟨.neg (.eq .zero .zero), fun _ => by simp [Fm.holds, h], fun _ => by simp [Fm.holds, h]⟩

theorem all {G : C.E → ℕ → Prop} {G' : C.D → Num M → Prop} (a : Q C.more (fun e => G e.1 e.2) fun d => G' d.1 d.2) :
    Q C (fun e => ∀ x, G e x) fun d => ∀ x, G' d x := by
  obtain ⟨p, h, g⟩ := a
  exact ⟨.all p, fun e => forall_congr' fun x => h (e, x), fun d => forall_congr' fun x => g (d, x)⟩
theorem ex {G : C.E → ℕ → Prop} {G' : C.D → Num M → Prop} (a : Q C.more (fun e => G e.1 e.2) fun d => G' d.1 d.2) :
    Q C (fun e => ∃ x, G e x) fun d => ∃ x, G' d x :=
  (all (G := fun e x => ¬ G e x) (G' := fun d x => ¬ G' d x) a.not).not.congr (fun _ => by push Not; rfl) fun _ => by push Not; rfl

theorem wk (a : Q C G G') : Q C.more (fun e => G e.1) fun d => G' d.1 := by
  obtain ⟨p, h, g⟩ := a
  exact ⟨p.sub fun i => .var i.succ, fun e => (p.holds_sub _ _ _).trans (h e.1), fun d => (p.holds_sub _ _ _).trans (g d.1)⟩

/-- A statement on the last variable, at a value. -/
theorem app {G : C.E → ℕ → Prop} {G' : C.D → Num M → Prop} {f f'} (a : Q C.more (fun e => G e.1 e.2) fun d => G' d.1 d.2) (b : Qt C f f') :
    Q C (fun e => G e (f e)) fun d => G' d (f' d) :=
  (ex (G := fun e x => x = f e ∧ G e x) (G' := fun d x => x = f' d ∧ G' d x) (Q.and b a)).congr (fun _ => by simp) fun _ => by simp

/-- The second variable from the end is dropped. -/
theorem wk₂ {G : C.E → ℕ → Prop} {G' : C.D → Num M → Prop} (a : Q C.more (fun e => G e.1 e.2) fun d => G' d.1 d.2) :
    Q C.more.more (fun e => G e.1.1 e.2) fun d => G' d.1.1 d.2 := by
  obtain ⟨p, h, g⟩ := a
  refine ⟨p.sub (Fin.cons (.var 0) fun i => .var i.succ.succ), fun e => (p.holds_sub _ _ _).trans ?_, fun d => (p.holds_sub _ _ _).trans ?_⟩
  · rw [← h (e.1.1, e.2)]
    refine Iff.of_eq ?_
    congr 1; funext i; refine Fin.cases rfl (fun i => rfl) i
  · rw [← g (d.1.1, d.2)]
    refine Iff.of_eq ?_
    congr 1; funext i; refine Fin.cases rfl (fun i => rfl) i

/-- **Transfer.** -/
theorem transfer [T : Tru M] {A B : Prop} (a : Q (Cx.nil M) (fun _ => A) fun _ => B) (h : A) : B := by
  obtain ⟨p, h1, h2⟩ := a
  exact (h2 ()).1 (T.out p ((h1 ()).2 h))

end Q

namespace Qt
variable {f g : C.E → ℕ} {f' g' : C.D → Num M}

theorem last (C : Cx M) : Qt C.more (fun e => e.2) fun d => d.2 := ⟨.eq (.var 0) (.var 1), fun _ => Iff.rfl, fun _ => Iff.rfl⟩
theorem wk (a : Qt C f f') : Qt C.more (fun e => f e.1) fun d => f' d.1 := Q.wk₂ (G := fun e x => x = f e) (G' := fun d x => x = f' d) a
theorem zero (C : Cx M) : Qt C (fun _ => 0) fun _ => Z2BM4.DiagramColumns.zero M := ⟨.eq (.var 0) .zero, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- A function given by a term. -/
theorem tm₁ (t : Tm 1) (a : Qt C f f') : Qt C (fun e => tval (M := fullModel) (fun _ => f e) t) fun d => tval (fun _ => f' d) t := by
  refine Q.app (C := C.more) (G := fun e x => e.2 = tval (M := fullModel) (fun _ => x) t) (G' := fun d x => d.2 = tval (fun _ => x) t) ?_ a.wk
  exact ⟨.eq (.var 1) (tsub (fun _ => .var 0) t), fun e => by simp only [Fm.holds, tval_sub]; exact Iff.rfl,
    fun d => by simp only [Fm.holds, tval_sub]; exact Iff.rfl⟩

theorem succ (a : Qt C f f') : Qt C (fun e => f e + 1) fun d => Z2BM4.DiagramColumns.succ (f' d) := tm₁ (.succ (.var 0)) a

theorem add (a : Qt C f f') (b : Qt C g g') : Qt C (fun e => f e + g e) fun d => LaverZ2.Search.add (f' d) (g' d) := by
  refine Q.app (C := C.more) (G := fun e x => e.2 = x + g e.1) (G' := fun d x => d.2 = LaverZ2.Search.add x (g' d.1)) ?_ a.wk
  refine Q.app (C := C.more.more) (G := fun e x => e.1.2 = e.2 + x) (G' := fun d x => d.1.2 = LaverZ2.Search.add d.2 x) ?_ b.wk.wk
  exact ⟨.eq (.var 2) (.add (.var 1) (.var 0)), fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem mul (a : Qt C f f') (b : Qt C g g') : Qt C (fun e => f e * g e) fun d => LaverZ2.Search.mul (f' d) (g' d) := by
  refine Q.app (C := C.more) (G := fun e x => e.2 = x * g e.1) (G' := fun d x => d.2 = LaverZ2.Search.mul x (g' d.1)) ?_ a.wk
  refine Q.app (C := C.more.more) (G := fun e x => e.1.2 = e.2 * x) (G' := fun d x => d.1.2 = LaverZ2.Search.mul d.2 x) ?_ b.wk.wk
  exact ⟨.eq (.var 2) (.mul (.var 1) (.var 0)), fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end Qt

theorem Q.eq {f g : C.E → ℕ} {f' g' : C.D → Num M} (a : Qt C f f') (b : Qt C g g') : Q C (fun e => f e = g e) fun d => f' d = g' d :=
  Q.app (G := fun e x => x = g e) (G' := fun d x => x = g' d) b a

theorem Q.lt {f g : C.E → ℕ} {f' g' : C.D → Num M} (a : Qt C f f') (b : Qt C g g') : Q C (fun e => f e < g e) fun d => below (f' d) (g' d) :=
  (Q.ex (G := fun e x => f e + (x + 1) = g e) (G' := fun d x => LaverZ2.Search.add (f' d) (succ x) = g' d)
    (Q.eq (a.wk.add (Qt.last C).succ) b.wk)).congr (fun e => ⟨fun ⟨x, h⟩ => by omega, fun h => ⟨g e - f e - 1, by omega⟩⟩) fun _ => Iff.rfl

/-! ### 4. Relations and functions of one, two and three arguments -/

class Ari₁ (R : ℕ → Prop) : Prop where out : Ari (n := 1) fun v => R (v 0)
class Ari₂ (R : ℕ → ℕ → Prop) : Prop where out : Ari (n := 2) fun v => R (v 0) (v 1)
class Ari₃ (R : ℕ → ℕ → ℕ → Prop) : Prop where out : Ari (n := 3) fun v => R (v 0) (v 1) (v 2)

noncomputable def sr₁ (M : Str) (R : ℕ → Prop) (a : Num M) : Prop := sr M (n := 1) (fun v => R (v 0)) ![a]
noncomputable def sr₂ (M : Str) (R : ℕ → ℕ → Prop) (a b : Num M) : Prop := sr M (n := 2) (fun v => R (v 0) (v 1)) ![a, b]
noncomputable def sr₃ (M : Str) (R : ℕ → ℕ → ℕ → Prop) (a b c : Num M) : Prop := sr M (n := 3) (fun v => R (v 0) (v 1) (v 2)) ![a, b, c]

section rel
variable [Tru M] {f g h : C.E → ℕ} {f' g' h' : C.D → Num M}

theorem Q.rel₁ {R : ℕ → Prop} (r : Ari₁ R) (a : Qt C f f') : Q C (fun e => R (f e)) fun d => sr₁ M R (f' d) := by
  refine Q.app (G := fun _ x => R x) (G' := fun _ x => sr₁ M R x) ?_ a
  obtain ⟨p, hp⟩ := r.out
  refine ⟨p.sub ![.var 0], fun e => (p.holds_sub _ _ _).trans ((hp _).trans Iff.rfl), fun d => (p.holds_sub _ _ _).trans ((sr_iff hp _).trans (Iff.of_eq ?_))⟩
  unfold sr₁; congr 1; funext i; fin_cases i; rfl

theorem Q.rel₂ {R : ℕ → ℕ → Prop} (r : Ari₂ R) (a : Qt C f f') (b : Qt C g g') : Q C (fun e => R (f e) (g e)) fun d => sr₂ M R (f' d) (g' d) := by
  refine Q.app (G := fun e x => R x (g e)) (G' := fun d x => sr₂ M R x (g' d)) ?_ a
  refine Q.app (C := C.more) (G := fun e x => R e.2 x) (G' := fun d x => sr₂ M R d.2 x) ?_ b.wk
  obtain ⟨p, hp⟩ := r.out
  refine ⟨p.sub ![.var 1, .var 0], fun e => (p.holds_sub _ _ _).trans ((hp _).trans Iff.rfl), fun d => (p.holds_sub _ _ _).trans ((sr_iff hp _).trans (Iff.of_eq ?_))⟩
  unfold sr₂; congr 1; funext i; fin_cases i <;> rfl

theorem Q.rel₃ {R : ℕ → ℕ → ℕ → Prop} (r : Ari₃ R) (a : Qt C f f') (b : Qt C g g') (c : Qt C h h') :
    Q C (fun e => R (f e) (g e) (h e)) fun d => sr₃ M R (f' d) (g' d) (h' d) := by
  refine Q.app (G := fun e x => R x (g e) (h e)) (G' := fun d x => sr₃ M R x (g' d) (h' d)) ?_ a
  refine Q.app (C := C.more) (G := fun e x => R e.2 x (h e.1)) (G' := fun d x => sr₃ M R d.2 x (h' d.1)) ?_ b.wk
  refine Q.app (C := C.more.more) (G := fun e x => R e.1.2 e.2 x) (G' := fun d x => sr₃ M R d.1.2 d.2 x) ?_ c.wk.wk
  obtain ⟨p, hp⟩ := r.out
  refine ⟨p.sub ![.var 2, .var 1, .var 0], fun e => (p.holds_sub _ _ _).trans ((hp _).trans Iff.rfl), fun d => (p.holds_sub _ _ _).trans ((sr_iff hp _).trans (Iff.of_eq ?_))⟩
  unfold sr₃; congr 1; funext i; fin_cases i <;> rfl

end rel

/-- F has an arithmetical graph. -/
class Arf₁ (F : ℕ → ℕ) : Prop where out : Ari₂ fun a y => y = F a
class Arf₂ (F : ℕ → ℕ → ℕ) : Prop where out : Ari₃ fun a b y => y = F a b

/-- A value with P, or z. -/
noncomputable def pick {α : Type} (z : α) (P : α → Prop) : α := by
  classical exact if h : ∃ y, P y then h.choose else z

/-- **F read in M.** -/
noncomputable def sf₁ (M : Str) (F : ℕ → ℕ) (a : Num M) : Num M := pick (zero M) fun y => sr₂ M (fun a y => y = F a) a y
noncomputable def sf₂ (M : Str) (F : ℕ → ℕ → ℕ) (a b : Num M) : Num M := pick (zero M) fun y => sr₃ M (fun a b y => y = F a b) a b y

section fn
variable [Tru M] {f g : C.E → ℕ} {f' g' : C.D → Num M}

theorem sf₁_iff {F : ℕ → ℕ} (r : Arf₁ F) (a y : Num M) : sr₂ M (fun a y => y = F a) a y ↔ y = sf₁ M F a := by
  have h : ∀ a : Num M, ∃ y, sr₂ M (fun a y => y = F a) a y ∧ ∀ z, sr₂ M (fun a y => y = F a) a z → z = y :=
    Q.transfer (A := ∀ a, ∃ y, y = F a ∧ ∀ z, z = F a → z = y)
      (.all (.ex (.and (.rel₂ r.out (Qt.last _).wk (Qt.last _)) (.all (.imp (.rel₂ r.out (Qt.last _).wk.wk (Qt.last _)) (.eq (Qt.last _) (Qt.last _).wk))))))
      fun a => ⟨_, rfl, fun _ h => h⟩
  obtain ⟨y₀, h1, h2⟩ := h a
  have e : ∃ y, sr₂ M (fun a y => y = F a) a y := ⟨y₀, h1⟩
  have s : sf₁ M F a = e.choose := by unfold sf₁ pick; rw [dif_pos e]
  have e2 : sf₁ M F a = y₀ := s.trans (h2 _ e.choose_spec)
  rw [e2]; exact ⟨h2 y, fun q => q ▸ h1⟩

theorem sf₂_iff {F : ℕ → ℕ → ℕ} (r : Arf₂ F) (a b y : Num M) : sr₃ M (fun a b y => y = F a b) a b y ↔ y = sf₂ M F a b := by
  have h : ∀ a b : Num M, ∃ y, sr₃ M (fun a b y => y = F a b) a b y ∧ ∀ z, sr₃ M (fun a b y => y = F a b) a b z → z = y :=
    Q.transfer (A := ∀ a b, ∃ y, y = F a b ∧ ∀ z, z = F a b → z = y)
      (.all (.all (.ex (.and (.rel₃ r.out (Qt.last _).wk.wk (Qt.last _).wk (Qt.last _))
        (.all (.imp (.rel₃ r.out (Qt.last _).wk.wk.wk (Qt.last _).wk.wk (Qt.last _)) (.eq (Qt.last _) (Qt.last _).wk)))))))
      fun a b => ⟨_, rfl, fun _ h => h⟩
  obtain ⟨y₀, h1, h2⟩ := h a b
  have e : ∃ y, sr₃ M (fun a b y => y = F a b) a b y := ⟨y₀, h1⟩
  have s : sf₂ M F a b = e.choose := by unfold sf₂ pick; rw [dif_pos e]
  have e2 : sf₂ M F a b = y₀ := s.trans (h2 _ e.choose_spec)
  rw [e2]; exact ⟨h2 y, fun q => q ▸ h1⟩

theorem Qt.fn₁ {F : ℕ → ℕ} (r : Arf₁ F) (a : Qt C f f') : Qt C (fun e => F (f e)) fun d => sf₁ M F (f' d) :=
  (Q.rel₂ (C := C.more) r.out a.wk (Qt.last C)).congr (fun _ => Iff.rfl) fun _ => sf₁_iff r _ _

theorem Qt.fn₂ {F : ℕ → ℕ → ℕ} (r : Arf₂ F) (a : Qt C f f') (b : Qt C g g') : Qt C (fun e => F (f e) (g e)) fun d => sf₂ M F (f' d) (g' d) :=
  (Q.rel₃ (C := C.more) r.out a.wk b.wk (Qt.last C)).congr (fun _ => Iff.rfl) fun _ => sf₂_iff r _ _ _

end fn

/-! ### 5. The tactic

The rules again, in a form in which the statement on M alone determines the statement on ℕ. -/

section rules
variable {G H : C.E → Prop} {G' H' : C.D → Prop}

theorem Q.run (_ : Tru M) {G : Unit → Prop} {B : Prop} (a : Q (Cx.nil M) G fun _ => B) (h : G ()) : B := Q.transfer a h

theorem Q.all' {K : C.more.E → Prop} {G' : C.D → Num M → Prop} (a : Q C.more K fun d => G' d.1 d.2) :
    Q C (fun e => ∀ x, K (e, x)) fun d => ∀ x, G' d x := Q.all (G := fun e x => K (e, x)) a
theorem Q.ex' {K : C.more.E → Prop} {G' : C.D → Num M → Prop} (a : Q C.more K fun d => G' d.1 d.2) :
    Q C (fun e => ∃ x, K (e, x)) fun d => ∃ x, G' d x := Q.ex (G := fun e x => K (e, x)) a
theorem Qt.drop {f : C.E → ℕ} {f' : C.more.D → Num M} (no : ∀ d, f' d = f' (d.1, Z2BM4.DiagramColumns.zero M)) (a : Qt C f fun d => f' (d, Z2BM4.DiagramColumns.zero M)) :
    Qt C.more (fun e => f e.1) f' := by
  have e : (fun d : C.more.D => f' (d.1, Z2BM4.DiagramColumns.zero M)) = f' := funext fun d => (no d).symm
  exact e ▸ a.wk
theorem Q.drop {K : C.E → Prop} {K' : C.more.D → Prop} (no : ∀ d, K' d = K' (d.1, Z2BM4.DiagramColumns.zero M)) (a : Q C K fun d => K' (d, Z2BM4.DiagramColumns.zero M)) :
    Q C.more (fun e => K e.1) K' := by
  have e : (fun d : C.more.D => K' (d.1, Z2BM4.DiagramColumns.zero M)) = K' := funext fun d => (no d).symm
  exact e ▸ a.wk

end rules

macro "tr_atom" : tactic => `(tactic| first
  | infer_instance
  | assumption
  | apply Qt.last
  | apply Qt.zero
  | apply Qt.succ
  | apply Qt.add
  | apply Qt.mul
  | apply Qt.fn₁
  | apply Qt.fn₂
  | apply Q.and
  | apply Q.or
  | apply Q.iff
  | apply Q.not
  | apply Q.all'
  | apply Q.ex'
  | apply Q.imp
  | apply Q.lt
  | apply Q.eq
  | apply Q.rel₁
  | apply Q.rel₂
  | apply Q.rel₃
  | (apply Qt.drop; focus exact fun _ => rfl)
  | (apply Q.drop; focus exact fun _ => rfl))

/-- `transfer h` proves a statement on M from the statement h on ℕ. -/
macro "transfer " h:term : tactic => `(tactic| ((apply Q.run ‹Tru _›; focus (repeat' with_reducible tr_atom)); exact $h))

/-! ### 6. Computable relations and functions -/

theorem ari₂ {R : ℕ → ℕ → Prop} (h : ComputablePred fun p : ℕ × ℕ => R p.1 p.2) : Ari₂ R := .mk <| by
  obtain ⟨χ, h1, h2⟩ := form_of_comp h
  obtain ⟨p, hp⟩ := df_formula h1 (n := 2) (.var 0) (.var 1)
  refine ⟨p, fun v => (hp fullModel _ v).trans (h2 _ _)⟩

theorem ari₁ {R : ℕ → Prop} (h : ComputablePred R) : Ari₁ R := .mk <| by
  obtain ⟨p, hp⟩ := ari₂ (R := fun a _ => R a) (comp_comp h Computable.fst) |>.out
  refine ⟨p.sub ![.var 0, .var 0], fun v => (p.holds_sub _ _ _).trans (hp _)⟩

theorem ari₃ {R : ℕ → ℕ → ℕ → Prop} (h : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) : Ari₃ R := .mk <| by
  obtain ⟨p, hp⟩ := ari₂ (R := fun z c => R (dk z) (dx z) c)
    (comp_comp h (f := fun q : ℕ × ℕ => (dk q.1, dx q.1, q.2)) ((dk_prim.comp .fst).pair ((dx_prim.comp .fst).pair .snd)).to_comp) |>.out
  refine ⟨p.sub ![tpair (.var 0) (.var 1), .var 2], fun v => (p.holds_sub _ _ _).trans ((hp _).trans (Iff.of_eq ?_))⟩
  show R (dk (pr (v 0) (v 1))) (dx (pr (v 0) (v 1))) (v 2) = _
  rw [dk_pr, dx_pr]

theorem arf₁ {F : ℕ → ℕ} (h : Computable F) : Arf₁ F := .mk <| by
  refine ari₂ (R := fun a y => y = F a) ?_
  exact comp_comp (PrimrecPred.computablePred (Primrec.eq (α := ℕ))) (f := fun p : ℕ × ℕ => (p.2, F p.1)) (Computable.snd.pair (h.comp Computable.fst))

theorem arf₂ {F : ℕ → ℕ → ℕ} (h : Computable₂ F) : Arf₂ F := .mk <| by
  refine ari₃ (R := fun a b y => y = F a b) ?_
  exact comp_comp (PrimrecPred.computablePred (Primrec.eq (α := ℕ))) (f := fun p : ℕ × ℕ × ℕ => (p.2.2, F p.1 p.2.1))
    ((Computable.snd.comp Computable.snd).pair (h.comp Computable.fst (Computable.fst.comp Computable.snd)))

/-! ### 7. Lists -/

/-- The list with the number c. All numbers are used, each list has one number. -/
def L (c : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) c
def ln (c : ℕ) : ℕ := (L c).length
/-- Entry i, or 0. -/
def gt (c i : ℕ) : ℕ := (L c).getD i 0
/-- One more entry. -/
def sn (c x : ℕ) : ℕ := Encodable.encode (L c ++ [x])

theorem L_encode (l : List ℕ) : L (Encodable.encode l) = l := Denumerable.ofNat_encode l
theorem L_prim : Primrec L := Primrec.ofNat (List ℕ)
instance : Arf₁ ln := arf₁ (Primrec.list_length.comp L_prim).to_comp
instance : Arf₂ gt := arf₂ (Primrec.to_comp ((Primrec.list_getD 0).comp (L_prim.comp Primrec.fst) Primrec.snd))
instance : Arf₂ sn := arf₂ (Primrec.to_comp (Primrec.encode.comp (Primrec.list_concat.comp (L_prim.comp Primrec.fst) Primrec.snd)))

theorem ln_sn (c x : ℕ) : ln (sn c x) = ln c + 1 := by unfold ln sn; rw [L_encode]; simp
theorem gt_sn (c x i : ℕ) (h : i < ln c) : gt (sn c x) i = gt c i := by
  unfold gt sn; rw [L_encode]; exact List.getD_append _ _ _ _ h
theorem gt_sn_last (c x : ℕ) : gt (sn c x) (ln c) = x := by unfold gt sn ln; rw [L_encode]; simp
theorem ln_nil : ∃ c, ln c = 0 := ⟨Encodable.encode ([] : List ℕ), by unfold ln; rw [L_encode]; rfl⟩
theorem gt_ext (c d : ℕ) (h : ln c = ln d) (g : ∀ i, i < ln c → gt c i = gt d i) : c = d := by
  have e : L c = L d := List.ext_getElem h fun i h1 h2 => by
    have := g i h1
    unfold gt at this
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact (Denumerable.eqv (List ℕ)).symm.injective e

section lists
variable [Tru M]
/-- Length, entry, one more entry, for the numbers of M. -/
noncomputable abbrev Ln (c : Num M) : Num M := sf₁ M ln c
noncomputable abbrev Gt (c i : Num M) : Num M := sf₂ M gt c i
noncomputable abbrev Sn (c x : Num M) : Num M := sf₂ M sn c x

theorem Ln_Sn : ∀ c x : Num M, Ln (Sn c x) = succ (Ln c) := by transfer ln_sn
theorem Gt_Sn : ∀ c x i : Num M, below i (Ln c) → Gt (Sn c x) i = Gt c i := by transfer gt_sn
theorem Gt_Sn_last : ∀ c x : Num M, Gt (Sn c x) (Ln c) = x := by transfer gt_sn_last
theorem Ln_nil : ∃ c : Num M, Ln c = zero M := by transfer ln_nil
theorem Gt_ext : ∀ c d : Num M, Ln c = Ln d → (∀ i, below i (Ln c) → Gt c i = Gt d i) → c = d := by transfer gt_ext
end lists

/-- A test with sum and product. -/
example [Tru M] : ∀ a b c : Num M, mul a (add b c) = add (mul a b) (mul a c) := by transfer Nat.mul_add

#print axioms derivations_true
#print axioms Gt_ext
#print axioms Qt.fn₂
end QiOutside
