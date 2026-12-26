-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWallsAddDef; 308 of 385 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Statements with `k` blocks of quantifiers over the ordinals below a point, with addition

As `RoadWallsDef`, for presentations with the graph of addition: atoms `v i + v j = v l`. New: `Sg.sum`, a statement on
the sum of a list of parameters has one block more.

`Sg R n k F`: `F β v` ("`F` holds in the ordinals below `β`, of the parameters `v`") is a statement with `k` blocks of
quantifiers, the first one existential, over the rows `1..n` of `R`. The class is closed under the usual operations, so a
statement can be written down in ordinary form. `Sg.transfer`: if `a ≤ₖ b`, the points `a` and `b` agree on it.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddDef

open Classical Ordinal OriginalProblems.Patterns

abbrev O := Ordinal.{0}

/-- Formulas without quantifiers, with variables in `ι`. -/
inductive QF (ι : Type) : Type
  | tru | le (i j : ι) | row (k : ℕ) (i j : ι) | add (i j l : ι) | not (p : QF ι) | and (p q : QF ι)

namespace QF

variable {ι ι' : Type}

def eval (R : Rows) (n : ℕ) (v : ι → O) : QF ι → Prop
  | tru => True
  | le i j => v i ≤ v j
  | row k i j => k ≤ n ∧ R k (v i) (v j)
  | add i j l => v i + v j = v l
  | not p => ¬ p.eval R n v
  | and p q => p.eval R n v ∧ q.eval R n v

def map (e : ι → ι') : QF ι → QF ι'
  | tru => tru
  | le i j => le (e i) (e j)
  | row k i j => row k (e i) (e j)
  | add i j l => add (e i) (e j) (e l)
  | not p => not (p.map e)
  | and p q => and (p.map e) (q.map e)

lemma eval_map (R : Rows) (n : ℕ) (e : ι → ι') (v : ι' → O) (p : QF ι) :
    (p.map e).eval R n v ↔ p.eval R n (v ∘ e) := by
  induction p with
  | not p ih => exact not_congr ih
  | and p q h1 h2 => exact and_congr h1 h2
  | _ => exact Iff.rfl

def toMat (e : ι → ℕ) : QF ι → OriginalProblems.Patterns.Matrix
  | tru => .neg (.conj (.neg (.row 0 0 0)) (.row 0 0 0))
  | le i j => .le (e i) (e j)
  | row k i j => .row k (e i) (e j)
  | add i j l => .add (e i) (e j) (e l)
  | not p => .neg (p.toMat e)
  | and p q => .conj (p.toMat e) (q.toMat e)

lemma toMat_inScope {e : ι → ℕ} {m : ℕ} (hm : 0 < m) (he : ∀ i, e i < m) (p : QF ι) : (p.toMat e).inScope m := by
  induction p with
  | tru => exact ⟨⟨hm, hm⟩, ⟨hm, hm⟩⟩
  | le i j => exact ⟨he i, he j⟩
  | row k i j => exact ⟨he i, he j⟩
  | add i j l => exact ⟨he i, he j, he l⟩
  | not p ih => exact ih
  | and p q h1 h2 => exact ⟨h1, h2⟩

lemma eval_toMat (R : Rows) (n : ℕ) (e : ι → ℕ) (v : ℕ → O) (p : QF ι) :
    (p.toMat e).eval R (· ≤ n) true v ↔ p.eval R n (v ∘ e) := by
  induction p with
  | tru => simp only [toMat, eval, Matrix.eval]; tauto
  | add i j l => exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  | not p ih => exact not_congr ih
  | and p q h1 h2 => exact and_congr h1 h2
  | _ => exact Iff.rfl

end QF

/-- A statement about the ordinals below `β` and parameters `v`. -/
abbrev Stmt (ι : Type) := O → (ι → O) → Prop

/-- `Sg R n k F`: `F` has `k` blocks of quantifiers, the first one existential. Only `0 < β` and `v < β` matter. -/
def Sg (R : Rows) (n : ℕ) : ℕ → (ι : Type) → Stmt ι → Prop
  | 0, ι, F => ∃ p : QF ι, ∀ β v, 0 < β → (∀ i, v i < β) → (F β v ↔ p.eval R n v)
  | k + 1, ι, F => ∃ (κ : Type) (_ : Fintype κ) (G : Stmt (ι ⊕ κ)), Sg R n k (ι ⊕ κ) G ∧
      ∀ β v, 0 < β → (∀ i, v i < β) → (F β v ↔ ∃ w : κ → O, (∀ j, w j < β) ∧ ¬ G β (Sum.elim v w))

/-- The first block universal. -/
def Pg (R : Rows) (n k : ℕ) (ι : Type) (F : Stmt ι) : Prop := Sg R n k ι fun β v => ¬ F β v

variable {R : Rows} {n : ℕ}

namespace Sg

lemma congr {k : ℕ} {ι : Type} {F G : Stmt ι} (hF : Sg R n k ι F)
    (h : ∀ β v, 0 < β → (∀ i, v i < β) → (G β v ↔ F β v)) : Sg R n k ι G := by
  cases k with
  | zero => obtain ⟨p, hp⟩ := hF; exact ⟨p, fun β v h0 hv => (h β v h0 hv).trans (hp β v h0 hv)⟩
  | succ k =>
    obtain ⟨κ, i, H, hH, hp⟩ := hF
    exact ⟨κ, i, H, hH, fun β v h0 hv => (h β v h0 hv).trans (hp β v h0 hv)⟩

lemma reindex {k : ℕ} : ∀ {ι ι' : Type} {F : Stmt ι} (e : ι → ι'), Sg R n k ι F → Sg R n k ι' fun β v => F β (v ∘ e) := by
  induction k with
  | zero =>
    rintro ι ι' F e ⟨p, hp⟩
    exact ⟨p.map e, fun β v h0 hv => (hp β _ h0 fun i => hv _).trans (QF.eval_map R n e v p).symm⟩
  | succ k ih =>
    rintro ι ι' F e ⟨κ, i, H, hH, hp⟩
    refine ⟨κ, i, _, ih (Sum.map e id) hH, fun β v h0 hv => (hp β (v ∘ e) h0 fun i => hv _).trans ?_⟩
    refine exists_congr fun w => and_congr_right fun _ => ?_
    have : Sum.elim v w ∘ Sum.map e id = Sum.elim (v ∘ e) w := by
      funext x; cases x <;> rfl
    rw [this]

lemma and_or (k : ℕ) : (∀ {ι : Type} {F G : Stmt ι}, Sg R n k ι F → Sg R n k ι G → Sg R n k ι fun β v => F β v ∧ G β v) ∧
    (∀ {ι : Type} {F G : Stmt ι}, Sg R n k ι F → Sg R n k ι G → Sg R n k ι fun β v => F β v ∨ G β v) := by
  induction k with
  | zero =>
    constructor
    · rintro ι F G ⟨p, hp⟩ ⟨q, hq⟩
      exact ⟨.and p q, fun β v h0 hv => and_congr (hp β v h0 hv) (hq β v h0 hv)⟩
    · rintro ι F G ⟨p, hp⟩ ⟨q, hq⟩
      refine ⟨.not (.and (.not p) (.not q)), fun β v h0 hv => ?_⟩
      simp only [QF.eval, hp β v h0 hv, hq β v h0 hv]; tauto
  | succ k ih =>
    have e1 {ι κ₁ κ₂ : Type} (v : ι → O) (w : κ₁ ⊕ κ₂ → O) :
        Sum.elim v w ∘ Sum.map id Sum.inl = Sum.elim v (w ∘ Sum.inl) := by funext x; cases x <;> rfl
    have e2 {ι κ₁ κ₂ : Type} (v : ι → O) (w : κ₁ ⊕ κ₂ → O) :
        Sum.elim v w ∘ Sum.map id Sum.inr = Sum.elim v (w ∘ Sum.inr) := by funext x; cases x <;> rfl
    constructor
    · rintro ι F G ⟨κ₁, i₁, H₁, h₁, p₁⟩ ⟨κ₂, i₂, H₂, h₂, p₂⟩
      refine ⟨κ₁ ⊕ κ₂, inferInstance, _, ih.2 (h₁.reindex (Sum.map id Sum.inl)) (h₂.reindex (Sum.map id Sum.inr)),
        fun β v h0 hv => ?_⟩
      refine (and_congr (p₁ β v h0 hv) (p₂ β v h0 hv)).trans ?_
      constructor
      · rintro ⟨⟨w₁, b₁, n₁⟩, ⟨w₂, b₂, n₂⟩⟩
        refine ⟨Sum.elim w₁ w₂, by rintro (j | j); exacts [b₁ j, b₂ j], ?_⟩
        rw [e1, e2]
        simpa using And.intro n₁ n₂
      · rintro ⟨w, bw, hn⟩
        rw [e1, e2] at hn
        push Not at hn
        exact ⟨⟨_, fun j => bw _, hn.1⟩, ⟨_, fun j => bw _, hn.2⟩⟩
    · rintro ι F G ⟨κ₁, i₁, H₁, h₁, p₁⟩ ⟨κ₂, i₂, H₂, h₂, p₂⟩
      refine ⟨κ₁ ⊕ κ₂, inferInstance, _, ih.1 (h₁.reindex (Sum.map id Sum.inl)) (h₂.reindex (Sum.map id Sum.inr)),
        fun β v h0 hv => ?_⟩
      refine (or_congr (p₁ β v h0 hv) (p₂ β v h0 hv)).trans ?_
      constructor
      · rintro (⟨w₁, b₁, n₁⟩ | ⟨w₂, b₂, n₂⟩)
        · refine ⟨Sum.elim w₁ fun _ => 0, by rintro (j | j); exacts [b₁ j, h0], ?_⟩
          rw [e1, e2]
          exact fun h => n₁ (by simpa using h.1)
        · refine ⟨Sum.elim (fun _ => 0) w₂, by rintro (j | j); exacts [h0, b₂ j], ?_⟩
          rw [e1, e2]
          exact fun h => n₂ (by simpa using h.2)
      · rintro ⟨w, bw, hn⟩
        rw [e1, e2] at hn
        rcases not_and_or.mp hn with h | h
        · exact .inl ⟨_, fun j => bw _, h⟩
        · exact .inr ⟨_, fun j => bw _, h⟩

lemma and {k : ℕ} {ι : Type} {F G : Stmt ι} (hF : Sg R n k ι F) (hG : Sg R n k ι G) :
    Sg R n k ι fun β v => F β v ∧ G β v := (and_or k).1 hF hG

lemma or {k : ℕ} {ι : Type} {F G : Stmt ι} (hF : Sg R n k ι F) (hG : Sg R n k ι G) :
    Sg R n k ι fun β v => F β v ∨ G β v := (and_or k).2 hF hG

/-- A bounded existential quantifier in front of a universal statement. -/
lemma ex_of_pg {k : ℕ} {ι κ : Type} [i : Fintype κ] {F : Stmt (ι ⊕ κ)} (h : Pg R n k (ι ⊕ κ) F) :
    Sg R n (k + 1) ι fun β v => ∃ w : κ → O, (∀ j, w j < β) ∧ F β (Sum.elim v w) :=
  ⟨κ, i, _, h, fun _ _ _ _ => exists_congr fun _ => and_congr_right fun _ => not_not.symm⟩

lemma of_pg {k : ℕ} {ι : Type} {F : Stmt ι} (h : Pg R n k ι F) : Sg R n (k + 1) ι F := by
  refine ⟨Empty, inferInstance, _, Sg.reindex Sum.inl h, fun β v _ _ => ?_⟩
  have e (w : Empty → O) : Sum.elim v w ∘ Sum.inl = v := rfl
  simp only [e, not_not]
  exact ⟨fun h => ⟨Empty.elim, fun j => j.elim, h⟩, fun ⟨_, _, h⟩ => h⟩

lemma zero_not {ι : Type} {F : Stmt ι} (h : Sg R n 0 ι F) : Pg R n 0 ι F := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.not p, fun β v h0 hv => not_congr (hp β v h0 hv)⟩

lemma up {k : ℕ} : ∀ {ι : Type} {F : Stmt ι}, Sg R n k ι F → Sg R n (k + 1) ι F := by
  induction k with
  | zero => exact fun h => of_pg h.zero_not
  | succ k ih =>
    rintro ι F ⟨κ, i, G, hG, h⟩
    exact ⟨κ, i, G, ih hG, h⟩

lemma tt {k : ℕ} {ι : Type} : Sg R n k ι fun _ _ => True := by
  induction k with
  | zero => exact ⟨.tru, fun _ _ _ _ => Iff.rfl⟩
  | succ k ih => exact ih.up

lemma ff {k : ℕ} {ι : Type} : Sg R n k ι fun _ _ => False := by
  induction k with
  | zero => exact ⟨.not .tru, fun _ _ _ _ => by simp [QF.eval]⟩
  | succ k ih => exact ih.up

lemma all {k : ℕ} {ι σ : Type} [Fintype σ] {F : σ → Stmt ι} (h : ∀ s, Sg R n k ι (F s)) :
    Sg R n k ι fun β v => ∀ s, F s β v := by
  suffices ∀ T : Finset σ, Sg R n k ι fun β v => ∀ s ∈ T, F s β v by
    exact (this Finset.univ).congr fun β v _ _ => by simp
  intro T
  induction T using Finset.induction_on with
  | empty => exact tt.congr fun _ _ _ _ => by simp
  | insert s T _ ih => exact ((h s).and ih).congr fun β v _ _ => by simp

lemma imp {k : ℕ} {ι : Type} {F : Stmt ι} (c : Prop) (h : c → Sg R n k ι F) :
    Sg R n k ι fun β v => c → F β v := by
  by_cases hc : c
  · exact (h hc).congr fun _ _ _ _ => by simp [hc]
  · exact tt.congr fun _ _ _ _ => by simp [hc]

lemma lt {ι : Type} (i j : ι) : Sg R n 0 ι fun _ v => v i < v j :=
  ⟨.not (.le j i), fun _ _ _ _ => by simp [QF.eval]⟩

lemma row {ι : Type} {k : ℕ} (hk : k ≤ n) (i j : ι) : Sg R n 0 ι fun _ v => R k (v i) (v j) :=
  ⟨.row k i j, fun _ _ _ _ => by simp [QF.eval, hk]⟩

lemma add {ι : Type} (i j l : ι) : Sg R n 0 ι fun _ v => v i + v j = v l := ⟨.add i j l, fun _ _ _ _ => Iff.rfl⟩

/-- One more bounded existential quantifier in the first block. -/
lemma ex {k : ℕ} {ι κ : Type} [i : Fintype κ] {F : Stmt (ι ⊕ κ)} (h : Sg R n (k + 1) (ι ⊕ κ) F) :
    Sg R n (k + 1) ι fun β v => ∃ w : κ → O, (∀ j, w j < β) ∧ F β (Sum.elim v w) := by
  obtain ⟨κ', i', G, hG, hp⟩ := h
  refine ⟨κ ⊕ κ', inferInstance, _, hG.reindex (Equiv.sumAssoc ι κ κ'), fun β v h0 hv => ?_⟩
  have e (w : κ → O) (u : κ' → O) : Sum.elim v (Sum.elim w u) ∘ Equiv.sumAssoc ι κ κ' = Sum.elim (Sum.elim v w) u := by
    funext x; rcases x with (x | x) | x <;> rfl
  constructor
  · rintro ⟨w, bw, h⟩
    obtain ⟨u, bu, h⟩ := (hp β _ h0 (by rintro (j | j); exacts [hv j, bw j])).mp h
    exact ⟨Sum.elim w u, by rintro (j | j); exacts [bw j, bu j], by rw [e]; exact h⟩
  · rintro ⟨w, bw, h⟩
    refine ⟨w ∘ .inl, fun j => bw _, (hp β _ h0 (by rintro (j | j); exacts [hv j, bw (.inl j)])).mpr ⟨w ∘ .inr, fun j => bw _, ?_⟩⟩
    rwa [← e, Sum.elim_comp_inl_inr]

/-- A statement `F` on the sum of the parameters in the list `L`. -/
lemma sum {k : ℕ} : ∀ {ι : Type} (L : List ι) {F : Stmt (ι ⊕ Unit)}, Sg R n (k + 1) (ι ⊕ Unit) F →
    Sg R n (k + 1) ι fun β v => (L.map v).sum < β ∧ F β (Sum.elim v fun _ => (L.map v).sum) := by
  have zero {ι : Type} {F : Stmt ι} (h : Sg R n 0 ι F) : Sg R n (k + 1) ι F := by
    induction k with
    | zero => exact h.up
    | succ k ih => exact ih.up
  intro ι L
  induction L with
  | nil =>
    intro F h
    refine (ex ((zero (add (.inr ()) (.inr ()) (.inr ()))).and h)).congr fun β v h0 _ => ?_
    simp only [List.map_nil, List.sum_nil, Sum.elim_inr]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨fun _ => 0, fun _ => h0, add_zero _, h⟩
    · rintro ⟨w, bw, e, h⟩
      have : w = fun _ => 0 := funext fun u => add_left_cancel (e.trans (add_zero _).symm)
      exact ⟨h0, this ▸ h⟩
  | cons c L ih =>
    intro F h
    let r : ι ⊕ Unit → (ι ⊕ Unit) ⊕ Unit := Sum.map .inl id
    refine (ih (ex ((zero (add (.inl (.inl c)) (.inl (.inr ())) (.inr ()))).and (h.reindex r)))).congr fun β v h0 _ => ?_
    have e (s : O) (w : Unit → O) : Sum.elim (Sum.elim v fun _ : Unit => s) w ∘ r = Sum.elim v w := by
      funext x; rcases x with x | x <;> rfl
    simp only [List.map_cons, List.sum_cons, Sum.elim_inr, Sum.elim_inl, e]
    constructor
    · rintro ⟨l, h⟩
      exact ⟨le_add_self.trans_lt l, fun _ => _, fun _ => l, rfl, h⟩
    · rintro ⟨-, w, bw, e, h⟩
      have : w = fun _ => v c + (L.map v).sum := funext fun u => e.symm
      exact ⟨e ▸ bw (), this ▸ h⟩

end Sg

namespace Pg

lemma congr {k : ℕ} {ι : Type} {F G : Stmt ι} (hF : Pg R n k ι F)
    (h : ∀ β v, 0 < β → (∀ i, v i < β) → (G β v ↔ F β v)) : Pg R n k ι G :=
  Sg.congr hF fun β v h0 hv => not_congr (h β v h0 hv)

lemma of_sg {k : ℕ} {ι : Type} {F : Stmt ι} (h : Sg R n k ι F) : Pg R n (k + 1) ι F :=
  Sg.of_pg (Sg.congr h fun _ _ _ _ => not_not)

lemma up {k : ℕ} {ι : Type} {F : Stmt ι} (h : Pg R n k ι F) : Pg R n (k + 1) ι F := Sg.up h

lemma and {k : ℕ} {ι : Type} {F G : Stmt ι} (hF : Pg R n k ι F) (hG : Pg R n k ι G) :
    Pg R n k ι fun β v => F β v ∧ G β v :=
  (Sg.or hF hG).congr fun _ _ _ _ => not_and_or

lemma all {k : ℕ} {ι σ : Type} [Fintype σ] {F : σ → Stmt ι} (h : ∀ s, Pg R n k ι (F s)) :
    Pg R n k ι fun β v => ∀ s, F s β v := by
  suffices ∀ T : Finset σ, Pg R n k ι fun β v => ∀ s ∈ T, F s β v by
    exact (this Finset.univ).congr fun β v _ _ => by simp
  intro T
  induction T using Finset.induction_on with
  | empty => exact Sg.ff.congr fun _ _ _ _ => by simp
  | insert s T _ ih => exact ((h s).and ih).congr fun β v _ _ => by simp

lemma imp {k : ℕ} {ι : Type} {F : Stmt ι} (c : Prop) (h : c → Pg R n k ι F) :
    Pg R n k ι fun β v => c → F β v := by
  by_cases hc : c
  · exact (h hc).congr fun _ _ _ _ => by simp [hc]
  · exact Sg.ff.congr fun _ _ _ _ => by simp [hc]

/-- A bounded universal quantifier in front of an existential statement. -/
lemma all_of_sg {k : ℕ} {ι κ : Type} [Fintype κ] {F : Stmt (ι ⊕ κ)} (h : Sg R n k (ι ⊕ κ) F) :
    Pg R n (k + 1) ι fun β v => ∀ w : κ → O, (∀ j, w j < β) → F β (Sum.elim v w) :=
  Sg.congr (Sg.ex_of_pg (F := fun β v => ¬ F β v) (Sg.congr h fun _ _ _ _ => not_not))
    fun β v _ _ => by simp only [not_forall, exists_prop]

end Pg

/-- `F` as a prenex formula of the definition of `presents`. -/
lemma Sg.exists_matrix {k : ℕ} : ∀ {ι : Type} {F : Stmt ι}, Sg R n k ι F → ∀ (m : ℕ) (e : ι → ℕ), 0 < m → (∀ i, e i < m) →
    ∃ (bs : List ℕ) (P : OriginalProblems.Patterns.Matrix), bs.length = k ∧ P.inScope (bs.sum + m) ∧
      ∀ β v, 0 < β → (∀ i < m, v i < β) → (F β (v ∘ e) ↔ sigma R (· ≤ n) true β P bs v) := by
  induction k with
  | zero =>
    rintro ι F ⟨p, hp⟩ m e hm he
    refine ⟨[], p.toMat e, rfl, by simpa using p.toMat_inScope hm he, fun β v h0 hv => ?_⟩
    exact (hp β _ h0 fun i => hv _ (he i)).trans (p.eval_toMat R n e v).symm
  | succ k ih =>
    rintro ι F ⟨κ, i, G, hG, hp⟩ m e hm he
    let c := Fintype.equivFin κ
    let s := Fintype.card κ
    obtain ⟨bs, P, hl, hs, hP⟩ := ih hG (s + m) (Sum.elim (fun i => s + e i) fun j => (c j).val) (by omega) (by
      rintro (i | j)
      · have := he i; simp only [Sum.elim_inl]; omega
      · have := (c j).isLt; simp only [Sum.elim_inr]; omega)
    refine ⟨s :: bs, P, by simp [hl], by simpa [add_assoc, add_comm, add_left_comm] using hs, fun β v h0 hv => ?_⟩
    refine (hp β (v ∘ e) h0 fun i => hv _ (he i)).trans ?_
    have key (w : Fin s → O) (hw : ∀ i, w i < β) :
        G β (Sum.elim (v ∘ e) (w ∘ c)) ↔
          sigma R (· ≤ n) true β P bs (fun i => if h : i < s then w ⟨i, h⟩ else v (i - s)) := by
      rw [← hP β _ h0]
      · refine iff_of_eq (congrArg (G β) ?_)
        funext x
        rcases x with i | j
        · simp
        · have := (c j).isLt; simp [s, this]
      · intro i hi
        split
        · exact hw _
        · exact hv _ (by omega)
    constructor
    · rintro ⟨w, bw, hn⟩
      refine ⟨w ∘ c.symm, fun i => bw _, fun h => hn ?_⟩
      have := (key (w ∘ c.symm) fun i => bw _).mpr h
      simpa [Function.comp_assoc] using this
    · rintro ⟨w, bw, hn⟩
      exact ⟨w ∘ c, fun j => bw _, fun h => hn ((key w bw).mp h)⟩

/-- If `a ≤ₖ b`, the points `a` and `b` agree on the statements with `k` blocks and parameters below `a`. -/
theorem Sg.transfer (hR : presents (· ≤ n) true R) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {ι : Type} [Fintype ι]
    {F : Stmt ι} (hF : Sg R n k ι F) {a b : O} (ha : 0 < a) (hab : R k a b) {v : ι → O} (hv : ∀ i, v i < a) :
    F a v ↔ F b v := by
  let c := Fintype.equivFin ι
  let m := Fintype.card ι
  obtain ⟨bs, P, hl, hs, hP⟩ := hF.exists_matrix (m + 1) (fun i => (c i).val) (by omega)
    (fun i => (c i).isLt.trans (by omega))
  obtain ⟨le, tr⟩ := (hR.2 k hk hkn a b).mp hab
  let v' : ℕ → O := fun i => if h : i < m then v (c.symm ⟨i, h⟩) else 0
  have hv' : ∀ i < m + 1, v' i < a := by
    intro i _
    dsimp only [v']
    split
    · exact hv _
    · exact ha
  have e : v' ∘ (fun i => (c i).val) = v := by
    funext i
    have := (c i).isLt
    simp [v', m, this]
  have h1 := hP a v' ha hv'
  have h2 := hP b v' (ha.trans_le le) fun i hi => (hv' i hi).trans_le le
  rw [e] at h1 h2
  exact h1.trans ((tr bs hl.le _ P hs v' hv').trans h2.symm)

theorem Pg.transfer (hR : presents (· ≤ n) true R) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {ι : Type} [Fintype ι]
    {F : Stmt ι} (hF : Pg R n k ι F) {a b : O} (ha : 0 < a) (hab : R k a b) {v : ι → O} (hv : ∀ i, v i < a) :
    F a v ↔ F b v := not_iff_not.mp (Sg.transfer hR hk hkn hF ha hab hv)

end LogicUnity.CrossRepo.RoadWallsAddDef
