-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadOrderThreePlainBase; 297 of 341 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.Data.DFinsupp.WellFounded
import LogicUnity.CrossRepo.RnHardWall
import LogicUnity.CrossRepo.RoadOrderThreePlain
import Proofs.N27.Presents
import Proofs.N61.StrictRows

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The plain relations ≤ₖ are those of the project

`le_canon`: `OrderThree.Le n plus k`, defined with mathlib's formulas and structures, is the row `k` of the presentation `canon (· ≤ n) plus`.
`blocks_of_sigma` and `sigma_of_blocks` translate the Σₖ-formulas into lists of blocks of quantifiers and back.
-/

namespace LogicUnity.OrderThree

open FirstOrder Language Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

set_option autoImplicit false

variable {n : ℕ} {plus : Bool} {Q : Rows}

/-- The structure below γ with the rows Q. -/
@[reducible] def strQ (n : ℕ) (plus : Bool) (Q : Rows) (γ : Ord) : (Lang n plus).Structure (Set.Iio γ) := str n plus γ fun j x y => Q j x.1 y.1

/-! ### From formulas to blocks -/

/-- The values of the variables: bound variables backwards, then the free ones. -/
def env {N m : ℕ} {γ : Ord} (v : Fin N → Set.Iio γ) (xs : Fin m → Set.Iio γ) (i : ℕ) : Ord :=
  if h : i < m then (xs ⟨m - 1 - i, by omega⟩).1 else if h : i - m < N then (v ⟨i - m, h⟩).1 else 0

/-- The number of a variable. -/
def num {N m : ℕ} : Fin N ⊕ Fin m → ℕ := Sum.elim (fun i => m + i) fun j => m - 1 - j

lemma num_lt {N m : ℕ} (x : Fin N ⊕ Fin m) : num x < m + N := by
  rcases x with i | j <;> simp only [num, Sum.elim_inl, Sum.elim_inr] <;> omega

lemma env_num {N m : ℕ} {γ : Ord} (v : Fin N → Set.Iio γ) (xs : Fin m → Set.Iio γ) (x : Fin N ⊕ Fin m) : env v xs (num x) = (Sum.elim v xs x).1 := by
  rcases x with i | j
  · simp [env, num]
  · have : m - 1 - (j : ℕ) < m := by omega
    simp only [env, num, Sum.elim_inr, this, dif_pos]
    congr 3; omega

/-- The variable that a term is. -/
def var {N m : ℕ} : (Lang n plus).Term (Fin N ⊕ Fin m) → Fin N ⊕ Fin m
  | .var x => x
  | .func f _ => f.elim

lemma term_val {N m : ℕ} {γ : Ord} (xs : Fin N ⊕ Fin m → Set.Iio γ) (t : (Lang n plus).Term (Fin N ⊕ Fin m)) :
    @Term.realize _ _ (strQ n plus Q γ) _ xs t = xs (var t) := by
  cases t with
  | var x => rfl
  | func f _ => exact f.elim

theorem matrix_of_qf {N m : ℕ} {φ : (Lang n plus).BoundedFormula (Fin N) m} (h : φ.IsQF) : ∃ p : OriginalProblems.Patterns.Matrix, p.inScope (m + N + 1) ∧
    ∀ (Q : Rows) (γ : Ord) (v : Fin N → Set.Iio γ) (xs : Fin m → Set.Iio γ), @BoundedFormula.Realize _ _ (strQ n plus Q γ) _ _ φ v xs ↔ p.eval Q (· ≤ n) plus (env v xs) := by
  induction h with
  | falsum => exact ⟨.neg (.le 0 0), ⟨by omega, by omega⟩, fun Q γ v xs => by simp [Matrix.eval, BoundedFormula.Realize]⟩
  | imp _ _ h1 h2 =>
    obtain ⟨p, sp, hp⟩ := h1
    obtain ⟨q, sq, hq⟩ := h2
    refine ⟨.neg (.conj p (.neg q)), ⟨sp, sq⟩, fun Q γ v xs => ?_⟩
    simp only [Matrix.eval, BoundedFormula.Realize, hp Q γ v xs, hq Q γ v xs]; tauto
  | of_isAtomic h =>
    have lt : ∀ t : (Lang n plus).Term (Fin N ⊕ Fin m), num (var t) < m + N + 1 := fun t => (num_lt _).trans (Nat.lt_succ_self _)
    cases h with
    | equal t₁ t₂ =>
      refine ⟨.eqn (num (var t₁)) (num (var t₂)), ⟨lt _, lt _⟩, fun Q γ v xs => ?_⟩
      letI := strQ n plus Q γ
      rw [BoundedFormula.realize_bdEqual, term_val, term_val, Matrix.eval, env_num, env_num]
      exact Subtype.ext_iff
    | rel r ts =>
      cases r with
      | le =>
        refine ⟨.le (num (var (ts 0))) (num (var (ts 1))), ⟨lt _, lt _⟩, fun Q γ v xs => ?_⟩
        letI := strQ n plus Q γ
        have e := fun i => term_val (Q := Q) (Sum.elim v xs) (ts i)
        rw [BoundedFormula.realize_rel, Matrix.eval, env_num, env_num, ← e 0, ← e 1]
        exact Iff.rfl
      | row k =>
        refine ⟨.row (k + 1) (num (var (ts 0))) (num (var (ts 1))), ⟨lt _, lt _⟩, fun Q γ v xs => ?_⟩
        letI := strQ n plus Q γ
        have e := fun i => term_val (Q := Q) (Sum.elim v xs) (ts i)
        rw [BoundedFormula.realize_rel, Matrix.eval, env_num, env_num, ← e 0, ← e 1]
        exact ⟨fun h => ⟨k.2, h⟩, fun h => h.2⟩
      | add hp =>
        refine ⟨.add (num (var (ts 0))) (num (var (ts 1))) (num (var (ts 2))), ⟨lt _, lt _, lt _⟩, fun Q γ v xs => ?_⟩
        letI := strQ n plus Q γ
        have e := fun i => term_val (Q := Q) (Sum.elim v xs) (ts i)
        rw [BoundedFormula.realize_rel, Matrix.eval, env_num, env_num, env_num, ← e 0, ← e 1, ← e 2]
        exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

lemma env_snoc {N m : ℕ} {γ : Ord} (v : Fin N → Set.Iio γ) (xs : Fin m → Set.Iio γ) (x : Set.Iio γ) (i : ℕ) :
    env v (Fin.snoc xs x : Fin (m + 1) → Set.Iio γ) i = if i = 0 then x.1 else env v xs (i - 1) := by
  rcases i with _ | i
  · simp [env, Fin.snoc]
  · simp only [env, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    by_cases h : i < m
    · simp only [h, dif_pos, Fin.snoc]
      rw [dif_pos (show m - (i + 1) < m by omega)]
      simp only [Fin.castLT, cast_eq]
      congr 3; omega
    · simp only [h, dif_neg, not_false_iff]

/-- A Σₖ-formula as a list of at most k blocks. -/
theorem blocks_of_sigma {N k m : ℕ} {φ : (Lang n plus).BoundedFormula (Fin N) m} (h : IsSigma k φ) :
    ∃ (bs : List ℕ) (p : OriginalProblems.Patterns.Matrix), bs.length ≤ k ∧ p.inScope (bs.sum + (m + N + 1)) ∧ ∀ (Q : Rows) (γ : Ord) (v : Fin N → Set.Iio γ) (xs : Fin m → Set.Iio γ),
      @BoundedFormula.Realize _ _ (strQ n plus Q γ) _ _ φ v xs ↔ sigma Q (· ≤ n) plus γ p bs (env v xs) := by
  induction h with
  | qf h =>
    obtain ⟨p, s, hp⟩ := matrix_of_qf h
    exact ⟨[], p, le_rfl, by simpa using s, hp⟩
  | up _ ih =>
    obtain ⟨bs, p, l, s, hp⟩ := ih
    exact ⟨bs, p, l.trans (Nat.le_succ _), s, hp⟩
  | neg _ ih =>
    obtain ⟨bs, p, l, s, hp⟩ := ih
    refine ⟨0 :: bs, p, by simpa using l, by simpa using s, fun Q γ v xs => ?_⟩
    letI := strQ n plus Q γ
    rw [BoundedFormula.realize_not, hp Q γ v xs]
    simp [sigma]
  | @ex k m φ _ ih =>
    obtain ⟨bs, p, l, s, hp⟩ := ih
    have e : ∀ (Q : Rows) (γ : Ord) (v : Fin N → Set.Iio γ) (xs : Fin m → Set.Iio γ), @BoundedFormula.Realize _ _ (strQ n plus Q γ) _ _ φ.ex v xs ↔
        ∃ x : Set.Iio γ, sigma Q (· ≤ n) plus γ p bs fun i => if i = 0 then x.1 else env v xs (i - 1) := fun Q γ v xs => by
      letI := strQ n plus Q γ
      rw [BoundedFormula.realize_ex]
      refine exists_congr fun x => ?_
      rw [hp Q γ v (Fin.snoc xs x), show env v (Fin.snoc xs x : Fin (m + 1) → Set.Iio γ) = _ from funext (env_snoc v xs x)]
    cases bs with
    | nil =>
      refine ⟨[1], .neg p, by simp, ?_, fun Q γ v xs => (e Q γ v xs).trans ?_⟩
      · change p.inScope _
        rw [show ([1] : List ℕ).sum + (m + N + 1) = ([] : List ℕ).sum + (m + 1 + N + 1) by simp; omega]; exact s
      · simp only [sigma, Matrix.eval, not_not]
        constructor
        · rintro ⟨x, hx⟩
          refine ⟨fun _ => x.1, fun _ => x.2, ?_⟩
          convert hx using 2 with i
          split_ifs <;> first | rfl | omega
        · rintro ⟨a, ha, hx⟩
          refine ⟨⟨a 0, ha 0⟩, ?_⟩
          convert hx using 2 with i
          rcases i with _ | i <;> simp
    | cons b bs =>
      refine ⟨(b + 1) :: bs, p, by simpa using l, ?_, fun Q γ v xs => (e Q γ v xs).trans ?_⟩
      · rw [show ((b + 1) :: bs).sum + (m + N + 1) = (b :: bs).sum + (m + 1 + N + 1) by simp; omega]; exact s
      · simp only [sigma]
        constructor
        · rintro ⟨x, a, ha, hx⟩
          refine ⟨Fin.snoc (α := fun _ => Ord) a x.1, fun i => ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [Fin.snoc_last]; exact x.2
            · rw [Fin.snoc_castSucc]; exact ha j
          · convert hx using 3 with i
            by_cases h1 : i < b
            · rw [dif_pos (h1.trans (Nat.lt_succ_self b)), dif_pos h1]
              exact Fin.snoc_castSucc (α := fun _ => Ord) x.1 a ⟨i, h1⟩
            · rw [dif_neg h1]
              by_cases h2 : i = b
              · subst h2
                rw [dif_pos (Nat.lt_succ_self i), if_pos (Nat.sub_self i)]
                exact Fin.snoc_last (α := fun _ => Ord) x.1 a
              · rw [dif_neg (by omega), if_neg (by omega)]
                congr 1
        · rintro ⟨a, ha, hx⟩
          refine ⟨⟨a (Fin.last b), ha _⟩, fun i => a i.castSucc, fun i => ha _, ?_⟩
          convert hx using 3 with i
          by_cases h1 : i < b
          · rw [dif_pos (h1.trans (Nat.lt_succ_self b)), dif_pos h1]; rfl
          · rw [dif_neg h1]
            by_cases h2 : i = b
            · subst h2
              rw [dif_pos (Nat.lt_succ_self i), if_pos (Nat.sub_self i)]; rfl
            · rw [dif_neg (by omega), if_neg (by omega)]
              congr 1

/-! ### From blocks to formulas -/

lemma IsSigma.mono {L : Language} {α : Type} {k l m : ℕ} {φ : L.BoundedFormula α m} (h : IsSigma k φ) (kl : k ≤ l) : IsSigma l φ := by
  induction kl with
  | refl => exact h
  | step _ ih => exact ih.up

lemma IsSigma.relabel {L : Language} {α β : Type} {j k m : ℕ} {φ : L.BoundedFormula α m} (h : IsSigma k φ) (g : α → β ⊕ Fin j) :
    IsSigma k (φ.relabel g) := by
  induction h with
  | qf h => exact .qf (h.relabel g)
  | up _ ih => exact ih.up
  | neg _ ih => exact ih.neg
  | ex _ ih => rw [BoundedFormula.relabel_ex]; exact ih.ex

lemma IsSigma.exs {L : Language} {α : Type} {k : ℕ} : ∀ {m : ℕ} {φ : L.BoundedFormula α m}, IsSigma (k + 1) φ → IsSigma (k + 1) φ.exs
  | 0, _, h => h
  | m + 1, φ, h => IsSigma.exs (m := m) (φ := φ.ex) (IsSigma.ex h)

/-- The formula of a matrix. -/
theorem qf_of_matrix (n : ℕ) (plus : Bool) (Q : Rows) (h0 : ∀ a b, Q 0 a b ↔ a ≤ b) (N : ℕ) : ∀ p : OriginalProblems.Patterns.Matrix, p.inScope N →
    ∃ φ : (Lang n plus).Formula (Fin N), φ.IsQF ∧ ∀ (γ : Ord) (v : ℕ → Ord) (hv : ∀ i < N, v i < γ),
      p.eval Q (· ≤ n) plus v ↔ @Formula.Realize _ _ (strQ n plus Q γ) _ φ fun i : Fin N => ⟨v i, hv i i.2⟩
  | .eqn i j, s => by
    refine ⟨Term.equal (.var ⟨i, s.1⟩) (.var ⟨j, s.2⟩), (BoundedFormula.IsAtomic.equal _ _).isQF, fun γ v hv => ?_⟩
    letI := strQ n plus Q γ
    rw [Formula.realize_equal]; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  | .le i j, s => by
    refine ⟨Relations.formula₂ (L := Lang n plus) (Sym.le : Sym n plus 2) (.var ⟨i, s.1⟩) (.var ⟨j, s.2⟩), (BoundedFormula.IsAtomic.rel _ _).isQF, fun γ v hv => ?_⟩
    exact Iff.rfl
  | .row k i j, s => by
    rcases Nat.eq_zero_or_pos k with rfl | k1
    · refine ⟨Relations.formula₂ (L := Lang n plus) (Sym.le : Sym n plus 2) (.var ⟨i, s.1⟩) (.var ⟨j, s.2⟩), (BoundedFormula.IsAtomic.rel _ _).isQF, fun γ v hv => ?_⟩
      exact ⟨fun h => (h0 _ _).1 h.2, fun h => ⟨Nat.zero_le n, (h0 _ _).2 h⟩⟩
    by_cases kn : k ≤ n
    · refine ⟨Relations.formula₂ (L := Lang n plus) (Sym.row ⟨k - 1, by omega⟩ : Sym n plus 2) (.var ⟨i, s.1⟩) (.var ⟨j, s.2⟩),
        (BoundedFormula.IsAtomic.rel _ _).isQF, fun γ v hv => ?_⟩
      have e : k - 1 + 1 = k := by omega
      change _ ∧ _ ↔ Q (k - 1 + 1) _ _
      rw [e]; exact ⟨fun h => h.2, fun h => ⟨kn, h⟩⟩
    · exact ⟨⊥, .falsum, fun γ v hv => ⟨fun h => kn h.1, fun h => h.elim⟩⟩
  | .add i j l, s => by
    by_cases hp : plus = true
    · refine ⟨Relations.formula (L := Lang n plus) (Sym.add hp : Sym n plus 3) ![.var ⟨i, s.1⟩, .var ⟨j, s.2.1⟩, .var ⟨l, s.2.2⟩], (BoundedFormula.IsAtomic.rel _ _).isQF, fun γ v hv => ?_⟩
      exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
    · exact ⟨⊥, .falsum, fun γ v hv => ⟨fun h => hp h.1, fun h => h.elim⟩⟩
  | .neg p, s => by
    obtain ⟨φ, h, e⟩ := qf_of_matrix n plus Q h0 N p s
    exact ⟨φ.not, h.not, fun γ v hv => not_congr (e γ v hv)⟩
  | .conj p q, s => by
    obtain ⟨φ, h, e⟩ := qf_of_matrix n plus Q h0 N p s.1
    obtain ⟨ψ, h', e'⟩ := qf_of_matrix n plus Q h0 N q s.2
    refine ⟨φ ⊓ ψ, h.inf h', fun γ v hv => ?_⟩
    letI := strQ n plus Q γ
    rw [Formula.realize_inf]; exact and_congr (e γ v hv) (e' γ v hv)

/-- A list of k blocks as a Σₖ-formula. -/
theorem sigma_of_blocks (n : ℕ) (plus : Bool) (Q : Rows) (h0 : ∀ a b, Q 0 a b ↔ a ≤ b) (p : OriginalProblems.Patterns.Matrix) : ∀ (bs : List ℕ) (N : ℕ), p.inScope (bs.sum + N) →
    ∃ φ : (Lang n plus).Formula (Fin N), IsSigma bs.length φ ∧ ∀ (γ : Ord) (v : ℕ → Ord) (hv : ∀ i < N, v i < γ),
      sigma Q (· ≤ n) plus γ p bs v ↔ @Formula.Realize _ _ (strQ n plus Q γ) _ φ fun i : Fin N => ⟨v i, hv i i.2⟩
  | [], N, s => by
    obtain ⟨φ, h, e⟩ := qf_of_matrix n plus Q h0 N p (by simpa using s)
    exact ⟨φ, .qf h, e⟩
  | b :: bs, N, s => by
    obtain ⟨φ, h, e⟩ := sigma_of_blocks n plus Q h0 p bs (b + N) (by simpa [add_assoc, add_comm, add_left_comm] using s)
    let g : Fin (b + N) → Fin N ⊕ Fin b := fun i => if h : i.1 < b then .inr ⟨i, h⟩ else .inl ⟨i - b, by omega⟩
    refine ⟨(BoundedFormula.relabel g φ).not.exs, (IsSigma.exs (h.relabel g).neg), fun γ v hv => ?_⟩
    letI := strQ n plus Q γ
    rw [BoundedFormula.realize_exs]
    simp only [sigma]
    have key : ∀ a : Fin b → Set.Iio γ, sigma Q (· ≤ n) plus γ p bs (fun i => if h : i < b then (a ⟨i, h⟩).1 else v (i - b)) ↔
        BoundedFormula.Realize (BoundedFormula.relabel g φ) (fun i : Fin N => (⟨v i, hv i i.2⟩ : Set.Iio γ)) a := fun a => by
      rw [e γ _ (fun i hi => by
        split
        · exact (a _).2
        · exact hv _ (by omega)), BoundedFormula.realize_relabel]
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext fun i => Subtype.ext ?_) (funext fun i => i.elim0))
      simp only [Function.comp, g]
      split <;> rfl
    constructor
    · rintro ⟨a, ha, hx⟩
      refine ⟨fun i => ⟨a i, ha i⟩, ?_⟩
      rw [BoundedFormula.realize_not, ← key]; exact hx
    · rintro ⟨a, hx⟩
      rw [BoundedFormula.realize_not, ← key] at hx
      exact ⟨fun i => (a i).1, fun i => (a i).2, hx⟩

/-! ### The relations agree -/

/-- Σₖ-elementarity in both forms, for 0 < α. -/
theorem elementary_iff (h0 : ∀ a b, Q 0 a b ↔ a ≤ b) {k : ℕ} {α β : Ord} (hα : 0 < α) (h : α ≤ β) :
    Elementary (Lang n plus) k (strQ n plus Q α) (strQ n plus Q β) (Set.inclusion (Set.Iio_subset_Iio h)) ↔
      ∀ blocks : List ℕ, blocks.length ≤ k → ∀ (N : ℕ) (p : OriginalProblems.Patterns.Matrix), p.inScope (blocks.sum + N) → ∀ v : ℕ → Ord, (∀ i < N, v i < α) →
        (sigma Q (· ≤ n) plus α p blocks v ↔ sigma Q (· ≤ n) plus β p blocks v) := by
  constructor
  · intro E bs l N p s v hv
    obtain ⟨φ, hφ, e⟩ := sigma_of_blocks n plus Q h0 p bs N s
    rw [e α v hv, e β v fun i hi => (hv i hi).trans_le h]
    exact E N φ (hφ.mono l) _
  · intro E N φ hφ v
    obtain ⟨bs, p, l, s, e⟩ := blocks_of_sigma hφ
    have e1 := e Q α v (fun i => i.elim0)
    have e2 := e Q β (Set.inclusion (Set.Iio_subset_Iio h) ∘ v) (fun i => i.elim0)
    have ev : env (Set.inclusion (Set.Iio_subset_Iio h) ∘ v) (fun i : Fin 0 => (i.elim0 : Set.Iio β)) = env v (fun i : Fin 0 => (i.elim0 : Set.Iio α)) := by
      funext i; simp [env]
    rw [ev] at e2
    have u1 : (default : Fin 0 → Set.Iio α) = fun i => i.elim0 := Subsingleton.elim _ _
    have u2 : (default : Fin 0 → Set.Iio β) = fun i => i.elim0 := Subsingleton.elim _ _
    unfold Formula.Realize
    rw [u1, u2, e1, e2]
    refine E bs l _ p s _ fun i _ => ?_
    simp only [env]
    split
    · exact (Fin.elim0 ⟨_, ‹_›⟩ : _)
    · split
      · exact (v _).2
      · exact hα

/-- **The plain relation is the row of the project.** -/
theorem le_canon {k : ℕ} (k1 : 1 ≤ k) (kn : k ≤ n) (α β : Ord) : Le n plus k α β ↔ canon (· ≤ n) plus k α β := by
  induction β using WellFoundedLT.induction generalizing k α with
  | ind β ih =>
    have hR := presents_canon (· ≤ n) plus
    set Q := canon (· ≤ n) plus with hQ
    have st : ∀ γ ≤ β, R n plus γ = strQ n plus Q γ := fun γ hγ => by
      unfold R strQ str
      congr 1
      funext l r x
      cases r with
      | le => rfl
      | row j => exact propext (ih _ ((x 1).2.trans_le hγ) (by omega) (by omega) _)
      | add _ => rfl
    rw [le_iff]
    rcases eq_zero_or_pos α with rfl | hα
    · constructor
      · rintro ⟨h, E⟩
        rcases h.eq_or_lt with rfl | h
        · exact LogicUnity.CrossRepo.RnHardWall.rows_refl_of_allowed hR k1 kn _
        · exfalso
          let φ : (Lang n plus).Formula (Fin 0) := BoundedFormula.ex (⊥ : (Lang n plus).BoundedFormula (Fin 0) 1).not
          have hφ : IsSigma k φ := by
            refine IsSigma.mono (k := 1) ?_ k1
            exact .ex (.neg (.qf .falsum))
          have t := (E 0 φ hφ fun i => i.elim0).2 ?_
          · letI := R n plus 0
            obtain ⟨x, -⟩ := BoundedFormula.realize_ex.1 t
            exact absurd (Set.mem_Iio.1 x.2) not_lt_zero
          · letI := R n plus β
            exact BoundedFormula.realize_ex.2 ⟨⟨0, h⟩, fun h => h⟩
      · intro r
        have h := presented_row_le hR kn r
        rcases h.eq_or_lt with rfl | h'
        · exact ⟨le_rfl, fun m φ _ v => Iff.rfl⟩
        · exact absurd (strict_row_source_isLimit hR k1 kn h' r).bot_lt (lt_irrefl _)
    rw [(hR.2 k k1 kn α β)]
    constructor
    · rintro ⟨h, E⟩
      rw [st α h, st β le_rfl] at E
      exact ⟨h, (elementary_iff hR.1 hα h).1 E⟩
    · rintro ⟨h, E⟩
      refine ⟨h, ?_⟩
      rw [st α h, st β le_rfl]
      exact (elementary_iff hR.1 hα h).2 E

end LogicUnity.OrderThree
