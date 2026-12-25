import LogicUnity.CrossRepo.RoadPatMatAddSum

/-!
# Reflection of finite diagrams with addition

`Dg R K a η L p y`: the points `y i < L` copy the points `p i`. Points below `a` stay; `≤`, `<`, true sums and the
rows `1, …, K` are kept; a point `≥ a` goes above `η`, and if it is additively indecomposable, its copy absorbs `η`.

* `dg_one` (R1): if `a <₁ b` and all `p i < b`, there is such a copy below `a`, for every `η < a`.
* `dg_two` (R2): if also `a <₂ c`, there is one below `c`, for every `η < c`.
* `target_principal`: `x <ₖ y` with `k ≥ 2` makes `y` additively indecomposable.
-/

namespace LogicUnity.CrossRepo.PatMat.Add

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push
open LogicUnity.CrossRepo.RnSerialCalibration (push_lt push_ge)
open LogicUnity.CrossRepo.RnFirstPairWitness (push)

variable {R : Rows} {A : ℕ → Prop}

theorem sg_not_add {r i j l : ℕ} (k : ℕ) (hi : i < r) (hj : j < r) (hl : l < r) :
    Sg R A true k r (fun _ v => ¬ v i + v j = v l) :=
  ((Sg.atom (.neg (.add i j l)) ⟨hi, hj, hl⟩).congr fun _ _ _ => by simp [Matrix.eval]).mono (Nat.zero_le k)

theorem sg_not_eq {r i j : ℕ} (k : ℕ) (hi : i < r) (hj : j < r) :
    Sg R A true k r (fun _ v => ¬ v i = v j) :=
  ((Sg.atom (.neg (.eqn i j)) ⟨hi, hj⟩).congr fun _ _ _ => by simp [Matrix.eval]).mono (Nat.zero_le k)

theorem sg_not_le {r i j : ℕ} (k : ℕ) (hi : i < r) (hj : j < r) :
    Sg R A true k r (fun _ v => ¬ v i ≤ v j) :=
  ((Sg.atom (.neg (.le i j)) ⟨hi, hj⟩).congr fun _ _ _ => by simp [Matrix.eval]).mono (Nat.zero_le k)

/-- `y` copies the diagram of `p` below `L`. -/
structure Dg (R : Rows) (K : ℕ) (a η L : Ord) {ι : Type} (p y : ι → Ord) : Prop where
  top : ∀ i, y i < L
  fix : ∀ i, p i < a → y i = p i
  lt : ∀ i j, p i < p j → y i < y j
  le : ∀ i j, p i ≤ p j → y i ≤ y j
  add : ∀ i j l, p i + p j = p l → y i + y j = y l
  row : ∀ k, 1 ≤ k → k ≤ K → ∀ i j, R k (p i) (p j) → R k (y i) (y j)
  above : ∀ i, a ≤ p i → η < y i
  abs : ∀ i, a ≤ p i → IsPrincipal (· + ·) (p i) → η + y i = y i

/-- What may be wrong with a copy: `v 0, …, v (n-1)` are the new points, `v n` is `η`, the rest are the old points
below `a`. -/
def Bad (R : Rows) (K : ℕ) (a : Ord) {n : ℕ} (p : Fin n → Ord) (v : ℕ → Ord) : Prop :=
  ((((((∃ i : Fin n, p i < a ∧ ¬ v i = v (n + (1 + i))) ∨ ∃ i j : Fin n, p i < p j ∧ v j ≤ v i) ∨
    ∃ i j : Fin n, p i ≤ p j ∧ ¬ v i ≤ v j) ∨ ∃ i j l : Fin n, p i + p j = p l ∧ ¬ v i + v j = v l) ∨
    ∃ q : Fin (K + 1), ∃ i j : Fin n, (1 ≤ q.val ∧ R q (p i) (p j)) ∧ ¬ R q (v i) (v j)) ∨
    ∃ i : Fin n, a ≤ p i ∧ v i ≤ v n) ∨
    ∃ i : Fin n, (a ≤ p i ∧ IsPrincipal (· + ·) (p i)) ∧ ¬ v n + v i = v i

theorem sg_bad {K : ℕ} (hK : ∀ q, 1 ≤ q → q ≤ K → A q) (a : Ord) {n : ℕ} (p : Fin n → Ord) :
    Sg R A true 0 (n + (1 + n)) (fun _ v => Bad R K a p v) := by
  have hr : 0 < n + (1 + n) := by omega
  refine Sg.or (Sg.or (Sg.or (Sg.or (Sg.or (Sg.or ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact Sg.exFin hr fun i => (sg_not_eq 0 (by omega) (by omega)).and_const hr _
  · exact Sg.exFin hr fun i => Sg.exFin hr fun j => (sg_le 0 (by omega) (by omega)).and_const hr _
  · exact Sg.exFin hr fun i => Sg.exFin hr fun j => (sg_not_le 0 (by omega) (by omega)).and_const hr _
  · exact Sg.exFin hr fun i => Sg.exFin hr fun j => Sg.exFin hr fun l =>
      (sg_not_add 0 (by omega) (by omega) (by omega)).and_const hr _
  · refine Sg.exFin hr fun q => Sg.exFin hr fun i => Sg.exFin hr fun j => ?_
    by_cases hq : 1 ≤ q.val
    · exact (sg_not_row 0 (hK q hq (by omega)) (by omega) (by omega)).and_const hr _
    · exact (Sg.false hr).congr fun _ _ _ => by simp [hq]
  · exact Sg.exFin hr fun i => (sg_le 0 (by omega) (by omega)).and_const hr _
  · exact Sg.exFin hr fun i => (sg_not_add 0 (by omega) (by omega) (by omega)).and_const hr _

/-- The old points below `a`, as parameters. -/
noncomputable def par (a : Ord) {n : ℕ} (p : Fin n → Ord) (i : ℕ) : Ord :=
  if h : i < n then if p ⟨i, h⟩ < a then p ⟨i, h⟩ else 0 else 0

theorem par_lt {a : Ord} (h0 : 0 < a) {n : ℕ} (p : Fin n → Ord) (i : ℕ) : par a p i < a := by
  unfold par; split_ifs <;> assumption

theorem bad_iff {K : ℕ} {a η L : Ord} {n : ℕ} {p y : Fin n → Ord} (hy : ∀ i, y i < L) (e : Fin 1 → Ord)
    (he : e 0 = η) : ¬ Bad R K a p (push n y (push 1 e (par a p))) ↔ Dg R K a η L p y := by
  have e1 : ∀ i : Fin n, push n y (push 1 e (par a p)) i = y i := fun i => push_lt y _ i.isLt
  have e2 : push n y (push 1 e (par a p)) n = η := by
    rw [push_ge y _ le_rfl, Nat.sub_self, push_lt e _ Nat.one_pos]; exact he
  have e3 : ∀ i : Fin n, p i < a → push n y (push 1 e (par a p)) (n + (1 + i)) = p i := fun i hi => by
    rw [push_ge y _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, push_ge e _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    simp [par, hi]
  simp only [Bad, e1, e2, not_or]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩
    refine ⟨hy, fun i hi => ?_, fun i j h => ?_, fun i j h => ?_, fun i j l h => ?_, fun k h1 h2 i j h => ?_,
      fun i h => ?_, fun i h h' => ?_⟩ <;> by_contra hc
    · exact b1 ⟨i, hi, by rwa [e3 i hi]⟩
    · exact b2 ⟨i, j, h, not_lt.1 hc⟩
    · exact b3 ⟨i, j, h, hc⟩
    · exact b4 ⟨i, j, l, h, hc⟩
    · exact b5 ⟨⟨k, by omega⟩, i, j, ⟨h1, h⟩, hc⟩
    · exact b6 ⟨i, h, not_lt.1 hc⟩
    · exact b7 ⟨i, ⟨h, h'⟩, hc⟩
  · intro D
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rintro ⟨i, hi, h⟩; rw [e3 i hi] at h; exact h (D.fix i hi)
    · rintro ⟨i, j, h, h'⟩; exact (D.lt i j h).not_ge h'
    · rintro ⟨i, j, h, h'⟩; exact h' (D.le i j h)
    · rintro ⟨i, j, l, h, h'⟩; exact h' (D.add i j l h)
    · rintro ⟨q, i, j, h, h'⟩; exact h' (D.row q h.1 (by omega) i j h.2)
    · rintro ⟨i, h, h'⟩; exact (D.above i h).not_ge h'
    · rintro ⟨i, h, h'⟩; exact h' (D.abs i h.1 h.2)

theorem dg_self {K : ℕ} {a b η : Ord} (hη : η < a) {ι : Type} {p : ι → Ord} (hp : ∀ i, p i < b) :
    Dg R K a η b p p :=
  ⟨hp, fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ _ h => h,
    fun _ h => hη.trans_le h, fun _ h h' => h'.add_eq_right (hη.trans_le h)⟩

theorem dg_one_fin (hR : presents A true R) (h1 : A 1) {K : ℕ} (hK : ∀ q, 1 ≤ q → q ≤ K → A q) {a b η : Ord}
    (h : R 1 a b) (hη : η < a) {n : ℕ} {p : Fin n → Ord} (hp : ∀ i, p i < b) : ∃ y, Dg R K a η a p y := by
  have h0 : 0 < a := bot_le.trans_lt hη
  have S := Sg.ex (m := n) (sg_bad (R := R) hK a p)
  obtain ⟨y, hy, H⟩ := (S.transfer hR Nat.one_pos h1 le_rfl h0 h (push 1 (fun _ => η) (par a p)) (fun i _ => by
    rcases Nat.lt_or_ge i 1 with hi | hi
    · rw [push_lt _ _ hi]; exact hη
    · rw [push_ge _ _ hi]; exact par_lt h0 p _)).2 ⟨p, hp, (bad_iff hp _ rfl).2 (dg_self hη hp)⟩
  exact ⟨y, (bad_iff hy _ rfl).1 H⟩

theorem dg_two_fin (hR : presents A true R) (h1 : A 1) (h2 : A 2) {K : ℕ} (hK : ∀ q, 1 ≤ q → q ≤ K → A q)
    {a b c η : Ord} (h0 : 0 < a) (h : R 1 a b) (h' : R 2 a c) (hη : η < c) {n : ℕ} {p : Fin n → Ord}
    (hp : ∀ i, p i < b) : ∃ y, Dg R K a η c p y := by
  have S := Sg.ex (m := 1) (r := n) (Sg.ex (m := n) (sg_bad (R := R) hK a p))
  by_contra hc
  obtain ⟨e, he, H⟩ := (S.transfer hR Nat.two_pos h2 le_rfl h0 h' (par a p) (fun i _ => par_lt h0 p i)).2
    ⟨fun _ => η, fun _ => hη, fun ⟨y, hy, H⟩ => hc ⟨y, (bad_iff hy _ rfl).1 H⟩⟩
  obtain ⟨y, D⟩ := dg_one_fin hR h1 hK h (he 0) hp
  exact H ⟨y, D.top, (bad_iff D.top _ rfl).2 D⟩

theorem Dg.comp {K : ℕ} {a η L : Ord} {ι κ : Type} {p y : ι → Ord} (D : Dg R K a η L p y) (f : κ → ι) :
    Dg R K a η L (p ∘ f) (y ∘ f) :=
  ⟨fun _ => D.top _, fun _ => D.fix _, fun _ _ => D.lt _ _, fun _ _ => D.le _ _, fun _ _ _ => D.add _ _ _,
    fun k h1 h2 _ _ => D.row k h1 h2 _ _, fun _ => D.above _, fun _ => D.abs _⟩

/-- **(R1)** for finite diagrams with addition. -/
theorem dg_one (hR : presents A true R) (h1 : A 1) {K : ℕ} (hK : ∀ q, 1 ≤ q → q ≤ K → A q) {a b η : Ord}
    (h : R 1 a b) (hη : η < a) {ι : Type} [Fintype ι] {p : ι → Ord} (hp : ∀ i, p i < b) :
    ∃ y, Dg R K a η a p y := by
  obtain ⟨y, D⟩ := dg_one_fin hR h1 hK h hη (p := p ∘ (Fintype.equivFin ι).symm) fun _ => hp _
  have := D.comp (Fintype.equivFin ι)
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at this
  exact ⟨_, this⟩

/-- **(R2)** for finite diagrams with addition. -/
theorem dg_two (hR : presents A true R) (h1 : A 1) (h2 : A 2) {K : ℕ} (hK : ∀ q, 1 ≤ q → q ≤ K → A q)
    {a b c η : Ord} (h0 : 0 < a) (h : R 1 a b) (h' : R 2 a c) (hη : η < c) {ι : Type} [Fintype ι] {p : ι → Ord}
    (hp : ∀ i, p i < b) : ∃ y, Dg R K a η c p y := by
  obtain ⟨y, D⟩ := dg_two_fin hR h1 h2 hK h0 h h' hη (p := p ∘ (Fintype.equivFin ι).symm) fun _ => hp _
  have := D.comp (Fintype.equivFin ι)
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at this
  exact ⟨_, this⟩

/-- A row contains only pairs of the rows below it. -/
theorem row_down (hR : presents A true R) {k l : ℕ} (hl : 0 < l) (hA : A l) (hk : A k) (hlk : l ≤ k) {x y : Ord}
    (h : R k x y) : R l x y := by
  have H := (hR.2 k (by omega) hk x y).1 h
  exact (hR.2 l hl hA x y).2 ⟨H.1, fun bs hbs => H.2 bs (hbs.trans hlk)⟩

/-- The target of a strict pair of a row `k ≥ 2` is additively indecomposable. -/
theorem target_principal (hR : presents A true R) (h1 : A 1) {k : ℕ} (hk : 2 ≤ k) (hA : A k) {x y : Ord}
    (h : R k x y) (hxy : x < y) : IsPrincipal (· + ·) y := by
  obtain ⟨x0, px⟩ := principal_of_row hR h1 (row_down hR Nat.one_pos h1 hA (by omega) h) hxy
  have S := Sg.ex (m := 2) (r := 0) (Sg.ex (m := 1) (r := 2)
    (sg_not_add (R := R) (A := A) (i := 1) (j := 2) (l := 0) 0 (by omega) (by omega) (by omega)))
  intro u v hu hv
  by_contra hc
  obtain ⟨e, he, H⟩ := (S.transfer hR (by omega) hA hk (pos_iff_ne_zero.2 x0) h (fun _ => 0)
    (fun i hi => absurd hi (Nat.not_lt_zero i))).2 ⟨![u, v], fun i => by fin_cases i <;> assumption, by
      rintro ⟨w, hw, H⟩
      refine H fun hh => hc ?_
      change u + v = w 0 at hh
      change u + v < y
      rw [hh]; exact hw 0⟩
  refine H ⟨fun _ => e 0 + e 1, fun _ => px (he 0) (he 1), fun hh => hh ?_⟩
  rfl

end LogicUnity.CrossRepo.PatMat.Add
