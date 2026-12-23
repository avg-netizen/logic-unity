import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinCopy

/-!
# Minimal copies of arbitrary patterns in the finite language

The relations are those of the level `fin`: order, sums, closed, 1, indecomposable, x·m = y for a mark m, "m is a mark", and consecutive marks. Here the
patterns are arbitrary finite sets of signed facts, not only the decomposed ones.

* `press`, `press_yh`: moving points down as in `collapse` keeps all facts, true or false, if the tuple has no point at two neighbouring places of the
  sequence 1, ω, ω^ω, ω^(ω²), …
* `small`: so in a minimal copy of any pattern with n points the marks are among ω^(ω^j), j < 2·n.
* `T D K`: the pattern D in the language with the maps x ↦ x·ω^(ω^j), if K says which points are 1 or marks, and which ones. It has one more point, 1.
* `lift_min`: **every minimal copy of D is, with 1 added, a minimal copy of one of the patterns T D K**, and there are finitely many K.
-/

namespace LogicUnity.CrossRepo.MainMeasLab
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- The tuple with the point 1 in front. -/
noncomputable def pre (x : Fin n → (plus r h).Iter I) : Fin (n+1) → (plus r h).Iter I := Fin.cons (qp r h 0) x

theorem pre_zero (x : Fin n → (plus r h).Iter I) : pre r h x 0 = qp r h 0 := rfl
theorem pre_succ (x : Fin n → (plus r h).Iter I) (a : Fin n) : pre r h x a.succ = x a := rfl

/-- The place after the move. -/
def sh (E v : ℕ) : ℕ := if v ≤ E then v else v - 1

/-- **Points moved down**, with the places of 1 and of the marks. -/
theorem press {E : ℕ} (hE : 1 ≤ E) (x : Fin n → (plus r h).Iter I) : ∃ y ≤ x, (∀ f : Fx n, f.In (fun _ => False) → (fholds r h x f ↔ fholds r h y f)) ∧
    (∀ j, j ≠ E → ∀ a b, imul r h j (x a) = x b ↔ imul r h (cl E j) (y a) = y b) ∧ ∀ v, v ≠ E + 1 → ∀ a, x a = qp r h v ↔ y a = qp r h (sh E v) := by
  obtain ⟨y, y1, y2, y3⟩ := collapse r h hE (pre r h x)
  have y0 : y 0 = qp r h 0 := (y2 (.base (.one 0)) trivial).mp rfl
  refine ⟨y ∘ Fin.succ, fun a => y1 a.succ, fun f hf => ?_, fun j hj a b => y3 j hj a.succ b.succ, fun v hv a => ?_⟩
  · have := y2 (f.map Fin.succ) (in_map _ hf)
    rwa [fholds_map, fholds_map] at this
  · cases v with
    | zero => exact (y2 (.base (.one a.succ)) trivial)
    | succ j =>
      have := y3 j (by omega) 0 a.succ
      rw [y0, pre_zero, pre_succ] at this
      have e1 : imul r h j (qp r h 0 : (plus r h).Iter I) = pow r h j := mul_one' r h j
      have e2 : imul r h (cl E j) (qp r h 0 : (plus r h).Iter I) = pow r h (cl E j) := mul_one' r h _
      rw [e1, e2] at this
      have e3 : (qp r h (sh E (j+1)) : (plus r h).Iter I) = pow r h (cl E j) := by
        unfold sh cl
        by_cases c : j < E
        · rw [if_pos c, if_pos (by omega)]; rfl
        · rw [if_neg c, if_neg (by omega)]
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          rfl
      rw [e3, eq_comm, Function.comp, eq_comm (a := y a.succ)]
      exact this

theorem mark_qp {p : (plus r h).Iter I} : Mark r h p ↔ ∃ j, p = qp r h (j+1) := Iff.rfl

/-- Which facts hold depends on the low facts, the places, and the products by the marks of the tuple. -/
theorem yh_split (x : Fin n → (plus r h).Iter I) (c : Cd) (hc : In n c) : yh r h x c hc ↔
    if c.1 < 5 then fholds r h x (factx c hc) else if c.1 = 5 then ∃ j, x ⟨_, hc.2.1⟩ = qp r h (j+1) ∧ imul r h j (x ⟨_, hc.1⟩) = x ⟨_, hc.2.2⟩
      else if c.1 = 6 then ∃ j, x ⟨_, hc.1⟩ = qp r h (j+1) else ∃ v, x ⟨_, hc.1⟩ = qp r h v ∧ x ⟨_, hc.2.1⟩ = qp r h (v+1) := by
  unfold yh; split_ifs <;> exact Iff.rfl

/-- **Moving down keeps all facts**, if two neighbouring places are free. -/
theorem press_yh {E : ℕ} (hE : 1 ≤ E) (x : Fin n → (plus r h).Iter I) (no : ∀ a, x a ≠ qp r h E ∧ x a ≠ qp r h (E+1)) :
    ∃ y ≤ x, (∀ c hc, yh r h x c hc ↔ yh r h y c hc) ∧ ∀ v, v ≠ E + 1 → ∀ a, x a = qp r h v ↔ y a = qp r h (sh E v) := by
  obtain ⟨y, y1, y2, y3, y4⟩ := press r h hE x
  refine ⟨y, y1, fun c hc => ?_, y4⟩
  have ne {a v} (e : x a = qp r h v) : v ≠ E ∧ v ≠ E + 1 := ⟨fun c => (no a).1 (c ▸ e), fun c => (no a).2 (c ▸ e)⟩
  -- places come from places
  have bk {a u} (e : y a = qp r h u) : ∃ v, x a = qp r h v ∧ sh E v = u := by
    cases u with
    | zero => exact ⟨0, (y4 0 (by omega) a).mpr (by rw [e]; rfl), by simp [sh]⟩
    | succ k =>
      have : ∃ v, v ≠ E + 1 ∧ sh E v = k + 1 := by
        by_cases c : k + 1 ≤ E
        · exact ⟨k+1, by omega, if_pos c⟩
        · exact ⟨k+2, by omega, by unfold sh; rw [if_neg (by omega)]; rfl⟩
      obtain ⟨v, h1, h2⟩ := this
      exact ⟨v, (y4 v h1 a).mpr (by rw [e, h2]), h2⟩
  have fw {a v} (e : x a = qp r h v) : y a = qp r h (sh E v) := (y4 v (ne e).2 a).mp e
  rw [yh_split, yh_split]
  split_ifs with c1 c2 c3
  · exact y2 _ (in_low hc c1)
  · constructor
    · rintro ⟨j, e, m⟩
      have k := ne e
      refine ⟨cl E j, ?_, (y3 j (by omega) _ _).mp m⟩
      rw [fw e]; congr 1; unfold sh cl; split_ifs <;> omega
    · rintro ⟨i, e, m⟩
      obtain ⟨v, e', s⟩ := bk e
      have k := ne e'
      obtain ⟨j, rfl⟩ : ∃ j, v = j + 1 := ⟨v - 1, by unfold sh at s; split_ifs at s <;> omega⟩
      refine ⟨j, e', (y3 j (by omega) _ _).mpr ?_⟩
      have : cl E j = i := by unfold sh at s; unfold cl; split_ifs at s ⊢ <;> omega
      rw [this]; exact m
  · constructor
    · rintro ⟨j, e⟩
      have k := ne e
      refine ⟨sh E (j+1) - 1, ?_⟩
      rw [fw e]; congr 1; unfold sh; split_ifs <;> omega
    · rintro ⟨i, e⟩
      obtain ⟨v, e', s⟩ := bk e
      exact ⟨v - 1, by rw [e']; congr 1; unfold sh at s; split_ifs at s <;> omega⟩
  · constructor
    · rintro ⟨v, e, e'⟩
      have k := ne e
      have k' := ne e'
      refine ⟨sh E v, fw e, ?_⟩
      rw [fw e']; congr 1; unfold sh; split_ifs <;> omega
    · rintro ⟨i, e, e'⟩
      obtain ⟨v, d, s⟩ := bk e
      obtain ⟨v', d', s'⟩ := bk e'
      have k := ne d
      have k' := ne d'
      refine ⟨v, d, ?_⟩
      rw [d']; congr 1; unfold sh at s s'; split_ifs at s s' <;> omega

variable {D : Dat} {x : Fin D.1 → (plus r h).Iter I}

/-- In a minimal copy every place above 1 has one of the two places before it. -/
theorem red' (M : Minimal (CopY r h D) x) {b : Fin D.1} {v : ℕ} (e : x b = qp r h v) (hv : 1 ≤ v) :
    ∃ u, (u = 0 ∨ ∃ a, x a = qp r h u) ∧ (u + 1 = v ∨ u + 2 = v) := by
  by_cases s : v ≤ 2
  · exact ⟨0, .inl rfl, by omega⟩
  by_contra no
  push Not at no
  obtain ⟨E, rfl⟩ : ∃ E, v = E + 2 := ⟨v - 2, by omega⟩
  obtain ⟨y, y1, y2, y3⟩ := press_yh r h (E := E) (by omega) x fun a =>
    ⟨fun c => (no E (.inr ⟨a, c⟩)).2 rfl, fun c => (no (E+1) (.inr ⟨a, c⟩)).1 rfl⟩
  have eq : y = x := le_antisymm y1 (M.le_of_le (fun f hf hc => (y2 _ hc).symm.trans (M.prop f hf hc)) y1)
  have := (y3 (E+2) (by omega) b).mp e
  rw [eq, e] at this
  have := (qp_strict r h).injective this
  unfold sh at this; split_ifs at this <;> omega

/-- **In a minimal copy of a pattern with n points the marks are among ω^(ω^j), j < 2·n.** -/
theorem small (M : Minimal (CopY r h D) x) {b : Fin D.1} {v : ℕ} (e : x b = qp r h v) : v ≤ 2 * D.1 := by
  classical
  let w (a : Fin D.1) : ℕ := if H : ∃ v, x a = qp r h v then H.choose else 0
  have hw {a v} (e : x a = qp r h v) : w a = v := by
    have H : ∃ v, x a = qp r h v := ⟨v, e⟩
    simp only [w, dif_pos H]
    exact (qp_strict r h).injective (H.choose_spec.symm.trans e)
  let S : Finset ℕ := insert 0 (Finset.univ.image w)
  have mS {a v} (e : x a = qp r h v) : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hw e⟩)
  have b1 := chain_bound (S := S) (fun k hk z => by
    obtain ⟨a, -, ea⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hk).resolve_left z)
    have ea : x a = qp r h k := by
      by_cases H : ∃ v, x a = qp r h v
      · obtain ⟨v, e⟩ := H
        rw [← ea, hw e]; exact e
      · simp only [w, dif_neg H] at ea; exact absurd ea.symm z
    obtain ⟨u, hu, hk⟩ := red' r h M ea (by omega)
    have uS : u ∈ S := hu.elim (fun e => e ▸ Finset.mem_insert_self _ _) fun ⟨a, e⟩ => mS e
    rcases hk with hk | hk
    · exact .inl ⟨by rw [← hk]; exact uS, by omega⟩
    · exact .inr ⟨by rw [← hk]; exact uS, by omega⟩) v (mS e)
  have b2 : (S.filter (· < v)).card < S.card := Finset.card_lt_card ⟨Finset.filter_subset _ _, fun s =>
    lt_irrefl _ (Finset.mem_filter.mp (s (mS e))).2⟩
  have b3 : S.card ≤ D.1 + 1 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (by simp)))
  omega

end

/-! ### The pattern in the old language -/

/-- The fact "point a is number v of 1, ω, ω^ω, …"; the point 0 is 1. -/
def qc (v a : ℕ) : Cd := if v = 0 then (3, a, a, a) else (5 + (v-1), 0, a, 0)

/-- What K says about the point a, which is point a + 1 of the new pattern: `K a = 0`: neither 1 nor a mark; `K a = v + 1`: number v. -/
def pf (D : Dat) (K : List ℕ) (a : ℕ) : List (Cd × Bool) :=
  if K.getD a 0 = 0 then (List.range (2 * D.1 + 1)).map fun v => (qc v (a+1), false) else [(qc (K.getD a 0 - 1) (a+1), true)]

/-- The fact in the old language. -/
def lf (K : List ℕ) (f : Cd × Bool) : List (Cd × Bool) :=
  if f.1.1 < 5 then [((f.1.1, f.1.2.1 + 1, f.1.2.2.1 + 1, f.1.2.2.2 + 1), f.2)]
  else if f.1.1 = 5 ∧ 2 ≤ K.getD f.1.2.2.1 0 then [((5 + (K.getD f.1.2.2.1 0 - 2), f.1.2.1 + 1, f.1.2.2.2 + 1, 0), f.2)] else []

/-- **The pattern D with the places K in the old language**, on one more point. -/
def T (D : Dat) (K : List ℕ) : Dat :=
  (D.1 + 1, ((3, 0, 0, 0), true) :: ((List.range D.1).flatMap (pf D K) ++ D.2.flatMap (lf K)))

theorem mem_T {D : Dat} {K : List ℕ} {g : Cd × Bool} :
    g ∈ (T D K).2 ↔ g = ((3, 0, 0, 0), true) ∨ (∃ a < D.1, g ∈ pf D K a) ∨ ∃ f ∈ D.2, g ∈ lf K f := by
  simp [T]

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem fact_qc {n : ℕ} {X : Fin (n+1) → (plus r h).Iter I} (X0 : X 0 = qp r h 0) {v a : ℕ} (hc : In (n+1) (qc v (a+1))) (ha : a < n) :
    fholds r h X (factx (qc v (a+1)) hc) ↔ X (Fin.succ ⟨a, ha⟩) = qp r h v := by
  cases v with
  | zero => exact Iff.rfl
  | succ j =>
    refine (fact_mul r h X (j := j) (a := 0) (b := a+1) (c := 0) hc).trans ?_
    have e1 : imul r h j (qp r h 0 : (plus r h).Iter I) = qp r h (j+1) := mul_one' r h j
    change imul r h j (X 0) = _ ↔ _
    rw [X0, e1]; exact eq_comm

/-- A low fact at the shifted points. -/
theorem fact_low {n : ℕ} (X : Fin (n+1) → (plus r h).Iter I) {c : Cd} (l : c.1 < 5) (hc : In n c)
    (hc' : In (n+1) (c.1, c.2.1 + 1, c.2.2.1 + 1, c.2.2.2 + 1)) :
    fholds r h X (factx (c.1, c.2.1 + 1, c.2.2.1 + 1, c.2.2.2 + 1) hc') ↔ fholds r h (X ∘ Fin.succ) (factx c hc) := by
  rw [← fholds_map]
  refine iff_of_eq (congrArg _ ?_)
  obtain ⟨k, a, b, d⟩ := c
  have l : k < 5 := l
  simp only [factx, fact]
  split_ifs <;> rfl

/-- K gives the places of the tuple. -/
def Pl {n : ℕ} (K : List ℕ) (x : Fin n → (plus r h).Iter I) : Prop := ∀ (a : Fin n) v, K.getD a 0 = v + 1 ↔ x a = qp r h v

variable {D : Dat} {x : Fin D.1 → (plus r h).Iter I} {K : List ℕ}

/-- A copy with the places K gives a copy of the pattern in the old language. -/
theorem up_copy (H : CopY r h D x) (P : Pl r h K x) (len : K.length = D.1) : Cop r h (patx (T D K)) (pre r h x) := by
  refine (cop_codes r h (T D K) _).mpr fun g hg hc => ?_
  rcases mem_T.mp hg with rfl | ⟨a, ha, hg⟩ | ⟨f, hf, hg⟩
  · exact iff_of_true rfl rfl
  · unfold pf at hg
    split_ifs at hg with k
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hg
      refine (fact_qc r h (pre_zero r h x) hc ha).trans (iff_of_false (fun e => ?_) Bool.false_ne_true)
      have := (P ⟨a, ha⟩ v).mpr e
      simp only at this; omega
    · obtain rfl := List.mem_singleton.mp hg
      exact (fact_qc r h (pre_zero r h x) hc ha).trans (iff_of_true ((P ⟨a, ha⟩ _).mp (by simp only; omega)) rfl)
  · unfold lf at hg
    split_ifs at hg with c1 c2
    · obtain rfl := List.mem_singleton.mp hg
      have hc' : In D.1 f.1 := ⟨Nat.lt_of_succ_lt_succ hc.1, Nat.lt_of_succ_lt_succ hc.2.1, Nat.lt_of_succ_lt_succ hc.2.2⟩
      exact (fact_low r h (pre r h x) c1 hc' hc).trans ((yh_low r h x hc' c1).symm.trans (H f hf hc'))
    · obtain rfl := List.mem_singleton.mp hg
      have m : f.1.2.2.1 < D.1 := by
        by_contra c
        rw [List.getD_eq_default _ _ (by omega)] at c2; omega
      have hc' : In D.1 f.1 := ⟨Nat.lt_of_succ_lt_succ hc.1, m, Nat.lt_of_succ_lt_succ hc.2.1⟩
      have e : x ⟨_, m⟩ = pow r h (K.getD f.1.2.2.1 0 - 2) :=
        (P ⟨_, m⟩ (K.getD f.1.2.2.1 0 - 2 + 1)).mp (by simp only; omega)
      refine (fact_mul r h _ hc).trans ?_
      rw [← H f hf hc', yh_tim r h x hc' c2.1, e, tim_pow]; rfl
    · exact absurd hg List.not_mem_nil

/-- **A minimal copy of the pattern in the old language gives a copy of D.** The places K are those of some copy of D. -/
theorem down_copy (H : CopY r h D x) (P : Pl r h K x) (len : K.length = D.1) (bd : ∀ a v, x a = qp r h v → v ≤ 2 * D.1)
    {z : Fin (D.1 + 1) → (plus r h).Iter I} (M : Minimal (Cop r h (patx (T D K))) z) : z 0 = qp r h 0 ∧ CopY r h D (z ∘ Fin.succ) := by
  have Z := (cop_codes r h (T D K) z).mp M.prop
  have z0 : z 0 = qp r h 0 := (Z _ (mem_T.mpr (.inl rfl)) ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _⟩).mpr rfl
  have inq {v a : ℕ} (ha : a < D.1) : In (D.1 + 1) (qc v (a+1)) := by
    unfold qc; split_ifs
    · exact ⟨Nat.succ_lt_succ ha, Nat.succ_lt_succ ha, Nat.succ_lt_succ ha⟩
    · exact ⟨Nat.succ_pos _, Nat.succ_lt_succ ha, Nat.succ_pos _⟩
  have kb (a : Fin D.1) : K.getD a 0 ≤ 2 * D.1 + 1 := by
    by_contra c
    have := bd a _ ((P a (K.getD a 0 - 1)).mp (by omega))
    omega
  have pos (a : Fin D.1) {v} (e : K.getD a 0 = v + 1) : z a.succ = qp r h v := by
    have := (Z (qc v (a+1), true) (mem_T.mpr (.inr (.inl ⟨a, a.2, by rw [pf, if_neg (by omega), e]; exact List.mem_singleton_self _⟩))) (inq a.2)).mpr rfl
    exact (fact_qc r h z0 (inq a.2) a.2).mp this
  -- a point without a place gets none
  have neg (a : Fin D.1) (e : K.getD a 0 = 0) (v) : z a.succ ≠ qp r h v := by
    intro hv
    by_cases l : v ≤ 2 * D.1
    · have := (Z (qc v (a+1), false) (mem_T.mpr (.inr (.inl ⟨a, a.2, by
        rw [pf, if_pos e]; exact List.mem_map.mpr ⟨v, List.mem_range.mpr (by omega), rfl⟩⟩))) (inq a.2)).mp ((fact_qc r h z0 (inq a.2) a.2).mpr hv)
      exact Bool.false_ne_true this
    have hE : 1 ≤ 2 * D.1 := by have := a.2; omega
    obtain ⟨y, y1, y2, y3⟩ := collapse r h hE z
    have y0 : y 0 = qp r h 0 := (y2 (.base (.one 0)) trivial).mp z0
    have keep {j p q : ℕ} (l : j < 2 * D.1) (hp : p < D.1 + 1) (hq : q < D.1 + 1) : imul r h j (y ⟨p, hp⟩) = y ⟨q, hq⟩ ↔ imul r h j (z ⟨p, hp⟩) = z ⟨q, hq⟩ := by
      have := y3 j (by omega) ⟨p, hp⟩ ⟨q, hq⟩
      rw [cl, if_pos l] at this
      exact this.symm
    have kq {v b : ℕ} (l : v ≤ 2 * D.1) (hb : b < D.1) : y (Fin.succ ⟨b, hb⟩) = qp r h v ↔ z (Fin.succ ⟨b, hb⟩) = qp r h v := by
      cases v with
      | zero => exact (y2 (.base (.one (Fin.succ ⟨b, hb⟩))) trivial).symm
      | succ j =>
        have := keep (j := j) (p := 0) (q := b+1) (by omega) (Nat.succ_pos _) (by omega)
        have e1 : imul r h j (qp r h 0 : (plus r h).Iter I) = qp r h (j+1) := mul_one' r h j
        change imul r h j (y 0) = _ ↔ imul r h j (z 0) = _ at this
        rw [y0, z0, e1] at this
        rw [eq_comm, eq_comm (a := z _)]; exact this
    have cy : Cop r h (patx (T D K)) y := by
      refine (cop_codes r h (T D K) y).mpr fun g hg hc => (Iff.trans ?_ (Z g hg hc))
      rcases mem_T.mp hg with rfl | ⟨b, hb, hg⟩ | ⟨f, hf, hg⟩
      · exact iff_of_true y0 z0
      · unfold pf at hg
        split_ifs at hg with k
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
          exact (fact_qc r h y0 hc hb).trans ((kq (by have := List.mem_range.mp hv; omega) hb).trans (fact_qc r h z0 hc hb).symm)
        · obtain rfl := List.mem_singleton.mp hg
          exact (fact_qc r h y0 hc hb).trans ((kq (by have := kb ⟨b, hb⟩; simp only at this; omega) hb).trans (fact_qc r h z0 hc hb).symm)
      · unfold lf at hg
        split_ifs at hg with c1 c2
        · obtain rfl := List.mem_singleton.mp hg
          exact (y2 _ (in_low hc c1)).symm
        · obtain rfl := List.mem_singleton.mp hg
          have m : f.1.2.2.1 < D.1 := by
            by_contra c
            rw [List.getD_eq_default _ _ (by omega)] at c2; omega
          refine (fact_mul r h y hc).trans (Iff.trans ?_ (fact_mul r h z hc).symm)
          exact keep (by have := kb ⟨_, m⟩; simp only at this; omega) _ _
        · exact absurd hg List.not_mem_nil
    have eq : y = z := le_antisymm y1 (M.le_of_le cy y1)
    obtain ⟨J, rfl⟩ : ∃ J, v = J + 1 := ⟨v - 1, by omega⟩
    have sh (k) (hk : k ≠ 2 * D.1) : z a.succ = qp r h (k+1) ↔ z a.succ = qp r h (cl (2 * D.1) k + 1) := by
      have := y3 k hk 0 a.succ
      have e1 (j) : imul r h j (qp r h 0 : (plus r h).Iter I) = qp r h (j+1) := mul_one' r h j
      rw [eq, z0, e1, e1] at this
      rw [eq_comm, this, eq_comm]
    rcases Nat.lt_or_ge (2 * D.1) J with c | c
    · have := (sh J (by omega)).mp hv
      have := (qp_strict r h).injective (hv.symm.trans this)
      rw [cl, if_neg (by omega)] at this; omega
    · have := (sh (J+1) (by omega)).mpr (by rw [cl, if_neg (by omega)]; exact hv)
      have := (qp_strict r h).injective (hv.symm.trans this); omega
  -- the same places as x
  have pl (a : Fin D.1) (v) : z a.succ = qp r h v ↔ x a = qp r h v := by
    rw [← P a v]
    refine ⟨fun e => ?_, pos a⟩
    rcases Nat.eq_zero_or_pos (K.getD a 0) with c | c
    · exact absurd e (neg a c v)
    · have := pos a (v := K.getD a 0 - 1) (by omega)
      have := (qp_strict r h).injective (this.symm.trans e); omega
  refine ⟨z0, fun f hf hc => ?_⟩
  by_cases c1 : f.1.1 < 5
  · rw [yh_low r h _ hc c1, ← fact_low r h z c1 hc ⟨Nat.succ_lt_succ hc.1, Nat.succ_lt_succ hc.2.1, Nat.succ_lt_succ hc.2.2⟩]
    exact Z _ (mem_T.mpr (.inr (.inr ⟨f, hf, by rw [lf, if_pos c1]; exact List.mem_singleton_self _⟩))) _
  have Hf := H f hf hc
  rw [yh_split, if_neg c1] at Hf ⊢
  split_ifs at Hf ⊢ with c2 c3
  · by_cases k : 2 ≤ K.getD f.1.2.2.1 0
    · have e : z (Fin.succ ⟨_, hc.2.1⟩) = pow r h (K.getD f.1.2.2.1 0 - 2) := pos ⟨_, hc.2.1⟩ (v := K.getD f.1.2.2.1 0 - 2 + 1) (by simp only; omega)
      have hc' : In (D.1 + 1) (5 + (K.getD f.1.2.2.1 0 - 2), f.1.2.1 + 1, f.1.2.2.2 + 1, 0) := ⟨Nat.succ_lt_succ hc.1, Nat.succ_lt_succ hc.2.2, Nat.succ_pos _⟩
      refine Iff.trans ?_ (Z ((5 + (K.getD f.1.2.2.1 0 - 2), f.1.2.1 + 1, f.1.2.2.2 + 1, 0), f.2)
        (mem_T.mpr (.inr (.inr ⟨f, hf, by rw [lf, if_neg c1, if_pos ⟨c2, k⟩]; exact List.mem_singleton_self _⟩))) hc')
      refine Iff.trans ?_ (fact_mul r h z hc').symm
      exact Iff.trans (by rw [Function.comp, e]; exact Iff.rfl) (tim_pow r h _ (z (Fin.succ ⟨_, hc.1⟩)) (z (Fin.succ ⟨_, hc.2.2⟩)))
    · have no (j) : x ⟨_, hc.2.1⟩ ≠ qp r h (j+1) := fun e => k (by have := (P ⟨_, hc.2.1⟩ (j+1)).mpr e; simp only at this; omega)
      exact iff_of_false (fun ⟨j, e, _⟩ => no j ((pl _ _).mp e)) fun t => by obtain ⟨j, e, _⟩ := Hf.mpr t; exact no j e
  · exact (exists_congr fun j => pl _ _).trans Hf
  · exact (exists_congr fun v => and_congr (pl _ _) (pl _ _)).trans Hf

variable [WellFoundedLT I]

/-- **A minimal copy of D is, with 1 added, a minimal copy of one of finitely many patterns in the old language.** -/
theorem lift_min (M : Minimal (CopY r h D) x) : ∃ K : List ℕ, K.length = D.1 ∧ (∀ k ∈ K, k < 2 * D.1 + 2) ∧
    Minimal (Cop r h (patx (T D K))) (pre r h x) := by
  classical
  have := iter_wf r h I
  let w (a : Fin D.1) : ℕ := if H : ∃ v, x a = qp r h v then H.choose + 1 else 0
  have hw (a v) : w a = v + 1 ↔ x a = qp r h v := by
    by_cases H : ∃ v, x a = qp r h v
    · simp only [w, dif_pos H, Nat.add_right_cancel_iff]
      exact ⟨fun e => e ▸ H.choose_spec, fun e => (qp_strict r h).injective (H.choose_spec.symm.trans e)⟩
    · simp only [w, dif_neg H]
      exact iff_of_false (by omega) fun e => H ⟨v, e⟩
  have P : Pl r h (List.ofFn w) x := fun a v => by
    rw [← hw a v]; simp [List.getD_eq_getElem?_getD]
  have len : (List.ofFn w).length = D.1 := List.length_ofFn
  refine ⟨List.ofFn w, len, fun k hk => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hk
    by_contra c
    have := small r h M ((hw a (w a - 1)).mp (by omega)); omega
  · obtain ⟨z, le, Mz⟩ := exists_minimal_le_of_wellFoundedLT (α := Fin (D.1 + 1) → (plus r h).Iter I) (Cop r h (patx (T D (List.ofFn w)))) _
      (up_copy r h M.prop P len)
    obtain ⟨z0, cz⟩ := down_copy r h M.prop P len (fun a v e => small r h M e) Mz
    have l : z ∘ Fin.succ ≤ x := fun a => le a.succ
    have eq : z ∘ Fin.succ = x := le_antisymm l (M.le_of_le cz l)
    have : z = pre r h x := funext fun a => by
      refine Fin.cases z0 (fun a => ?_) a
      rw [pre_succ]; exact congrFun eq a
    rw [← this]; exact Mz

end

end LogicUnity.CrossRepo.MainMeasLab

#print axioms LogicUnity.CrossRepo.MainMeasLab.small
#print axioms LogicUnity.CrossRepo.MainMeasLab.lift_min
