import LogicUnity.CrossRepo.RoadWeakBaseClosMain
import LogicUnity.CrossRepo.RoadCrossRootMainMeasStrName

/-!
# WEAK BASE: in the model ℕ the coded names are the names
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-- The coded functions as functions on ℕ. -/
noncomputable def ln (s : ℕ) : ℕ := len (𝔐 := standard) s
noncomputable def en (s i : ℕ) : ℕ := ent (𝔐 := standard) s i
noncomputable def f1 (s : ℕ) : ℕ := fst (𝔐 := standard) s
noncomputable def f2 (s : ℕ) : ℕ := snd (𝔐 := standard) s
def pr (x y : ℕ) : ℕ := RCA0.pair (𝔐 := standard) x y
def Lt (L : Set ℕ) (x y : ℕ) : Prop := Less (𝔐 := standard) L x y

theorem le_std (a b : ℕ) : (LE.le (α := standard.N) a b) ↔ a ≤ b := Nat.le_iff_lt_or_eq.symm

theorem lexS_N {L : Set ℕ} {s t : ℕ} : LexS (𝔐 := standard) L s t ↔ ∃ k : ℕ, k < ln t ∧ k ≤ ln s ∧ (∀ i : ℕ, i < k → en s i = en t i) ∧ (k = ln s ∨ k < ln s ∧ Lt L (en s k) (en t k)) :=
  exists_congr (α := ℕ) fun _ => and_congr Iff.rfl (and_congr (le_std _ _) Iff.rfl)
theorem cut_N {L : Set ℕ} {a t k : ℕ} : Cut (𝔐 := standard) L a t k ↔ k ≤ ln a ∧ (∀ i : ℕ, i < k → ¬ Lt L (en a i) t) ∧ ∀ i : ℕ, i < ln a → k ≤ i → Lt L (en a i) t :=
  and_congr (le_std _ _) (and_congr Iff.rfl (forall_congr' (α := ℕ) fun _ => imp_congr Iff.rfl (imp_congr (le_std _ _) Iff.rfl)))
theorem put_N {L : Set ℕ} {a j c : ℕ} : PutR (𝔐 := standard) L a j c ↔ ∃ k : ℕ, k < ln a + 1 ∧ (Cut (𝔐 := standard) L a j k ∧ ln c = k + 1 ∧ (∀ i : ℕ, i < k → en c i = en a i) ∧ en c k = j) := Iff.rfl
theorem add_N {L : Set ℕ} {a b c : ℕ} : AddR (𝔐 := standard) L a b c ↔ (ln b = 0 ∧ c = a) ∨ (¬ ln b = 0 ∧ ∃ k : ℕ, k < ln a + 1 ∧ (Cut (𝔐 := standard) L a (en b 0) k ∧ ln c = k + ln b ∧ (∀ i : ℕ, i < k → en c i = en a i) ∧
    ∀ i : ℕ, i < ln b → en c (k + i) = en b i)) := Iff.rfl

/-- s codes the list l, entry by entry by R. -/
def Dc {B : Type} (R : ℕ → B → Prop) (s : ℕ) (l : List B) : Prop := IsSeq (𝔐 := standard) s ∧ ln s = l.length ∧ ∀ i (h : i < l.length), R (en s i) l[i]

/-- R respects order and equality. -/
def Fa {B : Type} [LinearOrder B] (L : Set ℕ) (R : ℕ → B → Prop) : Prop := ∀ x y a b, R x a → R y b → ((Lt L x y ↔ a < b) ∧ (x = y ↔ a = b))

section
variable {B : Type} [LinearOrder B] {L : Set ℕ} {R : ℕ → B → Prop} (F : Fa L R) {s t u : ℕ} {l l' l'' : List B}

omit [LinearOrder B] in
theorem dc_ex (l : List B) (h : ∀ b ∈ l, ∃ x, R x b) : ∃ s, Dc R s l := by
  let P (i y : standard.N) : Prop := ∀ h : (show ℕ from i) < l.length, R y l[(show ℕ from i)]
  obtain ⟨s, h1, h2, h3⟩ := exists_seq (𝔐 := standard) (R := P) ((Fn0.memF (𝔐 := standard) (X := relSet P) (Set.mem_univ _) (.pair (.var 0) (.var 1))).of_iff fun v => mem_relSet.symm) l.length
    fun i hi => by obtain ⟨x, hx⟩ := h _ (List.getElem_mem (l := l) (n := i) hi); exact ⟨x, fun _ => hx⟩
  exact ⟨s, h1, h2, fun i hi => h3 i hi hi⟩

include F
theorem dc_eq (h : Dc R s l) (k : Dc R t l') : s = t ↔ l = l' := by
  constructor
  · rintro rfl
    have e : l.length = l'.length := h.2.1.symm.trans k.2.1
    exact List.ext_getElem e fun i h1 h2 => (F _ _ _ _ (h.2.2 i h1) (k.2.2 i h2)).2.mp rfl
  · rintro rfl
    exact seq_ext (𝔐 := standard) h.1 k.1 (h.2.1.trans k.2.1.symm) fun i hi => (F _ _ _ _ (h.2.2 i (h.2.1 ▸ hi)) (k.2.2 i (h.2.1 ▸ hi))).2.mpr rfl

theorem dc_lex (h : Dc R s l) (k : Dc R t l') : LexS (𝔐 := standard) L s t ↔ l < l' := by
  obtain ⟨-, h1, h2⟩ := h; obtain ⟨-, k1, k2⟩ := k
  rw [List.lt_iff_exists, lexS_N, h1, k1]
  constructor
  · rintro ⟨i, a, b, c, d⟩
    have c (j : ℕ) (hj : j < i) : l[j]'(hj.trans_le b) = l'[j]'(hj.trans a) := (F _ _ _ _ (h2 j (hj.trans_le b)) (k2 j (hj.trans a))).2.mp (c j hj)
    rcases d with d | ⟨d, e⟩
    · refine .inl ⟨List.ext_getElem (by rw [List.length_take]; omega) fun j q q' => ?_, by omega⟩
      rw [List.getElem_take]; exact c j (by omega)
    · exact .inr ⟨i, d, a, c, (F _ _ _ _ (h2 i d) (k2 i a)).1.mp e⟩
  · rintro (⟨a, b⟩ | ⟨i, a, b, c, d⟩)
    · refine ⟨l.length, b, le_rfl, fun j hj => ?_, .inl rfl⟩
      refine (F _ _ _ _ (h2 j hj) (k2 j (hj.trans b))).2.mpr ?_
      have := List.getElem_of_eq a hj
      rwa [List.getElem_take] at this
    · exact ⟨i, b, a.le, fun j hj => (F _ _ _ _ (h2 j (hj.trans a)) (k2 j (hj.trans b))).2.mpr (c j hj), .inr ⟨a, (F _ _ _ _ (h2 i a) (k2 i b)).1.mpr d⟩⟩

theorem dc_down (h : Dc R s l) : (∀ i : ℕ, i < ln s → ∀ j : ℕ, j < i → ¬ Lt L (en s j) (en s i)) ↔ l.Pairwise (· ≥ ·) := by
  obtain ⟨-, h1, h2⟩ := h
  rw [List.pairwise_iff_getElem, h1]
  constructor
  · intro q i j hi hj ij
    exact not_lt.mp fun c => q j hj i ij ((F _ _ _ _ (h2 i hi) (h2 j hj)).1.mpr c)
  · intro q i hi j ij c
    exact not_lt.mpr (q j i (ij.trans hi) hi ij) ((F _ _ _ _ (h2 j (ij.trans hi)) (h2 i hi)).1.mp c)
end

/-- The sum of nonincreasing lists, by the head of the second. -/
def cutL {B : Type} [LinearOrder B] (l : List B) (b : B) : List B := l.takeWhile fun a => decide (b ≤ a)

theorem cut_len {B : Type} [LinearOrder B] : ∀ (l : List B) (b : B) (k : ℕ) (hk : k ≤ l.length), (∀ i (h : i < k), b ≤ l[i]) → (∀ h : k < l.length, l[k] < b) → cutL l b = l.take k
  | [], b, k, hk, _, _ => by simp [cutL]
  | a :: l, b, 0, _, _, h => by
    have := h (Nat.succ_pos _)
    simp only [List.getElem_cons_zero] at this
    simp [cutL, this]
  | a :: l, b, k+1, hk, h1, h2 => by
    have h0 := h1 0 (Nat.succ_pos _)
    simp only [List.getElem_cons_zero] at h0
    have := cut_len l b k (Nat.le_of_succ_le_succ hk) (fun i h => by have := h1 (i+1) (Nat.succ_lt_succ h); simpa using this) fun h => by have := h2 (Nat.succ_lt_succ h); simpa using this
    simp only [cutL, List.takeWhile_cons, h0, decide_true, ↓reduceIte, List.take_succ_cons]
    exact congrArg _ this

theorem cut_ex {B : Type} [LinearOrder B] : ∀ (l : List B) (b : B), l.Pairwise (· ≥ ·) → ∃ k, k ≤ l.length ∧ (∀ i (h : i < l.length), i < k → b ≤ l[i]) ∧ ∀ i (h : i < l.length), k ≤ i → l[i] < b
  | [], b, _ => ⟨0, le_rfl, fun i h => absurd h (Nat.not_lt_zero i), fun i h => absurd h (Nat.not_lt_zero i)⟩
  | a :: l, b, d => by
    obtain ⟨d1, d2⟩ := List.pairwise_cons.mp d
    by_cases c : b ≤ a
    · obtain ⟨k, h1, h2, h3⟩ := cut_ex l b d2
      refine ⟨k+1, Nat.succ_le_succ h1, fun i h hi => ?_, fun i h hi => ?_⟩
      · cases i with
        | zero => exact c
        | succ i => simpa using h2 i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ hi)
      · cases i with
        | zero => exact absurd hi (Nat.not_succ_le_zero k)
        | succ i => simpa using h3 i (Nat.lt_of_succ_lt_succ h) (Nat.le_of_succ_le_succ hi)
    · refine ⟨0, Nat.zero_le _, fun i _ hi => absurd hi (Nat.not_lt_zero i), fun i h _ => ?_⟩
      cases i with
      | zero => exact not_le.mp c
      | succ i => exact lt_of_le_of_lt (d1 _ (List.getElem_mem _)) (not_le.mp c)

section
variable {B : Type} [LinearOrder B] {L : Set ℕ} {R : ℕ → B → Prop} (F : Fa L R) {s t u : ℕ} {l l' l'' : List B}
include F

theorem dc_cut (h : Dc R s l) (d : l.Pairwise (· ≥ ·)) {x : ℕ} {b : B} (hx : R x b) (k : ℕ) : Cut (𝔐 := standard) L s x k ↔ k ≤ l.length ∧ cutL l b = l.take k := by
  obtain ⟨-, h1, h2⟩ := h
  rw [cut_N, h1]
  constructor
  · rintro ⟨c1, c2, c3⟩
    exact ⟨c1, cut_len l b k c1 (fun i hi => not_lt.mp fun c => c2 i hi ((F _ _ _ _ (h2 i (hi.trans_le c1)) hx).1.mpr c)) fun hk => (F _ _ _ _ (h2 k hk) hx).1.mp (c3 k hk le_rfl)⟩
  · rintro ⟨c1, c2⟩
    obtain ⟨k', e1, e2, e3⟩ := cut_ex l b d
    have := cut_len l b k' e1 (fun i hi => e2 i (hi.trans_le e1) hi) fun hk => e3 k' hk le_rfl
    have : k = k' := by have := congrArg List.length (c2.symm.trans this); rw [List.length_take, List.length_take] at this; omega
    subst this
    exact ⟨c1, fun i hi c => not_lt.mpr (e2 i (hi.trans_le c1) hi) ((F _ _ _ _ (h2 i (hi.trans_le c1)) hx).1.mp c), fun i hi ki => (F _ _ _ _ (h2 i hi) hx).1.mpr (e3 i hi ki)⟩

theorem dc_put (h : Dc R s l) (d : l.Pairwise (· ≥ ·)) {x : ℕ} {b : B} (hx : R x b) (h' : Dc R u l'') : PutR (𝔐 := standard) L s x u ↔ l'' = cutL l b ++ [b] := by
  have C := dc_cut F h d hx
  obtain ⟨-, h1, h2⟩ := h; obtain ⟨-, u1, u2⟩ := h'
  rw [put_N, h1, u1]
  constructor
  · rintro ⟨k, -, c, e1, e2, e3⟩
    obtain ⟨c1, c2⟩ := (C k).mp c
    rw [c2]
    refine List.ext_getElem (by rw [List.length_append, List.length_take, List.length_singleton]; omega) fun i q q' => ?_
    rcases Nat.lt_or_ge i k with z | z
    · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
      exact (F _ _ _ _ (u2 i q) (h2 i (by omega))).2.mp (e2 i z)
    · obtain rfl : i = k := by omega
      rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_singleton]
      exact (F _ _ _ _ (u2 i q) hx).2.mp e3
  · intro e
    obtain ⟨k, c1, c2, c3⟩ := cut_ex l b d
    have cc := cut_len l b k c1 (fun i hi => c2 i (hi.trans_le c1) hi) fun hk => c3 k hk le_rfl
    rw [cc] at e
    have el : l''.length = k + 1 := by rw [e, List.length_append, List.length_take, List.length_singleton]; omega
    refine ⟨k, by omega, (C k).mpr ⟨c1, cc⟩, el, fun i hi => ?_, ?_⟩
    · refine (F _ _ _ _ (u2 i (by omega)) (h2 i (by omega))).2.mpr ?_
      subst e; rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
    · refine (F _ _ _ _ (u2 k (by omega)) hx).2.mpr ?_
      subst e; rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_singleton]

/-- The sum of nonincreasing lists. -/
def addL {B : Type} [LinearOrder B] (l : List B) : List B → List B
  | [] => l
  | b :: m => cutL l b ++ b :: m

theorem dc_add (h : Dc R s l) (d : l.Pairwise (· ≥ ·)) (h' : Dc R t l') (h'' : Dc R u l'') : AddR (𝔐 := standard) L s t u ↔ l'' = addL l l' := by
  rw [add_N, h'.2.1]
  cases l' with
  | nil =>
    constructor
    · rintro (⟨-, e⟩ | ⟨e, -⟩)
      exacts [(dc_eq F h'' h).mp e, absurd rfl e]
    · intro e; exact .inl ⟨rfl, (dc_eq F h'' h).mpr e⟩
  | cons b m =>
    have hx := h'.2.2 0 (Nat.succ_pos _)
    simp only [List.getElem_cons_zero] at hx
    have C := dc_cut F h d hx
    obtain ⟨-, h1, h2⟩ := h; obtain ⟨-, u1, u2⟩ := h''; obtain ⟨-, t1, t2⟩ := h'
    rw [h1, u1]
    have len : (b :: m).length = m.length + 1 := rfl
    constructor
    · rintro (⟨e, -⟩ | ⟨-, k, -, c, e1, e2, e3⟩)
      · exact absurd e (Nat.succ_ne_zero _)
      obtain ⟨c1, c2⟩ := (C k).mp c
      change l'' = cutL l b ++ b :: m
      rw [c2]
      refine List.ext_getElem (by rw [List.length_append, List.length_take]; omega) fun i q q' => ?_
      rcases Nat.lt_or_ge i k with z | z
      · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
        exact (F _ _ _ _ (u2 i q) (h2 i (by omega))).2.mp (e2 i z)
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le z
        rw [List.getElem_append_right (by rw [List.length_take]; omega)]
        have ej : k + j - (l.take k).length = j := by rw [List.length_take]; omega
        simp only [ej]
        exact (F _ _ _ _ (u2 _ q) (t2 j (by omega))).2.mp (e3 j (by omega))
    · intro e
      change l'' = cutL l b ++ b :: m at e
      obtain ⟨k, c1, c2, c3⟩ := cut_ex l b d
      have cc := cut_len l b k c1 (fun i hi => c2 i (hi.trans_le c1) hi) fun hk => c3 k hk le_rfl
      rw [cc] at e
      have el : l''.length = k + (b :: m).length := by rw [e, List.length_append, List.length_take]; omega
      refine .inr ⟨Nat.succ_ne_zero _, k, by omega, (C k).mpr ⟨c1, cc⟩, el, fun i hi => ?_, fun j hj => ?_⟩
      · refine (F _ _ _ _ (u2 i (by omega)) (h2 i (by omega))).2.mpr ?_
        subst e; rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
      · refine (F _ _ _ _ (u2 (k + j) (by omega)) (t2 j hj)).2.mpr ?_
        subst e
        rw [List.getElem_append_right (by rw [List.length_take]; omega)]
        have ej : k + j - (l.take k).length = j := by rw [List.length_take]; omega
        simp only [ej]
end

end LogicUnity.CrossRepo.WeakBase.Std
