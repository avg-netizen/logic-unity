import LogicUnity.CrossRepo.RoadCrossRootMainMeasNfName

/-!
# A direct program for the least copy of a decomposed pattern

No search over tuples or tables. The steps:
1. `rkp`: the indecomposable points are sorted by the facts x a < x b of the pattern; the rank of a point is its place, equal points have one rank.
2. `words`: every point is a sum of indecomposable points, by the sum facts; it is written as a sum of seeds, the seed i for rank i, in normal form.
3. `dta`: the remaining facts are conditions on the exponents of the ranks: equations e c + ω^j = e d, their negations, "closed", "not closed", "0", "not 0".
4. `gaps`: the lower bounds e c + ω^i ≤ e f that follow, from the last rank down.
5. `vals`: the exponents from the first rank up: given by an equation, or the next possible value.
6. `direct`: put them into the words and test the facts once.

Here: the definitions, and `vals_grd`: step 5 gives the greedy sequence of `Grd`.
-/

namespace LogicUnity.CrossRepo.MainMeasNf
open Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (val norm Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

/-! ### Conditions as lists -/

abbrev Cs := List (ℕ × ℕ × ℕ)

/-- The conditions of `Sys` as lists. -/
structure Dta where
  P : Cs
  N : Cs
  C : List ℕ
  Nc : List ℕ
  On : List ℕ
  No : List ℕ
  deriving Repr

/-- The system. -/
def Dta.sys (Q : Dta) : Sys where
  Pos c j d := (c, j, d) ∈ Q.P
  Neg c j d := (c, j, d) ∈ Q.N
  Cl d := d ∈ Q.C
  Nc d := d ∈ Q.Nc
  On d := d ∈ Q.On
  No d := d ∈ Q.No

/-- p is an equation for a later exponent that moves the gap q down to f. -/
def Mv (f : ℕ) (q p : ℕ × ℕ × ℕ) : Prop := p.1 = f ∧ ((p.2.2 = q.2.2 ∧ p.2.1 < q.2.1) ∨ (q.2.2 < p.2.2 ∧ p.2.1 ≤ q.2.1))

instance (f : ℕ) (q p : ℕ × ℕ × ℕ) : Decidable (Mv f q p) := by unfold Mv; infer_instance

/-- The gaps below f, from those below larger ranks. -/
def newG (P N H : Cs) (f : ℕ) : Cs := List.dedup <|
  (N.filterMap fun q => if q.1 < f ∧ (f, q.2.1, q.2.2) ∈ P then some (q.1, q.2.1, f) else none) ++
  H.filterMap fun q => if q.1 < f ∧ f < q.2.2 ∧ ∃ p ∈ P, Mv f q p then some (q.1, q.2.1, f) else none

def gps (P N : Cs) (K : ℕ) : ℕ → Cs
  | 0 => []
  | m+1 => let H := gps P N K m; newG P N H (K-(m+1)) ++ H

/-- All sources of equations are below. -/
def top (P : Cs) : ℕ := P.foldr (fun p m => max (p.1+1) m) 0

/-- **The gaps.** -/
def gaps (P N : Cs) : Cs := gps P N (top P) (top P)

theorem lt_top {P : Cs} {p : ℕ × ℕ × ℕ} (h : p ∈ P) : p.1 < top P := by
  induction P with
  | nil => exact absurd h List.not_mem_nil
  | cons q P ih =>
    rw [top, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih h) (le_max_right _ _)

theorem mem_newG {P N H : Cs} {f : ℕ} {t : ℕ × ℕ × ℕ} : t ∈ newG P N H f ↔ t.2.2 = f ∧ t.1 < f ∧
    ((∃ d, (t.1, t.2.1, d) ∈ N ∧ (f, t.2.1, d) ∈ P) ∨ ∃ F, (t.1, t.2.1, F) ∈ H ∧ f < F ∧ ∃ p ∈ P, Mv f (t.1, t.2.1, F) p) := by
  obtain ⟨c, i, g⟩ := t
  simp only [newG, List.mem_dedup, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (⟨⟨c', j, d⟩, h1, h2⟩ | ⟨⟨c', j, d⟩, h1, h2⟩)
    · split_ifs at h2 with k
      obtain ⟨rfl, rfl, rfl⟩ : c' = c ∧ j = i ∧ f = g := by simpa using h2
      exact ⟨rfl, k.1, .inl ⟨d, h1, k.2⟩⟩
    · split_ifs at h2 with k
      obtain ⟨rfl, rfl, rfl⟩ : c' = c ∧ j = i ∧ f = g := by simpa using h2
      exact ⟨rfl, k.1, .inr ⟨d, h1, k.2.1, k.2.2⟩⟩
  · rintro ⟨h0, h1, h2⟩
    obtain rfl : g = f := h0
    rcases h2 with ⟨d, h2, h3⟩ | ⟨F, h2, h3, h4⟩
    · exact .inl ⟨_, h2, if_pos ⟨h1, h3⟩⟩
    · exact .inr ⟨_, h2, if_pos ⟨h1, h3, h4⟩⟩

theorem gps_lt (P N : Cs) (K : ℕ) : ∀ m, ∀ t ∈ gps P N K m, t.1 < t.2.2
  | 0, _, h => absurd h List.not_mem_nil
  | m+1, t, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨h1, h2, -⟩ := mem_newG.mp h
      rw [h1]; exact h2
    · exact gps_lt P N K m t h

/-- The gaps with target f are found when it is the turn of f. -/
theorem gps_old {P N : Cs} {K : ℕ} : ∀ {m k : ℕ}, m ≤ k → k ≤ K → ∀ t ∈ gps P N K k, K - m ≤ t.2.2 → t ∈ gps P N K m := by
  intro m k hm
  induction hm with
  | refl => exact fun _ _ h _ => h
  | step hm ih =>
    rename_i k
    intro hk t ht l
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨h1, -⟩ := mem_newG.mp h
      have hm : m ≤ k := hm
      rw [h1] at l
      omega
    · exact ih (by omega) t h l

theorem gps_up {P N : Cs} {K : ℕ} : ∀ {m k : ℕ}, m ≤ k → ∀ t ∈ gps P N K m, t ∈ gps P N K k := by
  intro m k hm
  induction hm with
  | refl => exact fun _ h => h
  | step _ ih => exact fun t h => List.mem_append_right _ (ih t h)

theorem mem_gaps {P N : Cs} {t : ℕ × ℕ × ℕ} (hf : t.2.2 < top P) (h : t ∈ newG P N (gps P N (top P) (top P - (t.2.2+1))) t.2.2) : t ∈ gaps P N := by
  refine gps_up (m := top P - (t.2.2+1) + 1) (by omega) t (List.mem_append_left _ ?_)
  have : top P - (top P - (t.2.2+1) + 1) = t.2.2 := by omega
  rw [this]; exact h

/-- **The list of gaps is closed under the rules.** -/
theorem gaps_rules (Q : Dta) : Gaps Q.sys fun c i f => (c, i, f) ∈ gaps Q.P Q.N := by
  have old {f F c i : ℕ} (h : (c, i, F) ∈ gaps Q.P Q.N) (hf : f < F) (hf' : f < top Q.P) :
      (c, i, F) ∈ gps Q.P Q.N (top Q.P) (top Q.P - (f+1)) := gps_old (by omega) le_rfl _ h (by simp only; omega)
  refine ⟨fun h => gps_lt _ _ _ _ _ h, fun {c' j c d} l n p => ?_, fun {c' j f b i} g p l k o => ?_, fun {c' i f c j d} g p l k k' o => ?_⟩
  · exact mem_gaps (lt_top p) (mem_newG.mpr ⟨rfl, l, .inl ⟨d, n, p⟩⟩)
  · exact mem_gaps (lt_top p) (mem_newG.mpr ⟨rfl, l, .inr ⟨f, old g k (lt_top p), k, _, p, rfl, .inl ⟨rfl, o⟩⟩⟩)
  · exact mem_gaps (lt_top p) (mem_newG.mpr ⟨rfl, l, .inr ⟨f, old g k (lt_top p), k, _, p, rfl, .inr ⟨k', o⟩⟩⟩)

/-- The gaps are gaps in every solution. -/
theorem gaps_sound {Q : Dta} {e : ℕ → Ordinal.{0}} (s : Sol Q.sys e) {c i f : ℕ} (h : (c, i, f) ∈ gaps Q.P Q.N) : e c + W i ≤ e f := by
  have : ∀ m, ∀ t ∈ gps Q.P Q.N (top Q.P) m, e t.1 + W t.2.1 ≤ e t.2.2 := by
    intro m
    induction m with
    | zero => exact fun _ h => absurd h List.not_mem_nil
    | succ m ih =>
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · obtain ⟨h1, h2, h3⟩ := mem_newG.mp h
        rw [h1]
        rcases h3 with ⟨d, h3, h4⟩ | ⟨F, h3, h4, ⟨p1, p2, p3⟩, hp, hp1, hp2⟩
        · exact r1_sound s h2 h3 h4
        · obtain rfl : p1 = _ := hp1
          rcases hp2 with ⟨a, b⟩ | ⟨a, b⟩
          · obtain rfl : p3 = F := a
            exact r2_sound s (ih (t.1, t.2.1, p3) h3) hp b
          · exact r3_sound s (ih (t.1, t.2.1, F) h3) hp h2 a b
      · exact ih t h
  exact this _ _ h

/-! ### The next value -/

/-- The larger one. -/
def mx (a b : Nm ℕ) : Nm ℕ := if nlt a b then b else a

theorem mx_or (a b : Nm ℕ) : mx a b = a ∨ mx a b = b := by unfold mx; split <;> simp

theorem le_mx (a b : Nm ℕ) : od a ≤ od (mx a b) ∧ od b ≤ od (mx a b) := by
  unfold mx
  split
  · next h => exact ⟨((od_lt _ _).mpr h).le, le_rfl⟩
  · next h => exact ⟨le_rfl, not_lt.mp ((od_lt _ _).not.mpr h)⟩

theorem fold_mx (b : Nm ℕ) : ∀ L : List (Nm ℕ), (∀ a ∈ L, od a ≤ od (L.foldr mx b)) ∧ od b ≤ od (L.foldr mx b) ∧ (L.foldr mx b = b ∨ L.foldr mx b ∈ L)
  | [] => ⟨fun _ h => absurd h List.not_mem_nil, le_rfl, .inl rfl⟩
  | a :: L => by
    obtain ⟨h1, h2, h3⟩ := fold_mx b L
    rw [List.foldr_cons]
    obtain ⟨m1, m2⟩ := le_mx a (L.foldr mx b)
    refine ⟨fun x hx => ?_, h2.trans m2, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact m1
      · exact (h1 x hx).trans m2
    · rcases mx_or a (L.foldr mx b) with e | e <;> rw [e]
      · exact .inr List.mem_cons_self
      · exact h3.imp id fun h => List.mem_cons_of_mem _ h

/-- The first value from b on that is not in F. -/
def fr : ℕ → List (Nm ℕ) → Nm ℕ → Nm ℕ
  | 0, _, b => b
  | n+1, F, b => if b ∈ F then fr n (F.erase b) (mj 0 b) else b

theorem fr_spec : ∀ (n : ℕ) (F : List (Nm ℕ)) (b : Nm ℕ), F.length ≤ n → nf b = b → (∀ y ∈ F, nf y = y) → nf (fr n F b) = fr n F b ∧
    ∃ m : ℕ, od (fr n F b) = od b + m ∧ (∀ y ∈ F, od y ≠ od (fr n F b)) ∧ ∀ k < m, ∃ y ∈ F, od y = od b + k
  | 0, F, b, hF, nb, _ => ⟨nb, 0, by simp [fr], fun y hy => by simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp hF)] at hy,
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | n+1, F, b, hF, nb, nF => by
    by_cases c : b ∈ F
    · obtain ⟨h0, m, h1, h2, h3⟩ := fr_spec n (F.erase b) (mj 0 b) (by rw [List.length_erase_of_mem c]; omega) (nf_mj 0 b)
        fun y hy => nF y (List.mem_of_mem_erase hy)
      have e : fr (n+1) F b = fr n (F.erase b) (mj 0 b) := if_pos c
      have s (k : ℕ) : od (mj 0 b) + k = od b + ((k+1 : ℕ) : Ordinal.{0}) := by
        rw [od_mj, W_zero, add_assoc, Nat.add_comm k 1, Nat.cast_add, Nat.cast_one]
      rw [e]
      refine ⟨h0, m+1, by rw [h1, s], fun y hy => ?_, fun k hk => ?_⟩
      · by_cases yb : y = b
        · rw [yb, h1, s]
          exact (lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos m)).ne
        · exact h2 y ((List.mem_erase_of_ne yb).mpr hy)
      · cases k with
        | zero => exact ⟨b, c, by simp⟩
        | succ k =>
          obtain ⟨y, hy, e⟩ := h3 k (by omega)
          exact ⟨y, List.mem_of_mem_erase hy, by rw [e, s]⟩
    · have e : fr (n+1) F b = b := if_neg c
      rw [e]
      exact ⟨nb, 0, by simp, fun y hy k => c (od_inj (nF y hy) nb k ▸ hy), fun k hk => absurd hk (Nat.not_lt_zero _)⟩

/-- The first value above the last one and the gaps. -/
def bas (G : Cs) (d : ℕ) (v : ℕ → Nm ℕ) : Nm ℕ :=
  (G.filterMap fun q => if q.2.2 = d then some (mj q.2.1 (v q.1)) else none).foldr mx (if d = 0 then (none, []) else mj 0 (v (d-1)))

/-- The values to be avoided. -/
def forb (Q : Dta) (d : ℕ) (v : ℕ → Nm ℕ) : List (Nm ℕ) :=
  (Q.N.filterMap fun q => if q.2.2 = d ∧ q.1 < d then some (mj q.2.1 (v q.1)) else none) ++ if d ∈ Q.Nc ∨ d ∈ Q.No then [(none, [])] else []

/-- **The exponent of rank d**, from those before. -/
def nxv (Q : Dta) (G : Cs) (d : ℕ) (v : ℕ → Nm ℕ) : Nm ℕ :=
  match Q.P.find? fun p => decide (p.2.2 = d ∧ p.1 < d) with
  | some p => mj p.2.1 (v p.1)
  | none => if d ∈ Q.C then (if d = 0 ∧ d ∉ Q.No then (none, []) else blk (bas G d v)) else fr (forb Q d v).length (forb Q d v) (bas G d v)

/-- The first d exponents. -/
def vals (Q : Dta) (G : Cs) : ℕ → List (Nm ℕ)
  | 0 => []
  | d+1 => let w := vals Q G d; w ++ [nxv Q G d fun c => w.getD c (none, [])]

/-- The exponent of rank d. -/
def gv (Q : Dta) (G : Cs) (d : ℕ) : Nm ℕ := nxv Q G d fun c => (vals Q G d).getD c (none, [])

theorem vals_length (Q : Dta) (G : Cs) : ∀ d, (vals Q G d).length = d
  | 0 => rfl
  | d+1 => by
    have : (vals Q G (d+1)).length = (vals Q G d).length + 1 := by simp only [vals, List.length_append, List.length_singleton]
    rw [this, vals_length Q G d]

theorem vals_get (Q : Dta) (G : Cs) {c : ℕ} : ∀ {d}, c < d → (vals Q G d).getD c (none, []) = gv Q G c := by
  intro d
  induction d with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro h
    have e : vals Q G (d+1) = vals Q G d ++ [gv Q G d] := rfl
    have l := vals_length Q G d
    rw [e, List.getD_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact ih h
    · rw [List.getElem?_append_right (by omega), l]; simp

theorem nf_blk (t : Nm ℕ) : nf (blk t) = blk t := rfl

theorem bas_nf (G : Cs) (d : ℕ) (v : ℕ → Nm ℕ) : nf (bas G d v) = bas G d v := by
  obtain ⟨-, -, h⟩ := fold_mx (if d = 0 then (none, []) else mj 0 (v (d-1))) (G.filterMap fun q => if q.2.2 = d then some (mj q.2.1 (v q.1)) else none)
  rcases h with h | h
  · rw [bas, h]
    split
    · rfl
    · exact nf_mj _ _
  · obtain ⟨q, -, hq⟩ := List.mem_filterMap.mp h
    by_cases k : q.2.2 = d
    · rw [if_pos k] at hq
      rw [bas, ← Option.some.inj hq]; exact nf_mj _ _
    · rw [if_neg k] at hq; exact absurd hq (by simp)

theorem forb_nf (Q : Dta) (d : ℕ) (v : ℕ → Nm ℕ) : ∀ y ∈ forb Q d v, nf y = y := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · obtain ⟨q, -, hq⟩ := List.mem_filterMap.mp h
    split_ifs at hq
    rw [← Option.some.inj hq]; exact nf_mj _ _
  · split_ifs at h
    · rw [List.mem_singleton.mp h]; rfl
    · exact absurd h List.not_mem_nil

theorem gv_nf (Q : Dta) (G : Cs) (d : ℕ) : nf (gv Q G d) = gv Q G d := by
  unfold gv nxv
  split
  · exact nf_mj _ _
  · split_ifs
    · rfl
    · rfl
    · exact (fr_spec _ _ _ le_rfl (bas_nf _ _ _) (forb_nf _ _ _)).1

/-- **The program computes the greedy sequence.** -/
theorem vals_grd (Q : Dta) (G : Cs) (hG : ∀ c i f, (c, i, f) ∈ G → c < f) :
    Grd Q.sys (fun c i f => (c, i, f) ∈ G) fun d => od (gv Q G d) := by
  intro d
  set v : ℕ → Nm ℕ := fun c => (vals Q G d).getD c (none, []) with hv
  have ev {c} (hc : c < d) : v c = gv Q G c := vals_get Q G hc
  have hb : Base (fun c i f => (c, i, f) ∈ G) (fun d => od (gv Q G d)) d (od (bas G d v)) := by
    obtain ⟨h1, h2, h3⟩ := fold_mx (if d = 0 then (none, []) else mj 0 (v (d-1))) (G.filterMap fun q => if q.2.2 = d then some (mj q.2.1 (v q.1)) else none)
    refine ⟨fun e he => ?_, fun {c i} h => ?_, ?_⟩
    · subst he
      refine le_trans (le_of_eq ?_) h2
      rw [if_neg (Nat.succ_ne_zero e), od_mj, W_zero, Nat.add_sub_cancel, ev (Nat.lt_succ_self e)]
    · refine le_trans (le_of_eq ?_) (h1 (mj i (v c)) (List.mem_filterMap.mpr ⟨_, h, if_pos rfl⟩))
      rw [od_mj, ev (hG _ _ _ h)]
    · rcases h3 with h3 | h3
      · by_cases d0 : d = 0
        · refine .inl ⟨d0, ?_⟩
          rw [bas, h3, if_pos d0]; exact (od_zero _).mpr rfl
        · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d-1, by omega⟩
          refine .inr (.inl ⟨e, rfl, ?_⟩)
          rw [bas, h3, if_neg d0, od_mj, W_zero, Nat.add_sub_cancel, ev (Nat.lt_succ_self e)]
      · obtain ⟨⟨c, i, f⟩, hq, e⟩ := List.mem_filterMap.mp h3
        by_cases k : f = d
        swap
        · rw [if_neg k] at e; exact absurd e (by simp)
        subst k
        rw [if_pos rfl] at e
        refine .inr (.inr ⟨c, i, hq, ?_⟩)
        rw [bas, ← Option.some.inj e, od_mj, ev (hG _ _ _ hq)]
  have eg : gv Q G d = nxv Q G d v := rfl
  cases hp : Q.P.find? fun p => decide (p.2.2 = d ∧ p.1 < d) with
  | some p =>
    have m := List.mem_of_find?_eq_some hp
    have k : p.2.2 = d ∧ p.1 < d := by simpa using List.find?_some hp
    obtain ⟨c, j, d'⟩ := p
    obtain ⟨k1, k2⟩ := k
    obtain rfl : d' = d := k1
    refine .inl ⟨c, j, k2, m, ?_⟩
    simp only [eg, nxv, hp]
    rw [od_mj, ev k2]
  | none =>
    have np : ∀ c j, c < d → (c, j, d) ∉ Q.P := fun c j hc m => by
      have := List.find?_eq_none.mp hp _ m
      exact this (decide_eq_true ⟨rfl, hc⟩)
    have eg : gv Q G d = if d ∈ Q.C then (if d = 0 ∧ d ∉ Q.No then (none, []) else blk (bas G d v))
        else fr (forb Q d v).length (forb Q d v) (bas G d v) := by simp only [eg, nxv, hp]
    by_cases c : d ∈ Q.C
    · refine .inr (.inl ⟨_, hb, c, ?_⟩)
      rw [if_pos c] at eg
      by_cases k : d = 0 ∧ d ∉ Q.No
      · rw [if_pos k] at eg
        exact .inl ⟨k.1, k.2, by simp only [eg]; exact (od_zero _).mpr rfl⟩
      · rw [if_neg k] at eg
        simp only [eg]
        refine .inr ⟨?_, blk_spec _⟩
        by_cases d0 : d = 0
        · exact .inr (by_contra fun n => k ⟨d0, n⟩)
        · exact .inl d0
    · refine .inr (.inr ⟨np, _, hb, c, ?_⟩)
      rw [if_neg c] at eg
      obtain ⟨-, m, h1, h2, h3⟩ := fr_spec _ _ _ le_rfl (bas_nf G d v) (forb_nf Q d v)
      have iffF (y : Ordinal.{0}) : Forb Q.sys (fun d => od (gv Q G d)) d y ↔ ∃ z ∈ forb Q d v, od z = y := by
        constructor
        · rintro (⟨c, i, hc, n, rfl⟩ | ⟨n, rfl⟩)
          · refine ⟨mj i (v c), List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, n, if_pos ⟨rfl, hc⟩⟩), ?_⟩
            rw [od_mj, ev hc]
          · refine ⟨(none, []), List.mem_append_right _ ?_, (od_zero _).mpr rfl⟩
            rw [if_pos (show d ∈ Q.Nc ∨ d ∈ Q.No from n)]; exact List.mem_singleton_self _
        · rintro ⟨z, hz, rfl⟩
          rcases List.mem_append.mp hz with h | h
          · obtain ⟨⟨c', i, f⟩, hq, e⟩ := List.mem_filterMap.mp h
            split_ifs at e with k
            obtain ⟨k1, k2⟩ := k
            obtain rfl : f = d := k1
            refine .inl ⟨c', i, k2, hq, ?_⟩
            rw [← Option.some.inj e, od_mj, ev k2]
          · split_ifs at h with k
            · rw [List.mem_singleton.mp h]
              exact .inr ⟨k, (od_zero _).mpr rfl⟩
            · exact absurd h List.not_mem_nil
      refine ⟨m, by simp only [eg]; exact h1, ?_, fun k hk => (iffF _).mpr (h3 k hk)⟩
      rw [iffF]
      rintro ⟨z, hz, e⟩
      simp only [eg] at e
      exact h2 z hz e

/-! ### The conditions of a pattern -/

/-- The pattern says x a < x b. -/
def lts (D : Dat) (a b : ℕ) : Bool := D.2.any fun f => f.2 && decide (f.1.1 = 0 ∧ f.1.2.1 = a ∧ f.1.2.2.1 = b ∧ In D.1 f.1)

/-- The points that the pattern calls indecomposable. -/
def inds (D : Dat) : List ℕ := (List.range D.1).filter fun a => D.2.any fun f => f.2 && decide (f.1.1 = 4 ∧ f.1.2.1 = a ∧ In D.1 f.1)

/-- One of them for each value, the one with the smallest number. -/
def reps (D : Dat) : List ℕ := (inds D).filter fun a => (inds D).all fun b => decide (a ≤ b) || lts D a b || lts D b a

/-- **The rank**: the number of values below. -/
def rkp (D : Dat) (a : ℕ) : ℕ := ((reps D).filter fun b => lts D b a).length

/-- The list of the ranks. -/
def rks (D : Dat) : List ℕ := let R := reps D; (List.range D.1).map fun a => (R.filter fun b => lts D b a).length

/-- What the fact f says about the word of a, if the ranks ρ and the words W are known. -/
def tr (D : Dat) (ρ : List ℕ) (W : List (Option (Tm ℕ))) (a : ℕ) (f : Cd × Bool) : Option (Tm ℕ) :=
  if f.2 = true ∧ In D.1 f.1 then
    if f.1.1 = 4 ∧ f.1.2.1 = a then some [(some (ρ.getD a 0), [])]
    else if f.1.1 = 1 ∧ f.1.2.2.2 = a then
      if f.1.2.1 = a ∧ f.1.2.2.1 = a then some []
      else (W.getD f.1.2.1 none).bind fun K => (W.getD f.1.2.2.1 none).map fun K' => nrm (K ++ K')
    else none
  else none

/-- The words known after k rounds. -/
def rnd (D : Dat) (ρ : List ℕ) : ℕ → List (Option (Tm ℕ))
  | 0 => []
  | k+1 => let W := rnd D ρ k; (List.range D.1).map fun a => D.2.findSome? (tr D ρ W a)

/-- **The points as sums of seeds.** -/
def wrds (D : Dat) : List (Tm ℕ) := let ρ := rks D; (rnd D ρ D.1).map fun K => K.getD []

/-- The first seed of a word. -/
def hdr (K : Tm ℕ) : Option ℕ := K.head?.bind Prod.fst

/-- The seed of a word with one term. -/
def sing (K : Tm ℕ) : Option ℕ := if K.length = 1 then hdr K else none

/-- The equations with sign b. -/
def muls (D : Dat) (w : List (Tm ℕ)) (b : Bool) : Cs := List.dedup <| D.2.filterMap fun f =>
  if f.2 = b ∧ 5 ≤ f.1.1 ∧ In D.1 f.1 then (hdr (nmA w f.1.2.1)).bind fun c => (sing (nmA w f.1.2.2.1)).map fun d => (c, f.1.1 - 5, d) else none

/-- The ranks with a fact of kind k and sign b. -/
def uns (D : Dat) (w : List (Tm ℕ)) (k : ℕ) (b : Bool) : List ℕ := List.dedup <| D.2.filterMap fun f =>
  if f.2 = b ∧ f.1.1 = k ∧ In D.1 f.1 then sing (nmA w f.1.2.1) else none

/-- **The conditions of a pattern.** -/
def dta (D : Dat) (w : List (Tm ℕ)) : Dta := ⟨muls D w true, muls D w false, uns D w 2 true, uns D w 2 false, uns D w 3 true, uns D w 3 false⟩

/-- The exponents for the ranks of a pattern with the words w. -/
def expo (D : Dat) (w : List (Tm ℕ)) : List (Nm ℕ) :=
  let Q := dta D w
  vals Q (gaps Q.P Q.N) ((reps D).length + 1)

/-- The candidate for the least copy. -/
def cand (D : Dat) : List (Tm ℕ) :=
  let w := wrds D
  let v := expo D w
  w.map fun K => K.map (sb fun i => v.getD i (none, []))

/-- **The direct program**: names of the least copy along ω, or nothing if there is no copy. -/
def direct (D : Dat) : Option (List (Tm ℕ)) := let v := cand D; if IsCp D v then some v else none

end LogicUnity.CrossRepo.MainMeasNf
