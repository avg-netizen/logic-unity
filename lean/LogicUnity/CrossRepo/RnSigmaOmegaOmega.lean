import LogicUnity.CrossRepo.RnDepthTwoBound

/-!
# Level-`m` pairs: `c <₂ b`, `c ≤₁ b+m` ⟹ `ε_(ω^m) ≤ c`; hence `ε_(ω^ω) ≤ σ`

Lane: claudep F8 (`tracks/A-reflection-algebra/notes/drafts/I1-RN-SIGMA-OMEGA-OMEGA-draft.md`).
Setting: `presents (· ≤ 2) false rows` alone.  Extends F7 (`RnDepthTwo*`) from nests of plain
pairs to nests of pairs of arbitrary finite *level*.

* A pair `c <₂ b` has **level `m`** if `c ≤₁ b + m`.
* `Pat rows L c e` (`L : List ℕ`, head = outermost): for `L = m :: L₀`, a level-`m` pair `(c, b)`
  with `b + m ≤ e`, `c ≤₁ e`, and a `Pat L₀` pattern strictly inside `(c, b)`; `Pat []` is a
  bare pair.  Its index is `idx (m :: L₀) = idx L₀ + ω^m`, `idx [] = 0`.
* `Below L' L`: structural predecessors (the inner list, its predecessors, and
  `replicate r j ++ L₀` when `m = j + 1`).  Their indices are cofinal in `idx L`
  (`below_cofinal`).
* **`key`**: inside the pair of a `Pat L` pattern, a `Pat L'` pattern occurs for every
  `Below L' L`.  The new step is one reflect/lift round per extra level: a level-`(j+1)` pair
  `(c, b)` reflects the pattern "`(c, b)` as a level-`j` pair around `X`" (end `b + j < b + j + 1`).
* Terms `nil | wrap a r | gen L r` with `val (gen L r) = ε_(idx L) + val r`; domination and
  the rank lemma as in F7 (domination now only up to `≥`, which suffices).
* **`epsilon_le_source`**: `Pat L c e → ε_(idx L) ≤ c`.
* **`epsilon_omega_pow_le_source`**: `1 ≤ m`, `c <₂ b`, `c ≤₁ b + m` ⟹ `ε_(ω^m) ≤ c`.
* **`exclusion`** = hypothesis (L) of `RnSigmaExact.iSup_le_iterationSup_of_exclusion` with
  `E n = ε_(ω^n)`; **`epsilon_omega_omega_le_sigma`**: `ε_(ω^ω) ≤ σ`.
-/

namespace LogicUnity.CrossRepo.RnSigmaOmegaOmega

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open Proofs.N61

variable {rows : Rows}

/-! ### 0. Small facts -/

theorem ex_congr {Φ Ψ : Ord → Ord → Prop} (h : Ex rows Φ) (e : ∀ u y, Φ u y ↔ Ψ u y) :
    Ex rows Ψ := by
  obtain ⟨n, p, hs, hp⟩ := h
  exact ⟨n, p, hs, fun u y => (e u y).symm.trans (hp u y)⟩

theorem natCast_succ_eq (m : ℕ) : ((m + 1 : ℕ) : Ord) = 1 + (m : Ord) := by
  rw [Nat.add_comm]; push_cast; rfl

/-- `u + m ≤ y` is existential (via `m` strictly increasing witnesses). -/
theorem ex_addLe : ∀ m : ℕ, Ex rows (fun u y => u + (m : Ord) ≤ y)
  | 0 => ex_congr Ex.le (fun u y => by simp)
  | m + 1 => ex_congr (Ex.lt.comp (ex_addLe m) (fun _ _ h => le_self_add.trans h)) (by
      intro u y
      constructor
      · rintro ⟨z, huz, hz⟩
        calc u + ((m + 1 : ℕ) : Ord) = u + 1 + (m : Ord) := by rw [natCast_succ_eq, add_assoc]
          _ ≤ z + (m : Ord) := add_le_add (Order.add_one_le_of_lt huz) le_rfl
          _ ≤ y := hz
      · intro h
        refine ⟨u + 1, lt_add_one u, ?_⟩
        rwa [add_assoc, ← natCast_succ_eq])

/-- A point below an epsilon number, plus one, stays below it. -/
theorem add_one_lt_epsilon {a o : Ord} (h : a < ε_ o) : a + 1 < ε_ o := by
  have hp := isPrincipal_add_omega0_opow (ε_ o)
  rw [omega0_opow_epsilon] at hp
  exact hp h ((natCast_lt_epsilon 1 o).trans_eq' (by simp))

/-- Iterating `ω^·` stays below an epsilon number. -/
theorem iterate_lt_epsilon {x o : Ord} (h : x < ε_ o) :
    ∀ k : ℕ, (fun a => ω ^ a)^[k] x < ε_ o
  | 0 => h
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have := iterate_lt_epsilon h k
    calc ω ^ ((fun a => ω ^ a)^[k] x) < ω ^ ε_ o := (opow_lt_opow_iff_right one_lt_omega0).2 this
      _ = ε_ o := omega0_opow_epsilon o

/-- Below `ε_o`: either below `ε₀`, or below `ε_(ν+1)` for some `ν < o`. -/
theorem eps_split : ∀ (o β : Ord), β < ε_ o → β < ε₀ ∨ ∃ ν < o, β < ε_ (Order.succ ν) := by
  intro o
  induction o using WellFoundedLT.induction with
  | ind o IH =>
    intro β hβ
    rcases zero_or_succ_or_isSuccLimit o with rfl | ⟨ν, rfl⟩ | ho
    · exact .inl hβ
    · exact .inr ⟨ν, Order.lt_succ ν, hβ⟩
    · obtain ⟨o', ho', hβ'⟩ := ((isNormal_veblen 1).lt_iff_exists_lt ho).1 hβ
      rcases IH o' ho' β hβ' with h | ⟨ν, hν, h⟩
      · exact .inl h
      · exact .inr ⟨ν, hν.trans ho', h⟩

/-! ### 1. Level patterns -/

/-- `Pat rows L c e`.  `L = m :: L₀`: a level-`m` pair `c <₂ b` (`b + m ≤ e`, `c ≤₁ e`) with a
`Pat L₀` pattern strictly inside `(c, b)`.  `L = []`: a bare pair `c <₂ b ≤ e`, `c ≤₁ e`. -/
def Pat (rows : Rows) : List ℕ → Ord → Ord → Prop
  | [] => fun c e => (∃ b, (c < b ∧ rows 2 c b) ∧ b ≤ e) ∧ rows 1 c e
  | m :: L => fun c e =>
      (∃ b, ((∃ e', (∃ c', c < c' ∧ Pat rows L c' e') ∧ e' < b) ∧ rows 2 c b) ∧
        b + (m : Ord) ≤ e) ∧ rows 1 c e

/-- A `Pat L` pattern lies strictly inside `(c, b)`. -/
def Inside (rows : Rows) (L : List ℕ) (c b : Ord) : Prop :=
  ∃ e', (∃ c', c < c' ∧ Pat rows L c' e') ∧ e' < b

theorem Pat.lt : ∀ {L : List ℕ} {c e : Ord}, Pat rows L c e → c < e
  | [], _, _, ⟨⟨_, ⟨h1, _⟩, h2⟩, _⟩ => h1.trans_le h2
  | _ :: _, _, _, ⟨⟨_, ⟨⟨_, ⟨_, h1, h2⟩, h3⟩, _⟩, h4⟩, _⟩ =>
      ((h1.trans (Pat.lt h2)).trans h3).trans_le (le_self_add.trans h4)

theorem Inside.lt {L : List ℕ} {c b : Ord} : Inside rows L c b → c < b
  | ⟨_, ⟨_, h1, h2⟩, h3⟩ => (h1.trans (Pat.lt h2)).trans h3

theorem Pat.ex : ∀ L : List ℕ, Ex rows (Pat rows L)
  | [] => ((Ex.lt.guard (k := 2) le_rfl).comp Ex.le (fun _ _ h => h)).guard (by decide)
  | m :: L => ((((Ex.lt.comp (Pat.ex L) (fun _ _ h => h.lt.le)).comp Ex.lt
      (fun _ _ h => h.le)).guard (k := 2) le_rfl).comp (ex_addLe m)
      (fun _ _ h => le_self_add.trans h)).guard (by decide)

/-! ### 2. Indices and structural predecessors -/

noncomputable def idx : List ℕ → Ord
  | [] => 0
  | m :: L => idx L + ω ^ (m : Ord)

def Below : List ℕ → List ℕ → Prop
  | _, [] => False
  | L', m :: L => L' = L ∨ Below L' L ∨ ∃ j r : ℕ, j + 1 = m ∧ L' = List.replicate r j ++ L

theorem idx_rep (j : ℕ) (L : List ℕ) :
    ∀ r : ℕ, idx (List.replicate r j ++ L) = idx L + ω ^ (j : Ord) * (r : Ord)
  | 0 => by simp
  | r + 1 => by
    rw [List.replicate_succ, List.cons_append, idx, idx_rep j L r, Nat.cast_succ, mul_add_one,
      add_assoc]

theorem idx_lt_of_below : ∀ {L' L : List ℕ}, Below L' L → idx L' < idx L
  | _, [], h => h.elim
  | _, m :: L, h => by
    have hpos : idx L < idx L + ω ^ (m : Ord) :=
      lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    rcases h with rfl | h | ⟨j, r, rfl, rfl⟩
    · exact hpos
    · exact (idx_lt_of_below h).trans hpos
    · rw [idx_rep, idx]
      refine (add_lt_add_iff_left _).2 ?_
      rw [Nat.cast_succ, opow_add, opow_one]
      exact (mul_lt_mul_iff_of_pos_left (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 r)

/-- The indices of structural predecessors are cofinal in `idx L`. -/
theorem below_cofinal : ∀ (L : List ℕ) (ν : Ord), ν < idx L → ∃ L', Below L' L ∧ ν ≤ idx L'
  | [], ν, h => absurd h (not_lt.2 zero_le)
  | m :: L, ν, h => by
    rcases lt_add_cases h with h1 | ⟨δ, hδ, rfl⟩
    · obtain ⟨L', hb, hle⟩ := below_cofinal L ν h1
      exact ⟨L', .inr (.inl hb), hle⟩
    · cases m with
      | zero =>
        rw [Nat.cast_zero, opow_zero] at hδ
        obtain rfl : δ = 0 := Order.lt_one_iff.1 hδ
        exact ⟨L, .inl rfl, by simp⟩
      | succ j =>
        have hne : ((j + 1 : ℕ) : Ord) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        obtain ⟨γ, hγ, r, hr⟩ := (lt_omega0_opow hne).1 hδ
        have hγj : γ ≤ (j : Ord) := by
          rw [Nat.cast_succ] at hγ; exact Order.lt_add_one_iff.1 hγ
        refine ⟨List.replicate r j ++ L, .inr (.inr ⟨j, r, rfl, rfl⟩), ?_⟩
        rw [idx_rep]
        refine add_le_add le_rfl (hr.le.trans ?_)
        exact mul_le_mul' (opow_le_opow_right omega0_pos hγj) le_rfl

/-! ### 3. The key lemma: one reflect/lift round per level -/

/-- **Key lemma.**  The pair of a `Pat L` pattern contains a `Pat L'` pattern for every
structural predecessor `L'`. -/
theorem key (hR : presents (· ≤ 2) false rows) : ∀ (L : List ℕ) {c e : Ord}, Pat rows L c e →
    ∃ b, b ≤ e ∧ c < b ∧ rows 2 c b ∧ ∀ L', Below L' L → Inside rows L' c b
  | [], _, _, ⟨⟨b, ⟨hcb, h2⟩, hbe⟩, _⟩ => ⟨b, hbe, hcb, h2, fun _ h => h.elim⟩
  | m :: L, c, e, ⟨⟨b, ⟨hin, h2⟩, hbe⟩, h1⟩ => by
    refine ⟨b, le_self_add.trans hbe, Inside.lt (L := L) hin, h2, fun L' hL' => ?_⟩
    rcases hL' with rfl | hL' | ⟨j, r, rfl, rfl⟩
    · exact hin
    · obtain ⟨e', ⟨c', hcc', hP⟩, he'⟩ := hin
      obtain ⟨b', hb'e', -, -, hall⟩ := key hR L hP
      obtain ⟨e'', ⟨c'', hc'c'', hP''⟩, he''⟩ := hall L' hL'
      exact ⟨e'', ⟨c'', hcc'.trans hc'c'', hP''⟩, (he''.trans_le hb'e').trans he'⟩
    · have hcb : c < b := Inside.lt (L := L) hin
      have hy : b + (j : Ord) < e := by
        refine lt_of_lt_of_le ?_ hbe
        exact (add_lt_add_iff_left b).2 (by exact_mod_cast Nat.lt_succ_self j)
      induction r with
      | zero => rw [List.replicate_zero, List.nil_append]; exact hin
      | succ r ih =>
        rw [List.replicate_succ, List.cons_append]
        have hpat : Pat rows (j :: (List.replicate r j ++ L)) c (b + (j : Ord)) :=
          ⟨⟨b, ⟨ih, h2⟩, le_rfl⟩,
            rowOne_between hR (by decide) (hcb.le.trans le_self_add) hy.le h1⟩
        have hΦ : Ex rows (fun u y => ∃ x, u < x ∧ Pat rows (j :: (List.replicate r j ++ L)) x y) :=
          Ex.lt.comp (Pat.ex _) (fun _ _ h => h.lt.le)
        have hc : ∀ u < c, ∃ y < c, ∃ x, u < x ∧
            Pat rows (j :: (List.replicate r j ++ L)) x y :=
          fun u hu => hΦ.reflect hR h1 hu ⟨b + (j : Ord), hy, c, hu, hpat⟩
        obtain ⟨y, hyb, x, hcx, hP⟩ := hΦ.lift hR h2 hc c hcb
        exact ⟨y, ⟨x, hcx, hP⟩, hyb⟩

/-! ### 4. Terms and the pattern lemma -/

inductive Tm where
  | nil
  | wrap (a r : Tm)
  | gen (L : List ℕ) (r : Tm)

def Cov (rows : Rows) : Tm → Ord → Ord → Prop
  | .nil => fun u y => u ≤ y
  | .wrap a r => fun u y => ∃ z, (∃ x, u < x ∧ (Cov rows a x z ∧ rows 1 x z)) ∧ Cov rows r z y
  | .gen L r => fun u y => ∃ e, (∃ c, u < c ∧ Pat rows L c e) ∧ Cov rows r e y

theorem Cov.le : ∀ {t : Tm} {u y : Ord}, Cov rows t u y → u ≤ y
  | .nil, _, _, h => h
  | .wrap _ _, _, _, ⟨_, ⟨_, h1, h2, _⟩, h3⟩ => (h1.le.trans (Cov.le h2)).trans (Cov.le h3)
  | .gen _ _, _, _, ⟨_, ⟨_, h1, h2⟩, h3⟩ => (h1.le.trans h2.lt.le).trans (Cov.le h3)

theorem Cov.ex : ∀ t : Tm, Ex rows (Cov rows t)
  | .nil => Ex.le
  | .wrap a r => (Ex.lt.comp ((Cov.ex a).guard (by decide)) (fun _ _ h => h.1.le)).comp
      (Cov.ex r) (fun _ _ h => h.le)
  | .gen L r => (Ex.lt.comp (Pat.ex L) (fun _ _ h => h.lt.le)).comp
      (Cov.ex r) (fun _ _ h => h.le)

/-- All generators of `t` are structural predecessors of `L₀`. -/
def Tm.ok (L₀ : List ℕ) : Tm → Prop
  | .nil => True
  | .wrap a r => a.ok L₀ ∧ r.ok L₀
  | .gen L r => Below L L₀ ∧ r.ok L₀

/-- **Pattern lemma** (F7's `pattern_nest_lemma` with level generators).  If `c <₂ b` contains a
`Pat L'` pattern for every `Below L' L`, every term with generators `Below … L` is covered
cofinally below `c` and below `b`. -/
theorem pattern_lemma (hR : presents (· ≤ 2) false rows) {L : List ℕ} {c b : Ord}
    (hcb : c < b) (h2 : rows 2 c b) (hin : ∀ L', Below L' L → Inside rows L' c b) :
    ∀ t : Tm, t.ok L →
      (∀ u < c, ∃ y < c, Cov rows t u y) ∧ (∀ u < b, ∃ y < b, Cov rows t u y) := by
  have h1 := rowOne_of_rowTwo hR h2
  intro t
  induction t with
  | nil => exact fun _ => ⟨fun u hu => ⟨u, hu, le_rfl⟩, fun u hu => ⟨u, hu, le_rfl⟩⟩
  | wrap a r iha ihr =>
    rintro ⟨hoa, hor⟩
    have hc : ∀ u < c, ∃ y < c, Cov rows (.wrap a r) u y := by
      intro u hu
      obtain ⟨z, hz, hCz⟩ := (iha hoa).2 c hcb
      have hcz : rows 1 c z := rowOne_between hR (by decide) hCz.le hz.le h1
      have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ (Cov rows a x z ∧ rows 1 x z)) :=
        Ex.lt.comp ((Cov.ex a).guard (by decide)) (fun _ _ h => h.1.le)
      obtain ⟨z', hz', hx'⟩ := hΦ.reflect hR h1 hu ⟨z, hz, c, hu, hCz, hcz⟩
      obtain ⟨y, hy, hCy⟩ := (ihr hor).1 z' hz'
      exact ⟨y, hy, z', hx', hCy⟩
    exact ⟨hc, (Cov.ex _).lift hR h2 hc⟩
  | gen L' r ihr =>
    rintro ⟨hj, hor⟩
    have hc : ∀ u < c, ∃ y < c, Cov rows (.gen L' r) u y := by
      intro u hu
      obtain ⟨e', ⟨c', hc', hP⟩, he'⟩ := hin L' hj
      have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ Pat rows L' x z) :=
        Ex.lt.comp (Pat.ex L') (fun _ _ h => h.lt.le)
      obtain ⟨z', hz', hx'⟩ := hΦ.reflect hR h1 hu ⟨e', he', c', hu.trans hc', hP⟩
      obtain ⟨y, hy, hCy⟩ := (ihr hor).1 z' hz'
      exact ⟨y, hy, z', hx', hCy⟩
    exact ⟨hc, (Cov.ex _).lift hR h2 hc⟩

/-- Every term with generators `Below … L` is covered cofinally below the source of a
`Pat L` pattern. -/
theorem pat_cofinal (hR : presents (· ≤ 2) false rows) {L : List ℕ} {c e : Ord}
    (h : Pat rows L c e) : ∀ t : Tm, t.ok L → ∀ u < c, ∃ y < c, Cov rows t u y := by
  obtain ⟨b, -, hcb, h2, hin⟩ := key hR L h
  exact fun t ht => (pattern_lemma hR hcb h2 hin t ht).1

/-! ### 5. Values, towers, domination, rank -/

noncomputable def val : Tm → Ord
  | .nil => 0
  | .wrap a r => ω ^ val a + val r
  | .gen L r => ε_ (idx L) + val r

/-- `k`-fold `ω`-tower over `s`. -/
def tw (s : Tm) : ℕ → Tm
  | 0 => s
  | k + 1 => .wrap (tw s k) .nil

theorem val_tw (s : Tm) : ∀ k : ℕ, val (tw s k) = (fun a => ω ^ a)^[k] (val s)
  | 0 => rfl
  | k + 1 => by
    rw [tw, val, val_tw s k, Function.iterate_succ_apply']
    simp [val]

theorem tw_ok {L : List ℕ} {s : Tm} (hs : s.ok L) : ∀ k : ℕ, (tw s k).ok L
  | 0 => hs
  | k + 1 => ⟨tw_ok hs k, trivial⟩

/-- Every ordinal below `ε_(idx L)` is dominated by the value of a term with generators
`Below … L` and value still below `ε_(idx L)`. -/
theorem exists_term (L : List ℕ) (β : Ord) (hβ : β < ε_ (idx L)) :
    ∃ t : Tm, t.ok L ∧ β ≤ val t ∧ val t < ε_ (idx L) := by
  rcases eps_split _ β hβ with h0 | ⟨ν, hν, hb⟩
  · obtain ⟨k, hk⟩ := lt_epsilon_zero.1 h0
    refine ⟨tw .nil k, tw_ok (L := L) (s := .nil) trivial k, by rw [val_tw]; exact hk.le, ?_⟩
    rw [val_tw]
    exact (iterate_omega0_opow_lt_epsilon_zero k).trans_le
      (veblen_le_veblen_iff_right.2 zero_le)
  · obtain ⟨L', hbL, hνL⟩ := below_cofinal L ν hν
    have hlt : idx L' < idx L := idx_lt_of_below hbL
    let s : Tm := .gen L' (.wrap .nil .nil)
    have hs : val s = Order.succ (ε_ (idx L')) := by
      simp [s, val, Order.succ_eq_add_one]
    have hb' : β < ε_ (Order.succ (idx L')) :=
      hb.trans_le (veblen_le_veblen_iff_right.2 (Order.succ_le_succ hνL))
    rw [epsilon_succ_eq_nfp, lt_nfp_iff] at hb'
    obtain ⟨k, hk⟩ := hb'
    refine ⟨tw s k, tw_ok (L := L) (s := s) ⟨hbL, trivial, trivial⟩ k, by rw [val_tw, hs]; exact hk.le, ?_⟩
    rw [val_tw, hs, Order.succ_eq_add_one]
    exact iterate_lt_epsilon (add_one_lt_epsilon (veblen_lt_veblen_iff_right.2 hlt)) k

/-- `n` consecutive copies of `wrap c nil`. -/
def rep (c : Tm) : ℕ → Tm
  | 0 => .nil
  | n + 1 => .wrap c (rep c n)

theorem val_rep (c : Tm) : ∀ n : ℕ, val (rep c n) = ω ^ val c * (n : Ord)
  | 0 => by simp [rep, val]
  | n + 1 => by
    rw [rep, val, val_rep c n, natCast_succ_eq, mul_add, mul_one]

theorem wrap_reflect (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : Tm}
    (hxy : rows 1 x y) (hz : z < y) (hC : Cov rows c x z) {u : Ord} (hu : u < x) :
    ∃ z' < x, ∃ x', u < x' ∧ (Cov rows c x' z' ∧ rows 1 x' z') := by
  have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ (Cov rows c x z ∧ rows 1 x z)) :=
    Ex.lt.comp ((Cov.ex c).guard (by decide)) (fun _ _ h => h.1.le)
  exact hΦ.reflect hR hxy hu
    ⟨z, hz, x, hu, hC, rowOne_between hR (by decide) hC.le hz.le hxy⟩

theorem rep_cofinal (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : Tm}
    (hxy : rows 1 x y) (hz : z < y) (hC : Cov rows c x z) :
    ∀ n : ℕ, ∀ u < x, ∃ y' < x, Cov rows (rep c n) u y'
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | n + 1, u, hu => by
    obtain ⟨z', hz', hx'⟩ := wrap_reflect hR hxy hz hC hu
    obtain ⟨y', hy', h⟩ := rep_cofinal hR hxy hz hC n z' hz'
    exact ⟨y', hy', z', hx', h⟩

/-- **Domination** (up to `≥`).  If `t` is covered in `(u, y]` and `β < val t`, some term `s`
with `β ≤ val s < val t` is covered in `(u, z]` for some `z < y`. -/
theorem dom (hR : presents (· ≤ 2) false rows) : ∀ (t : Tm) (u y : Ord), Cov rows t u y →
    ∀ β < val t, ∃ s z, β ≤ val s ∧ val s < val t ∧ z < y ∧ Cov rows s u z := by
  intro t
  induction t with
  | nil => intro u y _ β hβ; exact absurd hβ (not_lt.2 zero_le)
  | wrap a r iha ihr =>
    rintro u y ⟨z₁, ⟨x, hux, hCa, hx⟩, hCr⟩ β hβ
    have hwa : ω ^ val a ≤ val (.wrap a r) := le_self_add
    rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
    · rcases eq_or_ne (val a) 0 with h0 | h0
      · rw [h0, opow_zero] at h
        obtain rfl : β = 0 := Order.lt_one_iff.1 h
        refine ⟨.nil, u, le_rfl, ?_, hux.trans_le (hCa.le.trans hCr.le), le_rfl⟩
        exact (opow_pos _ omega0_pos).trans_le hwa
      · obtain ⟨γ, hγ, n, hn⟩ := (lt_omega0_opow h0).1 h
        obtain ⟨c, z, hγc, hca, hz, hCc⟩ := iha x z₁ hCa γ hγ
        obtain ⟨y', hy', hrep⟩ := rep_cofinal hR hx hz hCc n u hux
        refine ⟨rep c n, y', ?_, ?_, hy'.trans_le (hCa.le.trans hCr.le), hrep⟩
        · rw [val_rep]
          exact hn.le.trans (mul_le_mul' (opow_le_opow_right omega0_pos hγc) le_rfl)
        · rw [val_rep]
          exact (opow_mul_lt_opow (natCast_lt_omega0 n) hca).trans_le hwa
    · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr z₁ y hCr β' hβ'
      refine ⟨.wrap a s, z, ?_, ?_, hz, z₁, ⟨x, hux, hCa, hx⟩, hCs⟩
      · exact add_le_add le_rfl hs1
      · exact (add_lt_add_iff_left _).2 hs2
  | gen L r ihr =>
    rintro u y ⟨e, ⟨c, huc, hP⟩, hCr⟩ β hβ
    rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
    · obtain ⟨s, hso, hs1, hs2⟩ := exists_term L β h
      obtain ⟨z, hz, hCs⟩ := pat_cofinal hR hP s hso u huc
      exact ⟨s, z, hs1, hs2.trans_le le_self_add, hz.trans (hP.lt.trans_le hCr.le), hCs⟩
    · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr e y hCr β' hβ'
      refine ⟨.gen L s, z, ?_, ?_, hz, e, ⟨c, huc, hP⟩, hCs⟩
      · exact add_le_add le_rfl hs1
      · exact (add_lt_add_iff_left _).2 hs2

/-- **Rank lemma.**  If `x ≤₁ y` and `t` is covered in `(x, y]`, then `ω ^ val t ∣ x`. -/
theorem rank (hR : presents (· ≤ 2) false rows) : ∀ v : Ord, ∀ t : Tm, val t = v →
    ∀ x y, rows 1 x y → Cov rows t x y → ω ^ v ∣ x := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t ht x y hxy hC
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
    obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := dom hR t x y hC β (by rw [ht]; exact hβ)
    obtain ⟨z', hz', x', hux, hCx, hx⟩ := wrap_reflect hR hxy hz hCs hu
    exact ⟨x', hux, hCx.le.trans_lt hz', (opow_dvd_opow ω hs1).trans
      (IH (val s) (ht ▸ hs2) s rfl x' z' hx hCx)⟩

/-! ### 6. Source bounds -/

/-- The source of a `Pat L` pattern is a multiple of `ε_(idx L)`. -/
theorem epsilon_dvd_source (hR : presents (· ≤ 2) false rows) {L : List ℕ} {c e : Ord}
    (h : Pat rows L c e) : ε_ (idx L) ∣ c := by
  rw [← omega0_opow_epsilon]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨t, hto, ht1, -⟩ := exists_term L β hβ
  obtain ⟨y, hy, z, ⟨x, hux, hCx, hx⟩, hzy⟩ :=
    pat_cofinal hR h (.wrap t .nil) ⟨hto, trivial⟩ u hu
  exact ⟨x, hux, (hCx.le.trans hzy).trans_lt hy,
    (opow_dvd_opow ω ht1).trans (rank hR _ t rfl x z hx hCx)⟩

/-- **Source bound.**  The source of a `Pat L` pattern is at least `ε_(idx L)`. -/
theorem epsilon_le_source (hR : presents (· ≤ 2) false rows) {L : List ℕ} {c e : Ord}
    (h : Pat rows L c e) : ε_ (idx L) ≤ c := by
  obtain ⟨b, -, hcb, h2, -⟩ := key hR L h
  have h0 : (0 : Ord) < c := (Proofs.N61.strict_row_source_isLimit hR
    (by decide : 0 < 2) (by decide) hcb h2).bot_lt
  exact le_of_dvd h0.ne' (epsilon_dvd_source hR h)

/-- A level-`m` pair (`m ≥ 1`) is the outer pair of a `Pat [m]` pattern. -/
theorem pat_of_level (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m) {c b : Ord}
    (hcb : c < b) (h2 : rows 2 c b) (h1 : rows 1 c (b + (m : Ord))) :
    Pat rows [m] c (b + (m : Ord)) := by
  have hb : b < b + (m : Ord) := lt_add_of_pos_right _ (by exact_mod_cast hm)
  have hbare : Pat rows [] c b := ⟨⟨b, ⟨hcb, h2⟩, le_rfl⟩, rowOne_of_rowTwo hR h2⟩
  have hΦ : Ex rows (fun u y => ∃ x, u < x ∧ Pat rows [] x y) :=
    Ex.lt.comp (Pat.ex _) (fun _ _ h => h.lt.le)
  have hc : ∀ u < c, ∃ y < c, ∃ x, u < x ∧ Pat rows [] x y :=
    fun u hu => hΦ.reflect hR h1 hu ⟨b, hb, c, hu, hbare⟩
  obtain ⟨y, hyb, x, hcx, hP⟩ := hΦ.lift hR h2 hc c hcb
  exact ⟨⟨b, ⟨⟨y, ⟨x, hcx, hP⟩, hyb⟩, h2⟩, le_rfl⟩, h1⟩

/-- **Level bound.**  If `c <₂ b` and `c ≤₁ b + m` with `m ≥ 1`, then `ε_(ω^m) ≤ c`. -/
theorem epsilon_omega_pow_le_source (hR : presents (· ≤ 2) false rows) {m : ℕ} (hm : 1 ≤ m)
    {c b : Ord} (hcb : c < b) (h2 : rows 2 c b) (h1 : rows 1 c (b + (m : Ord))) :
    ε_ (ω ^ (m : Ord)) ≤ c := by
  have := epsilon_le_source hR (pat_of_level hR hm hcb h2 h1)
  simpa [idx] using this

/-! ### 7. The exclusions (L_n) and `ε_(ω^ω) ≤ σ` -/

/-- **(L_n)** for `E n = ε_(ω^n)`, in the exact shape of hypothesis `hL` of
`RnSigmaExact.iSup_le_iterationSup_of_exclusion` (the bound is even on the source `c`). -/
theorem exclusion (hR : presents (· ≤ 2) false rows) :
    ∀ n : ℕ, 1 ≤ n → ∀ r c b : Ord, r < c → c < b → rows 1 r (b + (n : Ord)) →
      rows 1 c (b + (n : Ord)) → rows 2 c b → ε_ (ω ^ (n : Ord)) ≤ b :=
  fun _ hn _ _ _ _ hcb _ hc h2 => (epsilon_omega_pow_le_source hR hn hcb h2 hc).trans hcb.le

theorem iSup_epsilon_le_sigma (hR : presents (· ≤ 2) false rows) :
    (⨆ n : ℕ, ε_ (ω ^ ((n + 1 : ℕ) : Ord))) ≤ RnLimitIterationCode.iterationSup :=
  RnSigmaExact.iSup_le_iterationSup_of_exclusion hR (fun n => ε_ (ω ^ (n : Ord)))
    (exclusion hR)

/-- `ε_(ω^n) ≤ B(n)` for `n ≥ 1`. -/
theorem epsilon_omega_pow_lt_sibling (hR : presents (· ≤ 2) false rows) (n : ℕ) (hn : 1 ≤ n) :
    ε_ (ω ^ (n : Ord)) < RnLimitRowCode.value n := by
  obtain ⟨r, c, b, hrc, hcb, hr, hc, hp, hv⟩ := RnWilkenLandmarksSibling.value_pair hR n
  calc ε_ (ω ^ (n : Ord)) ≤ c := epsilon_omega_pow_le_source hR hn hcb hp hc
    _ < b := hcb
    _ ≤ b + (n : Ord) := le_self_add
    _ = RnLimitRowCode.value n := hv.symm

/-- **`ε_(ω^ω) ≤ σ`.** -/
theorem epsilon_omega_omega_le_sigma (hR : presents (· ≤ 2) false rows) :
    ε_ (ω ^ ω) ≤ RnLimitIterationCode.iterationSup := by
  refine le_of_forall_lt fun β hβ => ?_
  have hσ : ∀ n : ℕ, 1 ≤ n → ε_ (ω ^ (n : Ord)) < RnLimitIterationCode.iterationSup :=
    fun n hn => (epsilon_omega_pow_lt_sibling hR n hn).trans
      (RnLimitIterationCode.value_lt_iterationSup hR n)
  rcases eps_split _ β hβ with h0 | ⟨ν, hν, hb⟩
  · refine h0.trans ((veblen_le_veblen_iff_right.2 zero_le).trans_lt (hσ 1 le_rfl))
  · obtain ⟨γ, hγ, k, hk⟩ := (lt_omega0_opow omega0_ne_zero).1 hν
    obtain ⟨j, rfl⟩ := lt_omega0.1 hγ
    have hνj : Order.succ ν ≤ ω ^ ((j + 1 : ℕ) : Ord) := by
      refine Order.succ_le_of_lt (hk.trans ?_)
      rw [Nat.cast_succ, opow_add, opow_one]
      exact (mul_lt_mul_iff_of_pos_left (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 k)
    exact hb.trans_le ((veblen_le_veblen_iff_right.2 hνj).trans (hσ (j + 1) (by omega)).le)

/-! ### 8. Exactness reduced to the upper witnesses (U_n) alone -/

/-- `sup_n ε_(ω^(n+1)) = ε_(ω^ω)`. -/
theorem iSup_epsilon_omega_pow :
    (⨆ n : ℕ, ε_ (ω ^ ((n + 1 : ℕ) : Ord))) = ε_ (ω ^ ω) := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun n => veblen_le_veblen_iff_right.2 ?_
    exact opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le
  · refine le_of_forall_lt fun β hβ => ?_
    have hsup : ∀ n : ℕ, ε_ (ω ^ ((n + 1 : ℕ) : Ord)) ≤ ⨆ n : ℕ, ε_ (ω ^ ((n + 1 : ℕ) : Ord)) :=
      Ordinal.le_iSup (fun n : ℕ => ε_ (ω ^ ((n + 1 : ℕ) : Ord)))
    rcases eps_split _ β hβ with h0 | ⟨ν, hν, hb⟩
    · exact h0.trans_le ((veblen_le_veblen_iff_right.2 zero_le).trans (hsup 0))
    · obtain ⟨γ, hγ, k, hk⟩ := (lt_omega0_opow omega0_ne_zero).1 hν
      obtain ⟨j, rfl⟩ := lt_omega0.1 hγ
      have hνj : Order.succ ν ≤ ω ^ ((j + 1 : ℕ) : Ord) := by
        refine Order.succ_le_of_lt (hk.trans ?_)
        rw [Nat.cast_succ, opow_add, opow_one]
        exact (mul_lt_mul_iff_of_pos_left (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 k)
      exact hb.trans_le ((veblen_le_veblen_iff_right.2 hνj).trans (hsup j))

/-- Hypothesis (A) of `RnSigmaExact.iterationSup_eq_iSup_of_landmarks` for `E n = ε_(ω^n)`. -/
theorem gap (n : ℕ) :
    ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord) < ε_ (ω ^ ((n + 1 : ℕ) : Ord)) := by
  set E := ε_ (ω ^ ((n + 1 : ℕ) : Ord)) with hE
  have hlt : ε_ (ω ^ (n : Ord)) < E := veblen_lt_veblen_iff_right.2
    ((opow_lt_opow_iff_right one_lt_omega0).2 (by exact_mod_cast Nat.lt_succ_self n))
  have hm : IsPrincipal (· * ·) E := by
    have h := isPrincipal_mul_omega0_opow_opow E
    rwa [omega0_opow_epsilon, omega0_opow_epsilon] at h
  have ha : IsPrincipal (· + ·) E := by
    have h := isPrincipal_add_omega0_opow E
    rwa [omega0_opow_epsilon] at h
  have hω1 : ω + 1 < E := add_one_lt_epsilon (omega0_lt_epsilon _)
  exact ha (hm hlt hω1) (natCast_lt_epsilon n _)

/-- **Exactness modulo (U_n).**  If for every `n ≥ 1` the upper witnesses
`ε_(ω^n) ≤₁ ε_(ω^n)·(ω+1)+n`, `ε_(ω^n)·ω <₂ ε_(ω^n)·(ω+1)`, `ε_(ω^n)·ω ≤₁ ε_(ω^n)·(ω+1)+n`
hold, then `σ = ε_(ω^ω)`.  (L) and (A) are discharged here; (U) is the only hypothesis. -/
theorem sigma_eq_of_upper (hR : presents (· ≤ 2) false rows)
    (hU : ∀ n : ℕ, 1 ≤ n →
      rows 1 (ε_ (ω ^ (n : Ord))) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)) ∧
      rows 2 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1)) ∧
      rows 1 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord))) :
    RnLimitIterationCode.iterationSup = ε_ (ω ^ ω) := by
  rw [RnSigmaExact.iterationSup_eq_iSup_of_landmarks hR (fun n => ε_ (ω ^ (n : Ord)))
    (fun n => Ordinal.epsilon_pos _) hU (exclusion hR) (fun n _ => gap n)]
  exact iSup_epsilon_omega_pow

end LogicUnity.CrossRepo.RnSigmaOmegaOmega

#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.key
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.pattern_lemma
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.exists_term
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.dom
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.rank
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.epsilon_le_source
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.epsilon_omega_pow_le_source
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.exclusion
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.iSup_epsilon_le_sigma
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.epsilon_omega_pow_lt_sibling
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.epsilon_omega_omega_le_sigma
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.iSup_epsilon_omega_pow
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.gap
#print axioms LogicUnity.CrossRepo.RnSigmaOmegaOmega.sigma_eq_of_upper
