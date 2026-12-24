import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat

/-!
# New Movers in Closure (`fill` / `gen_in`) Along Orders Longer Than ω

Resolves open item #4 of `lanes/main/agents-2026-12-23/movers-sums/NOTE.md`
(sub-item of item #21 of `BLOCKED-OPUS56.md`):
"Along orders longer than ω the closure adds new movers, not only new points.
Whether this can be avoided is not examined."

Main results (all Lean-checked, zero `sorry`, zero `native_decide`):
1. **Mover-count exponent ceiling**:
   - `closed_zero_movers_exp_zero`: if `Gaps Q e` and `Q.2 = []`, every `e_i = 0` (`pl e i < ω`).
   - `closed_one_mover_exp_le_one`: if `Gaps Q e` and `Q.2.length ≤ 1`, every `e_i ≤ 1` (`pl e i < ω ^ 2`).
   - `two_movers_unbounded_exp`: for every `k : ℕ`, there is a closed 2-mover pattern with `e_i = k`.
2. **Exact sharp threshold `α = ω * 2` for avoiding new movers**:
   - `fill_no_new_movers_lt_omega_mul_two`: for every `α < ω * 2`, every pattern `D`, and every copy `ρ`
     of `D` along `α`, there is a closed pattern `Q` with `Q.2.length = D.2.length` (zero new movers)
     containing `D` and a copy `X` of `Q` along `α` extending `ρ`.
   - `new_movers_unavoidable_ge_omega_mul_two`: for every `α ≥ ω * 2`, the explicit 5-point 1-mover
     pattern `counterD = (5, [[(0, 2), (3, 4)]])` has a valid copy `counterRho = (0, 1, 2, ω, ω + 1)`
     along `α`, yet every closed `Q` containing `counterD` with a copy extending `counterRho` satisfies
     `2 ≤ Q.2.length`.
   - `jpat_new_movers_unavoidable_ge_omega_mul_two`: the same impossibility lifts to `JPat` and
     `gen r h Q v N` for every regular `θ > ℵ₀` and every `α ≥ ω * 2`.
3. **Uniform `+3` new-mover closure**:
   - `fill_three_new_movers`: for every ordinal `α`, every pattern `D`, and every copy `ρ` of `D`
     along `α`, there is a closed `Q` with `Q.2.length ≤ D.2.length + 3` containing `D` and a copy
     extending `ρ`.
   - `gen_in_three_new_movers`: the same uniform `Q.2.length ≤ P.movs.length + 3` bound for `JPat`.
-/

namespace LogicUnity.CrossRepo.GeminiMeasBothNewMovers

open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb sm_lt)
open LogicUnity.CrossRepo.MainMeasMov (Data rel Ext ext_iff)
open LogicUnity.CrossRepo.MainMeasBoth

set_option autoImplicit false

universe u w

/-! ### Helper lemmas -/

private theorem ord_sub_pos {a b : Ordinal.{u}} (h : a < b) : 0 < b - a := by
  by_contra hc
  have hz : b - a = 0 := le_antisymm (not_lt.mp hc) zero_le
  have he := Ordinal.add_sub_cancel_of_le h.le
  rw [hz, add_zero] at he
  exact h.ne he

private theorem ord_mul_two (a : Ordinal.{u}) : a * 2 = a + a := by
  rw [show (2 : Ordinal.{u}) = 1 + 1 by norm_num, mul_add, mul_one]

private theorem ord_absorb_omega {a b : Ordinal.{u}} (ha : a < ω) (hb : ω ≤ b) : a + b = b :=
  pw_absorb (γ := 1) (by rwa [opow_one]) (by rwa [opow_one])

/-! ### Part 1: Mover-count exponent ceiling -/

/-- A closed pattern with zero movers has all gap exponents equal to `0`. -/
theorem closed_zero_movers_exp_zero {Q : Data} {e : List ℕ} (g : Gaps Q e) (h0 : Q.2.length = 0) :
    ∀ i < Q.1 - 1, e.getD i 0 = 0 := by
  intro i hi
  rcases g.2.1 i hi with z | ⟨l, hl, -⟩
  · exact z
  · have : Q.2 = [] := List.eq_nil_of_length_eq_zero h0
    rw [this] at hl
    exact absurd hl List.not_mem_nil

/-- In `Gaps Q e`, a single mover cannot both move `b` to `i` and fix `t + 1` when `b ≤ t < i`. -/
theorem gaps_mover_no_fix_between {Q : Data} {e : List ℕ} (g : Gaps Q e) {l : List (ℕ × ℕ)}
    (hl : l ∈ Q.2) {b t i : ℕ} (hb : b ≤ t) (ht : t < i) (hi : i < Q.1)
    (hbi : (b, i) ∈ l) (htf : (t + 1, t + 1) ∈ l) : False := by
  have h1 : b < Q.1 := by omega
  have h2 : t + 1 < Q.1 := by omega
  have hpair := (g.pairs (φ := Nat.cast) cast_strict.{0} (a := ⟨l, hl⟩)
    (i := ⟨b, h1⟩) (j := ⟨i, hi⟩) (i' := ⟨t + 1, h2⟩) (j' := ⟨t + 1, h2⟩) hbi htf).2
    (Fin.mk_le_mk.mpr (by omega))
  have hlt : pl.{0} e b < pl.{0} e (t + 1) := plc_lt _ e (by omega) (by rw [g.1]; omega)
  have hpos : 0 < pl.{0} e (t + 1) - pl.{0} e b := ord_sub_pos hlt
  have hle : pl.{0} e (t + 1) ≤ pl.{0} e i := plc_mono _ e (by omega)
  have hgt : pl.{0} e (t + 1) < pl.{0} e i + (pl.{0} e (t + 1) - pl.{0} e b) :=
    lt_of_le_of_lt hle (lt_add_of_pos_right _ hpos)
  exact not_lt_of_ge hpair hgt

/-- A closed pattern with at most one mover has all gap exponents at most `1`. -/
theorem closed_one_mover_exp_le_one {Q : Data} {e : List ℕ} (g : Gaps Q e) (h1 : Q.2.length ≤ 1) :
    ∀ i < Q.1 - 1, e.getD i 0 ≤ 1 := by
  intro i hi
  rcases g.2.1 i hi with z | ⟨l, hl, _, t, ht, het, b, _, hbt, hbi⟩
  · omega
  · rcases g.2.1 t (by omega) with zt | ⟨l', hl', htf, -⟩
    · omega
    · have heq : l' = l := by
        cases hQ : Q.2 with
        | nil => rw [hQ] at hl; exact absurd hl List.not_mem_nil
        | cons x xs =>
          cases xs with
          | nil =>
            have hl1 := hl
            have hl1' := hl'
            rw [hQ] at hl1 hl1'
            simp at hl1 hl1'
            rw [hl1, hl1']
          | cons y ys =>
            rw [hQ] at h1
            simp at h1
      subst heq
      exact False.elim (gaps_mover_no_fix_between g hl hbt ht (by omega) hbi htf)

/-- Every closed pattern with at most one mover has all least-copy places below `ω ^ 2`. -/
theorem closed_one_mover_pl_lt_omega_sq {Q : Data} {e : List ℕ} (g : Gaps Q e) (h1 : Q.2.length ≤ 1)
    (i : Fin Q.1) : pl.{u} e i < ω ^ (2 : Ordinal.{u}) := by
  refine sm_lt (MainMeasBoth.right_nl cast_strict.{u}) fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hj1 : j < e.length := by rw [List.length_take] at hj; exact lt_of_lt_of_le hj (Nat.min_le_right _ _)
  have hget : (e.take i)[j] = e.getD j 0 := by
    rw [List.getElem_take, List.getD_eq_getElem _ _ hj1]
  rw [hget]
  have hle := closed_one_mover_exp_le_one g h1 j (by rw [← g.1]; exact hj1)
  have hlt : e.getD j 0 < 2 := by omega
  exact_mod_cast hlt

/-! ### Part 2: Two movers already reach arbitrarily large finite exponents -/

/-- Padded exponent list `[0, 0, 1, 0, 2, 0, ..., 0, k]` of length `2 * k + 1`. -/
def twoExp (k : ℕ) : List ℕ :=
  (List.range (2 * k + 1)).map fun j => if j % 2 = 0 then j / 2 else 0

theorem twoExp_length (k : ℕ) : (twoExp k).length = 2 * k + 1 := by
  simp [twoExp]

theorem twoExp_getD (k j : ℕ) (hj : j < 2 * k + 1) :
    (twoExp k).getD j 0 = if j % 2 = 0 then j / 2 else 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [twoExp_length]; exact hj)]
  simp [twoExp]

/-- Mover `r ∈ {0, 1}` witnessing `e[2*j] = j` for `1 ≤ j ≤ k` with `(j - 1) % 2 = r`. -/
def twoMover (k r : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter fun m => decide (m % 2 = r)).flatMap fun m =>
    [(2 * m, 2 * m + 2), (2 * m + 3, 2 * m + 3)]

/-- Closed 2-mover pattern with `2 * k + 2` seeds and maximum exponent `k`. -/
def twoPat (k : ℕ) : Data := (2 * k + 2, [twoMover k 0, twoMover k 1])

theorem mem_twoMover {k r : ℕ} {p : ℕ × ℕ} :
    p ∈ twoMover k r ↔ ∃ m < k, m % 2 = r ∧ (p = (2 * m, 2 * m + 2) ∨ p = (2 * m + 3, 2 * m + 3)) := by
  simp only [twoMover, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨m, h1, h2, h3⟩
  · rintro ⟨m, h1, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩

theorem twoPat_fix {k m : ℕ} (hm : m < k) {β : Ordinal.{0}}
    (hβ : plc.{0} Nat.cast (twoExp k) (2 * m + 3) ≤ β) :
    plc.{0} Nat.cast (twoExp k) (2 * m + 2) + (β - plc.{0} Nat.cast (twoExp k) (2 * m)) ≤ β := by
  have hlen : (twoExp k).length = 2 * k + 1 := twoExp_length k
  have h1 : plc.{0} Nat.cast (twoExp k) (2 * m + 1) =
      plc.{0} Nat.cast (twoExp k) (2 * m) + ω ^ (m : Ordinal.{0}) := by
    rw [plc_succ _ _ (by omega), twoExp_getD k (2 * m) (by omega)]
    have : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    simp [this, hdiv]
  have h2 : plc.{0} Nat.cast (twoExp k) (2 * m + 2) =
      plc.{0} Nat.cast (twoExp k) (2 * m + 1) + 1 := by
    rw [plc_succ _ _ (by omega), twoExp_getD k (2 * m + 1) (by omega)]
    simp
  have h3 : plc.{0} Nat.cast (twoExp k) (2 * m + 3) =
      plc.{0} Nat.cast (twoExp k) (2 * m + 2) + ω ^ ((m + 1 : ℕ) : Ordinal.{0}) := by
    rw [plc_succ _ _ (by omega), twoExp_getD k (2 * m + 2) (by omega)]
    have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
    simp [hdiv]
  have hle0 : plc.{0} Nat.cast (twoExp k) (2 * m) ≤ β := (plc_mono _ _ (by omega)).trans hβ
  have hlt1 : (ω ^ (m : Ordinal.{0}) + 1) < ω ^ ((m + 1 : ℕ) : Ordinal.{0}) := by
    have ha : ω ^ (m : Ordinal.{0}) < ω ^ ((m + 1 : ℕ) : Ordinal.{0}) :=
      (opow_lt_opow_iff_right one_lt_omega0).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self m))
    have hb : (1 : Ordinal.{0}) < ω ^ ((m + 1 : ℕ) : Ordinal.{0}) := by
      calc (1 : Ordinal.{0}) = ω ^ (0 : Ordinal.{0}) := (opow_zero _).symm
        _ < ω ^ ((m + 1 : ℕ) : Ordinal.{0}) :=
          (opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast Nat.succ_pos m)
    exact isPrincipal_add_omega0_opow _ ha hb
  have hge : ω ^ ((m + 1 : ℕ) : Ordinal.{0}) ≤ β - plc.{0} Nat.cast (twoExp k) (2 * m) := by
    rw [← add_le_add_iff_left (plc.{0} Nat.cast (twoExp k) (2 * m)), Ordinal.add_sub_cancel_of_le hle0]
    have habs : plc.{0} Nat.cast (twoExp k) (2 * m + 3) =
        plc.{0} Nat.cast (twoExp k) (2 * m) + ω ^ ((m + 1 : ℕ) : Ordinal.{0}) := by
      rw [h3, h2, h1, add_assoc (plc.{0} Nat.cast (twoExp k) (2 * m)),
        add_assoc (plc.{0} Nat.cast (twoExp k) (2 * m)), pw_absorb hlt1 le_rfl]
    rw [← habs]
    exact hβ
  rw [h2, h1, add_assoc (plc.{0} Nat.cast (twoExp k) (2 * m)),
    add_assoc (plc.{0} Nat.cast (twoExp k) (2 * m)), pw_absorb hlt1 hge,
    Ordinal.add_sub_cancel_of_le hle0]

theorem twoPat_gaps (k : ℕ) : Gaps (twoPat k) (twoExp k) := by
  refine ⟨by simp [twoPat, twoExp_length], fun i hi => ?_, fun l hl p hp q hq _ _ _ _ => ?_⟩
  · have hi' : i < 2 * k + 1 := by simp [twoPat] at hi; omega
    rw [twoExp_getD k i hi']
    by_cases hev : i % 2 = 0
    · simp only [hev, ↓reduceIte]
      rcases Nat.eq_zero_or_pos (i / 2) with h0 | hpos
      · exact .inl h0
      · right
        let m := i / 2 - 1
        have hm : m < k := by omega
        have hi_eq : i = 2 * m + 2 := by omega
        refine ⟨twoMover k (m % 2), ?_, ?_, 2 * m, by omega, ?_, 2 * m, by omega, le_rfl, ?_⟩
        · simp only [twoPat, List.mem_cons, List.not_mem_nil, or_false]
          rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
        · exact mem_twoMover.mpr ⟨m, hm, rfl, .inr (Prod.ext (by omega) (by omega))⟩
        · rw [twoExp_getD k (2 * m) (by omega)]
          have : (2 * m) % 2 = 0 := by omega
          simp [this]; omega
        · exact mem_twoMover.mpr ⟨m, hm, rfl, .inl (Prod.ext (by omega) (by omega))⟩
    · exact .inl (by simp [hev])
  · simp only [twoPat, List.mem_cons, List.not_mem_nil, or_false] at hl
    have hmem : ∃ r, l = twoMover k r := by rcases hl with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨r, rfl⟩ := hmem
    obtain ⟨m1, hm1, hr1, hp1⟩ := mem_twoMover.mp hp
    obtain ⟨m2, hm2, hr2, hq2⟩ := mem_twoMover.mp hq
    have hp_le : p.1 ≤ p.2 := by rcases hp1 with rfl | rfl <;> omega
    refine ⟨hp_le, fun hle => (leB_iff cast_strict.{0} _ _).mpr ?_⟩
    rw [sm_app, ← plc_sub _ _ hle]
    change plc.{0} Nat.cast (twoExp k) p.2 + (plc.{0} Nat.cast (twoExp k) q.1 - plc.{0} Nat.cast (twoExp k) p.1) ≤
      plc.{0} Nat.cast (twoExp k) q.2
    rcases lt_trichotomy m1 m2 with hlt | rfl | hgt
    · have hgap : 2 * m1 + 3 ≤ 2 * m2 := by omega
      have hq1_ge : 2 * m1 + 3 ≤ q.1 := by rcases hq2 with rfl | rfl <;> omega
      have hq_le : q.1 ≤ q.2 := by rcases hq2 with rfl | rfl <;> omega
      rcases hp1 with rfl | rfl
      · exact (twoPat_fix hm1 (plc_mono _ _ hq1_ge)).trans (plc_mono _ _ hq_le)
      · dsimp only
        rw [Ordinal.add_sub_cancel_of_le (plc_mono _ _ hq1_ge)]
        exact plc_mono _ _ hq_le
    · rcases hp1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · dsimp only; rw [Ordinal.sub_self, add_zero]
      · exact twoPat_fix hm1 le_rfl
      · dsimp only at hle; omega
      · dsimp only; rw [Ordinal.sub_self, add_zero]
    · have : q.1 < p.1 := by rcases hp1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;> omega
      omega

/-- Two movers already reach arbitrarily large finite exponents `k` (and places `≥ ω ^ k`). -/
theorem two_movers_unbounded_exp (k : ℕ) :
    ∃ (Q : Data) (e : List ℕ), Q.2.length = 2 ∧ Gaps Q e ∧ Closed Q ∧
      ∃ i < Q.1 - 1, e.getD i 0 = k := by
  refine ⟨twoPat k, twoExp k, rfl, twoPat_gaps k, (twoPat_gaps k).closed, 2 * k, by simp [twoPat], ?_⟩
  rw [twoExp_getD k (2 * k) (by omega)]
  have : (2 * k) % 2 = 0 := by omega
  simp [this]

/-! ### Part 3: Unavoidability of new movers at every `α ≥ ω * 2` -/

/-- Explicit 5-point, 1-mover counterexample pattern: `0 ↦ 2`, `3 ↦ 4`. -/
def counterD : Data := (5, [[(0, 2), (3, 4)]])

private theorem omega_lt_omega_mul_two : (ω : Ordinal.{u}) < ω * 2 := by
  rw [ord_mul_two]
  exact lt_add_of_pos_right ω omega0_pos

/-- Explicit copy `(0, 1, 2, ω, ω + 1)` along any `α ≥ ω * 2`. -/
noncomputable def counterRho {α : Ordinal.{u}} (hα : ω * 2 ≤ α) : Fin 5 → Iio α :=
  fun i => match i with
  | ⟨0, _⟩ => ⟨0, lt_of_lt_of_le (omega0_pos.trans omega_lt_omega_mul_two) hα⟩
  | ⟨1, _⟩ => ⟨1, lt_of_lt_of_le (one_lt_omega0.trans omega_lt_omega_mul_two) hα⟩
  | ⟨2, _⟩ => ⟨2, lt_of_lt_of_le ((by exact_mod_cast natCast_lt_omega0 2 : (2 : Ordinal.{u}) < ω).trans omega_lt_omega_mul_two) hα⟩
  | ⟨3, _⟩ => ⟨ω, lt_of_lt_of_le omega_lt_omega_mul_two hα⟩
  | ⟨4, _⟩ => ⟨ω + 1, lt_of_lt_of_le (by
      rw [ord_mul_two]
      exact (add_lt_add_iff_left ω).mpr one_lt_omega0) hα⟩

theorem counterRho_strictMono {α : Ordinal.{u}} (hα : ω * 2 ≤ α) : StrictMono (counterRho hα) := by
  have h1 : (1 : Ordinal.{u}) < ω := one_lt_omega0
  have h2 : (2 : Ordinal.{u}) < ω := by exact_mod_cast natCast_lt_omega0 2
  have h3 : (ω : Ordinal.{u}) < ω + 1 := lt_add_of_pos_right ω zero_lt_one
  intro i j hij
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
  all_goals
    change (counterRho hα _ : Ordinal.{u}) < (counterRho hα _ : Ordinal.{u})
    simp only [counterRho]
    first
    | exact zero_lt_one
    | exact zero_lt_two
    | exact omega0_pos
    | exact omega0_pos.trans h3
    | exact one_lt_two
    | exact h1
    | exact h1.trans h3
    | exact h2
    | exact h2.trans h3
    | exact h3

theorem counterRho_ext {α : Ordinal.{u}} (hα : ω * 2 ≤ α) : Ext (rel counterD) (counterRho hα) := by
  have hωle : (ω : Ordinal.{u}) ≤ α := omega_lt_omega_mul_two.le.trans hα
  have hsub_omega : (ω : Ordinal.{u}) ≤ α - ω := by
    rw [← add_le_add_iff_left (ω : Ordinal.{u}), Ordinal.add_sub_cancel_of_le hωle, ← ord_mul_two]
    exact hα
  refine (ext_iff (counterRho_strictMono hα)).mpr ?_
  rintro ⟨l, hl⟩ i j hij
  have hl' : l = [(0, 2), (3, 4)] := List.mem_singleton.mp hl
  subst hl'
  have h1 : (i = 0 ∧ j = 2) ∨ (i = 3 ∧ j = 4) := by
    have hmem : (i.val, j.val) ∈ [(0, 2), (3, 4)] := hij
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact .inr ⟨Fin.ext h1, Fin.ext h2⟩
  have h2 : i ≤ j := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h3 : (counterRho hα j : Ordinal.{u}) + (α - counterRho hα i) ≤ α := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (2 : Ordinal.{u}) + (α - 0) ≤ α
      rw [Ordinal.sub_zero]
      exact (ord_absorb_omega (by exact_mod_cast natCast_lt_omega0 2) hωle).le
    · change (ω + 1 : Ordinal.{u}) + (α - ω) ≤ α
      rw [add_assoc, ord_absorb_omega one_lt_omega0 hsub_omega, Ordinal.add_sub_cancel_of_le hωle]
  refine ⟨h2, h3, fun i' j' hij' hii' => ?_⟩
  have h1' : (i' = 0 ∧ j' = 2) ∨ (i' = 3 ∧ j' = 4) := by
    have hmem : (i'.val, j'.val) ∈ [(0, 2), (3, 4)] := hij'
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact .inl ⟨Fin.ext ha, Fin.ext hb⟩
    · exact .inr ⟨Fin.ext ha, Fin.ext hb⟩
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Ordinal.sub_self, add_zero]
  · change (2 : Ordinal.{u}) + (ω - 0) ≤ ω + 1
    rw [Ordinal.sub_zero, ord_absorb_omega (by exact_mod_cast natCast_lt_omega0 2) le_rfl]
    exact le_self_add
  · exfalso; exact not_lt_of_ge hii' (by decide : (0 : Fin 5) < 3)
  · rw [Ordinal.sub_self, add_zero]

/-- **Unavoidability of new movers at every `α ≥ ω * 2`**:
every closed pattern `Q` containing `counterD` that admits a copy extending `counterRho`
must have strictly more movers (`2 ≤ Q.2.length`, whereas `counterD.2.length = 1`). -/
theorem new_movers_unavoidable_ge_omega_mul_two {α : Ordinal.{u}} (hα : ω * 2 ≤ α)
    {Q : Data} {P : Fin 5 → Fin Q.1} {X : Fin Q.1 → Iio α}
    (hQ : Closed Q) (hC : Contains counterD Q P) (hX : StrictMono X) (hE : Ext (rel Q) X)
    (hXP : X ∘ P = counterRho hα) :
    2 ≤ Q.2.length := by
  obtain ⟨e, -, g⟩ := hQ
  have hPval (i : Fin 5) : (X (P i) : Ordinal.{u}) = (counterRho hα i : Ordinal.{u}) :=
    congrArg Subtype.val (congrFun hXP i)
  have hP3val : (X (P 3) : Ordinal.{u}) = ω := hPval 3
  have hP4val : (X (P 4) : Ordinal.{u}) = ω + 1 := hPval 4
  -- P 4 = P 3 + 1 since no ordinal lies strictly between ω and ω + 1
  have hP34_lt : (P 3).val < (P 4).val := hC.1 (by decide : (3 : Fin 5) < 4)
  have hP4 : (P 4).val = (P 3).val + 1 := by
    by_contra hne
    have hmid : (P 3).val + 1 < (P 4).val := by omega
    have hlt1 : (ω : Ordinal.{u}) < X ⟨(P 3).val + 1, by omega⟩ := by
      rw [← hP3val]; exact hX (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hlt2 : (X ⟨(P 3).val + 1, by omega⟩ : Ordinal.{u}) < ω + 1 := by
      rw [← hP4val]; exact hX (Fin.mk_lt_mk.mpr hmid)
    exact not_lt_of_ge (Order.succ_le_of_lt hlt1) (by simpa [Order.succ_eq_add_one] using hlt2)
  -- e[P 3] = 0 since ω + ω^e[P 3] ≤ ω + 1
  have heP3 : e.getD (P 3).val 0 = 0 := by
    have hgap := gap_ge g hX hE (P 3).val (by omega)
    have h4eq : (⟨(P 3).val + 1, by omega⟩ : Fin Q.1) = P 4 := Fin.ext hP4.symm
    rw [h4eq, hP3val, hP4val] at hgap
    rw [add_le_add_iff_left] at hgap
    by_contra hne
    have hge : (ω : Ordinal.{u}) ≤ ω ^ (e.getD (P 3).val 0 : Ordinal.{u}) := by
      calc (ω : Ordinal.{u}) = ω ^ (1 : Ordinal.{u}) := (opow_one _).symm
        _ ≤ ω ^ (e.getD (P 3).val 0 : Ordinal.{u}) :=
          (opow_le_opow_iff_right one_lt_omega0).mpr (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne))
    exact not_lt_of_ge (hge.trans hgap) one_lt_omega0
  -- For all t + 1 < P 3, e[t] = 0 since X(t+1) < X(P 3) = ω
  have he_lt : ∀ t, t + 1 < (P 3).val → e.getD t 0 = 0 := by
    intro t ht
    have hgap := gap_ge g hX hE t (by omega)
    have hlt : (X ⟨t + 1, by omega⟩ : Ordinal.{u}) < ω := by
      rw [← hP3val]; exact hX (Fin.mk_lt_mk.mpr ht)
    have hle : ω ^ (e.getD t 0 : Ordinal.{u}) < ω :=
      lt_of_le_of_lt (le_add_self.trans hgap) hlt
    by_contra hne
    have hge : (ω : Ordinal.{u}) ≤ ω ^ (e.getD t 0 : Ordinal.{u}) := by
      calc (ω : Ordinal.{u}) = ω ^ (1 : Ordinal.{u}) := (opow_one _).symm
        _ ≤ ω ^ (e.getD t 0 : Ordinal.{u}) :=
          (opow_le_opow_iff_right one_lt_omega0).mpr (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne))
    exact not_lt_of_ge hge hle
  -- Extract the mover l' ∈ Q.2 extending [(0, 2), (3, 4)]
  obtain ⟨l', hl', hmap⟩ := hC.2 [(0, 2), (3, 4)] List.mem_cons_self
  have h02 : ((P 0).val, (P 2).val) ∈ l' := hmap ⟨0, by decide⟩ ⟨2, by decide⟩ (by simp)
  have h34 : ((P 3).val, (P 4).val) ∈ l' := hmap ⟨3, by decide⟩ ⟨4, by decide⟩ (by simp)
  -- P 0 < P 1 < P 2 < P 3
  have h01 : (P 0).val < (P 1).val := hC.1 (by decide : (0 : Fin 5) < 1)
  have h12 : (P 1).val < (P 2).val := hC.1 (by decide : (1 : Fin 5) < 2)
  have h23 : (P 2).val < (P 3).val := hC.1 (by decide : (2 : Fin 5) < 3)
  -- Therefore e[P 3 - 1] ≠ 0
  have he_prev : e.getD ((P 3).val - 1) 0 ≠ 0 := by
    intro hz
    have hall0 : ∀ t ≤ (P 3).val, e.getD t 0 = 0 := by
      intro t ht
      rcases lt_or_eq_of_le ht with hlt | rfl
      · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hlt) with hlt2 | heq
        · exact he_lt t (by omega)
        · rw [heq]; exact hz
      · exact heP3
    have hpl_nat : ∀ k ≤ (P 4).val, plc.{0} Nat.cast e k = (k : Ordinal.{0}) := by
      intro k hk
      induction k with
      | zero => simp [plc_zero]
      | succ k ih =>
        have hlen := g.1
        rw [plc_succ _ _ (by omega), ih (by omega), hall0 k (by omega),
          Nat.cast_zero, opow_zero, Nat.cast_add, Nat.cast_one]
    have hpair := (g.pairs (φ := Nat.cast) cast_strict.{0} (a := ⟨l', hl'⟩)
      (i := P 0) (j := P 2) (i' := P 3) (j' := P 4) h02 h34).2 (Fin.mk_le_mk.mpr (by omega))
    rw [hpl_nat (P 0).val (by omega), hpl_nat (P 2).val (by omega),
      hpl_nat (P 3).val (by omega), hpl_nat (P 4).val le_rfl] at hpair
    have hsub : ((P 3).val : Ordinal.{0}) - ((P 0).val : Ordinal.{0}) =
        (((P 3).val - (P 0).val : ℕ) : Ordinal.{0}) := by
      have hadd : ((P 0).val : Ordinal.{0}) + (((P 3).val - (P 0).val : ℕ) : Ordinal.{0}) =
          ((P 3).val : Ordinal.{0}) := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
      rw [← hadd, Ordinal.add_sub_cancel]
    rw [hsub, ← Nat.cast_add] at hpair
    have hnat : (P 2).val + ((P 3).val - (P 0).val) ≤ (P 4).val := Nat.cast_le.mp hpair
    omega
  -- By Gaps Q e, some mover m ∈ Q.2 fixes P 3
  rcases g.2.1 ((P 3).val - 1) (by omega) with z | ⟨m, hm, hfix, -⟩
  · exact absurd z he_prev
  · rw [show (P 3).val - 1 + 1 = (P 3).val by omega] at hfix
    have hne : m ≠ l' := by
      intro heq
      subst heq
      have hpair := (g.pairs (φ := Nat.cast) cast_strict.{0} (a := ⟨m, hm⟩)
        (i := P 3) (j := P 4) (i' := P 3) (j' := P 3) h34 hfix).2 le_rfl
      rw [Ordinal.sub_self, add_zero] at hpair
      have hlt : pl.{0} e (P 3).val < pl.{0} e (P 4).val := plc_lt _ e hP34_lt (by rw [g.1]; omega)
      exact not_lt_of_ge hpair hlt
    cases hQ2 : Q.2 with
    | nil => rw [hQ2] at hl'; exact absurd hl' List.not_mem_nil
    | cons x xs =>
      cases xs with
      | nil =>
        rw [hQ2] at hl' hm
        simp at hl' hm
        exact absurd (hm.trans hl'.symm) hne
      | cons y ys => simp

/-! ### Part 4: Below `ω * 2`, no new movers are ever needed -/

/-- Every strictly increasing map on `Iio α` is non-decreasing (`x ≤ σ x`). -/
private theorem strictMono_id_le_iio {α : Ordinal.{u}} {σ : Iio α → Iio α} (hσ : StrictMono σ) :
    ∀ x : Iio α, x ≤ σ x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra hc
    exact not_le_of_gt (hσ (not_le.mp hc)) (ih _ (not_le.mp hc))

/-- Below `ω * 2`, every strictly increasing map on `Iio (ω + N)` fixes every ordinal `≥ ω`. -/
private theorem strictMono_fix_ge_omega {N : ℕ} {σ : Iio (ω + (N : Ordinal.{u})) → Iio (ω + (N : Ordinal.{u}))}
    (hσ : StrictMono σ) :
    ∀ k (hk : k < N),
      σ ⟨ω + (k : Ordinal.{u}), (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr hk)⟩ =
      ⟨ω + (k : Ordinal.{u}), (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr hk)⟩ := by
  have hstep : ∀ d k (hk : k + d = N) (hd : 0 < d),
      σ ⟨ω + (k : Ordinal.{u}), (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr (by omega))⟩ =
      ⟨ω + (k : Ordinal.{u}), (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr (by omega))⟩ := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro k hk _
      let x : Iio (ω + (N : Ordinal.{u})) :=
        ⟨ω + (k : Ordinal.{u}), (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr (by omega))⟩
      have hge : x ≤ σ x := strictMono_id_le_iio hσ x
      have hlt_top : (σ x : Ordinal.{u}) < ω + ((k + 1 : ℕ) : Ordinal.{u}) := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · have : k + 1 = N := by omega
          rw [this]
          exact (σ x).2
        · let y : Iio (ω + (N : Ordinal.{u})) :=
            ⟨ω + ((k + 1 : ℕ) : Ordinal.{u}), (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr (by omega))⟩
          have hxy : x < y := (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))
          have hsy : σ y = y := ih (k + 1) (by omega) hd
          have hlt := hσ hxy
          rw [hsy] at hlt
          exact hlt
      apply Subtype.ext
      have hge' : ω + (k : Ordinal.{u}) ≤ (σ x : Ordinal.{u}) := hge
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Order.lt_add_one_iff] at hlt_top
      exact le_antisymm hlt_top hge'
  intro k hk
  exact hstep (N - k) k (by omega) (by omega)

/-- Below `ω * 2`, every strictly increasing map on `Iio (ω + N)` maps finite ordinals to finite ordinals. -/
private theorem strictMono_lt_omega {N : ℕ} {σ : Iio (ω + (N : Ordinal.{u})) → Iio (ω + (N : Ordinal.{u}))}
    (hσ : StrictMono σ) (x : Iio (ω + (N : Ordinal.{u}))) (hx : (x : Ordinal.{u}) < ω) :
    (σ x : Ordinal.{u}) < ω := by
  by_contra hc
  have hge : ω ≤ (σ x : Ordinal.{u}) := not_lt.mp hc
  obtain ⟨n, hn⟩ := lt_omega0.mp hx
  have hgrow : ∀ t : ℕ, ω + (t : Ordinal.{u}) ≤
      (σ ⟨((n + t : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ : Ordinal.{u}) := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      have hx_eq : x = ⟨(n : Ordinal.{u}), (natCast_lt_omega0 n).trans_le le_self_add⟩ := Subtype.ext hn
      rwa [← hx_eq]
    | succ t ih =>
      have hlt : (⟨((n + t : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ : Iio (ω + (N : Ordinal.{u}))) <
          ⟨((n + (t + 1) : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ :=
        Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr (by omega))
      have hs : (σ ⟨((n + t : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ : Ordinal.{u}) <
          (σ ⟨((n + (t + 1) : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ : Ordinal.{u}) :=
        hσ hlt
      have hlt2 : ω + (t : Ordinal.{u}) <
          (σ ⟨((n + (t + 1) : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ : Ordinal.{u}) :=
        lt_of_le_of_lt ih hs
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact Order.add_one_le_of_lt hlt2
  have hN := hgrow N
  have hltN : (σ ⟨((n + N : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ : Ordinal.{u}) < ω + (N : Ordinal.{u}) :=
    (σ _).2
  exact not_lt_of_ge hN hltN

/-- Helper: a copy `X` at places `pl e` gives `Gaps.2.2` automatically. -/
private theorem gaps_all_of_pl_ext {α : Ordinal.{u}} {Q : Data} {e : List ℕ}
    {X : Fin Q.1 → Iio α} (hX : StrictMono X) (hE : Ext (rel Q) X)
    (hpl : ∀ i : Fin Q.1, (X i : Ordinal.{u}) = pl.{u} e i) :
    MainMeasMov.All Q fun p q => p.1 < Q.1 → p.2 < Q.1 → q.1 < Q.1 → q.2 < Q.1 →
      p.1 ≤ p.2 ∧ (p.1 ≤ q.1 → MainMeasBoth.leB (e.take p.2 ++ MainMeasBoth.seg e p.1 q.1) (e.take q.2) = true) := by
  intro l hl p hp q hq hp1 hp2 hq1 hq2
  obtain ⟨h1, _, h3⟩ := (ext_iff hX).mp hE ⟨l, hl⟩ ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ hp
  refine ⟨h1, fun c => (MainMeasBoth.leB_iff cast_strict.{u} _ _).mpr ?_⟩
  rw [sm_app, ← MainMeasBoth.plc_sub Nat.cast e c]
  have hstep := h3 ⟨q.1, hq1⟩ ⟨q.2, hq2⟩ hq (Fin.mk_le_mk.mpr c)
  rwa [hpl ⟨p.1, hp1⟩, hpl ⟨p.2, hp2⟩, hpl ⟨q.1, hq1⟩, hpl ⟨q.2, hq2⟩] at hstep

/-- Helper: `pl` of all-zero list is the natural cast. -/
private theorem pl_replicate_zero (M i : ℕ) (hi : i ≤ M) :
    pl.{u} (List.replicate M 0) i = (i : Ordinal.{u}) := by
  induction i with
  | zero => simp [pl, plc, sm]
  | succ i ih =>
    simp only [pl] at ih ⊢
    rw [plc_succ _ _ (by simp; omega), ih (by omega)]
    have h0 : (List.replicate M 0).getD i 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    rw [h0, Nat.cast_zero, opow_zero, Nat.cast_add, Nat.cast_one]

/-- Helper: `pl` of `replicate M 0 ++ [1] ++ replicate K 0`. -/
private theorem pl_one_jump (M K : ℕ) :
    let e := List.replicate M 0 ++ [1] ++ List.replicate K 0
    (∀ i ≤ M, pl.{u} e i = (i : Ordinal.{u})) ∧
    (∀ k ≤ K, pl.{u} e (M + 1 + k) = ω + (k : Ordinal.{u})) := by
  intro e
  have hlen : e.length = M + 1 + K := by simp [e]; omega
  have hleM : ∀ i ≤ M, pl.{u} e i = (i : Ordinal.{u}) := by
    intro i hi
    induction i with
    | zero => simp [pl, plc, sm]
    | succ i ih =>
      simp only [pl] at ih ⊢
      rw [plc_succ _ _ (by omega), ih (by omega)]
      have h0 : e.getD i 0 = 0 := by
        have h1 : i < (List.replicate M 0).length := by simp; omega
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp only [e, List.append_assoc, List.getElem_append_left h1, List.getElem_replicate]
      rw [h0, Nat.cast_zero, opow_zero, Nat.cast_add, Nat.cast_one]
  refine ⟨hleM, fun k hk => ?_⟩
  induction k with
  | zero =>
    simp only [pl] at hleM ⊢
    rw [Nat.add_zero, plc_succ _ _ (by omega), hleM M le_rfl]
    have h1 : e.getD M 0 = 1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [e, List.append_assoc]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [h1, Nat.cast_one, opow_one, ord_absorb_omega (natCast_lt_omega0 M) le_rfl, Nat.cast_zero, add_zero]
  | succ k ih =>
    simp only [pl] at ih ⊢
    rw [show M + 1 + (k + 1) = (M + 1 + k) + 1 by omega, plc_succ _ _ (by omega), ih (by omega)]
    have h0 : e.getD (M + 1 + k) 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [e]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [h0, Nat.cast_zero, opow_zero, Nat.cast_add, Nat.cast_one, add_assoc]

/-- **Sharp positive half (`α < ω * 2`)**: along every index order `α < ω * 2`, every copy of a
    pattern `D` lies in a copy of a closed pattern `Q` containing `D` with **zero new movers**
    (`Q.2.length = D.2.length`). -/
theorem fill_no_new_movers_lt_omega_mul_two {α : Ordinal.{u}} (hα : α < ω * 2) {D : Data}
    {ρ : Fin D.1 → Iio α} (hρ : StrictMono ρ) (hE : Ext (rel D) ρ) :
    ∃ (Q : Data) (P : Fin D.1 → Fin Q.1) (X : Fin Q.1 → Iio α),
      Closed Q ∧ Q.2.length = D.2.length ∧ Contains D Q P ∧ StrictMono X ∧ Ext (rel Q) X ∧ X ∘ P = ρ := by
  classical
  rcases Nat.eq_zero_or_pos D.1 with h0 | hpos
  · -- Empty seed set: D itself is closed with e = []
    have g : Gaps D [] := ⟨by simp; omega, fun i hi => by omega, fun _ _ _ _ _ _ hp1 => by omega⟩
    exact ⟨D, id, ρ, g.closed, rfl, ⟨strictMono_id, fun l hl => ⟨l, hl, fun _ _ h => h⟩⟩, hρ, hE, rfl⟩
  · -- Nonempty seed set: split on whether all seeds are < ω
    by_cases hall : ∀ i : Fin D.1, (ρ i : Ordinal.{u}) < ω
    · -- Case 1: all seeds are finite natural numbers
      choose fn hfn using fun i : Fin D.1 => lt_omega0.mp (hall i)
      let last : Fin D.1 := ⟨D.1 - 1, by omega⟩
      let M : ℕ := fn last
      let e : List ℕ := List.replicate M 0
      let Pfun : ℕ → ℕ := fun k => if hk : k < D.1 then fn ⟨k, hk⟩ else 0
      let Q : Data := (M + 1, MainMeasBoth.old D Pfun)
      have hfn_le : ∀ i : Fin D.1, fn i ≤ M := fun i => by
        have hle : (ρ i : Ordinal.{u}) ≤ (ρ last : Ordinal.{u}) :=
          hρ.monotone (Fin.mk_le_mk.mpr (by omega))
        rw [hfn i, hfn last] at hle
        exact Nat.cast_le.mp hle
      have hM_lt : (M : Ordinal.{u}) < α := by rw [← hfn last]; exact (ρ last).2
      let P : Fin D.1 → Fin Q.1 := fun i => ⟨fn i, by dsimp [Q]; have := hfn_le i; omega⟩
      let X : Fin Q.1 → Iio α := fun i =>
        ⟨pl.{u} e i.val, by
          have hiM : i.val ≤ M := Nat.le_of_lt_succ i.2
          rw [pl_replicate_zero M i.val hiM]
          exact lt_of_le_of_lt (Nat.cast_le.mpr hiM) hM_lt⟩
      have hX_st : StrictMono X := fun i j hij => by
        show pl.{u} e i.val < pl.{u} e j.val
        have hjM : j.val ≤ M := Nat.le_of_lt_succ j.2
        exact plc_lt _ e hij (by simp [e]; omega)
      have hXP : X ∘ P = ρ := funext fun i => Subtype.ext (by
        change pl.{u} e (fn i) = (ρ i : Ordinal.{u})
        rw [pl_replicate_zero M (fn i) (hfn_le i), hfn i])
      have hP_st : StrictMono P := fun i j hij => by
        have hlt : (ρ i : Ordinal.{u}) < (ρ j : Ordinal.{u}) := hρ hij
        rw [hfn i, hfn j] at hlt
        exact Fin.mk_lt_mk.mpr (Nat.cast_lt.mp hlt)
      have hEQ : Ext (rel Q) X := by
        rintro ⟨l, hl⟩
        obtain ⟨l', hl', H⟩ := MainMeasBoth.mem_old hl
        obtain ⟨σ, hσ, hσp⟩ := hE ⟨l', hl'⟩
        refine ⟨σ, hσ, fun a b hab => ?_⟩
        obtain ⟨i, j, hij, heq⟩ := H (a.val, b.val) hab
        have ha : a = P i := Fin.ext (by
          have := congrArg Prod.fst heq
          dsimp [Pfun, P] at this ⊢
          simp only [i.2, ↓reduceIte] at this
          exact this)
        have hb : b = P j := Fin.ext (by
          have := congrArg Prod.snd heq
          dsimp [Pfun, P] at this ⊢
          simp only [j.2, ↓reduceIte] at this
          exact this)
        rw [ha, hb]
        change σ ((X ∘ P) i) = (X ∘ P) j
        rw [hXP]
        exact hσp i j hij
      have hG : Gaps Q e := by
        refine ⟨by simp [Q, e], fun i hi => .inl ?_, gaps_all_of_pl_ext hX_st hEQ (fun _ => rfl)⟩
        rw [List.getD_eq_getElem _ _ (by simp [Q, e] at hi ⊢; omega), List.getElem_replicate]
      have hC : Contains D Q P := by
        refine ⟨hP_st, fun l hl => ⟨(l.filter fun p => decide (p.1 < D.1 ∧ p.2 < D.1)).map fun p => (Pfun p.1, Pfun p.2),
          List.mem_map_of_mem hl, fun i j hij => ?_⟩⟩
        refine List.mem_map.mpr ⟨(i.val, j.val), List.mem_filter.mpr ⟨hij, by simp [i.2, j.2]⟩, ?_⟩
        simp [Pfun, P, i.2, j.2]
      exact ⟨Q, P, X, hG.closed, by simp [Q, MainMeasBoth.old], hC, hX_st, hEQ, hXP⟩
    · -- Case 2: some seed is ≥ ω, so ω < α < ω * 2, hence α = ω + N
      push Not at hall
      obtain ⟨iω, hiω⟩ := hall
      have hω_lt : ω < α := lt_of_le_of_lt hiω (ρ iω).2
      have hsub_lt : α - ω < ω := by
        by_contra hc
        have hge : ω ≤ α - ω := not_lt.mp hc
        have hle : ω + ω ≤ α := by
          calc ω + ω ≤ ω + (α - ω) := (add_le_add_iff_left ω).mpr hge
            _ = α := Ordinal.add_sub_cancel_of_le hω_lt.le
        rw [← ord_mul_two] at hle
        exact not_lt_of_ge hle hα
      obtain ⟨N, hN⟩ := lt_omega0.mp hsub_lt
      have hα_eq : α = ω + (N : Ordinal.{u}) := by
        rw [← hN, Ordinal.add_sub_cancel_of_le hω_lt.le]
      -- Subcase 2a vs 2b: does any mover strictly move some seed?
      by_cases hmove : ∃ l ∈ D.2, ∃ a b : Fin D.1, (a.val, b.val) ∈ l ∧ a < b
      · -- Subcase 2b: some l₀ ∈ D.2 strictly moves a₀ < b₀
        obtain ⟨l₀, hl₀, a₀, b₀, hab₀, hlt₀⟩ := hmove
        subst hα_eq
        obtain ⟨σ₀, hσ₀, hσ₀p⟩ := hE ⟨l₀, hl₀⟩
        have ha₀_lt_ω : (ρ a₀ : Ordinal.{u}) < ω := by
          by_contra hc
          have hge := not_lt.mp hc
          have hsub : (ρ a₀ : Ordinal.{u}) - ω < (N : Ordinal.{u}) := by
            have := (ρ a₀).2
            rw [← Ordinal.add_sub_cancel_of_le hge] at this
            exact (add_lt_add_iff_left ω).mp this
          obtain ⟨k, hk⟩ := lt_omega0.mp (lt_of_lt_of_le hsub (natCast_lt_omega0 N).le)
          have hkN : k < N := Nat.cast_lt.mp (by rwa [← hk])
          have hρ_eq : ρ a₀ = ⟨ω + (k : Ordinal.{u}), (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr hkN)⟩ :=
            Subtype.ext (by
              change (ρ a₀ : Ordinal.{u}) = ω + (k : Ordinal.{u})
              rw [← hk, Ordinal.add_sub_cancel_of_le hge])
          have hfix : σ₀ (ρ a₀) = ρ a₀ := by rw [hρ_eq]; exact strictMono_fix_ge_omega hσ₀ k hkN
          have heq := hfix.symm.trans (hσ₀p a₀ b₀ hab₀)
          exact (hρ hlt₀).ne heq
        obtain ⟨n₀, hn₀⟩ := lt_omega0.mp ha₀_lt_ω
        -- σ₀(n) > n for all n ≥ n₀
        have hσ₀_gt : ∀ n : ℕ, n₀ ≤ n →
            ((n : Ordinal.{u}) < (σ₀ ⟨(n : Ordinal.{u}), (natCast_lt_omega0 n).trans_le le_self_add⟩ : Ordinal.{u})) := by
          intro n hn
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          induction d with
          | zero =>
            simp only [Nat.add_zero]
            have ha₀_eq : ρ a₀ = ⟨(n₀ : Ordinal.{u}), (natCast_lt_omega0 n₀).trans_le le_self_add⟩ := Subtype.ext hn₀
            rw [← ha₀_eq, hσ₀p a₀ b₀ hab₀, ← hn₀]
            exact hρ hlt₀
          | succ d ih =>
            have hlt_ord : (⟨((n₀ + d : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ : Iio (ω + (N : Ordinal.{u}))) <
                ⟨((n₀ + (d + 1) : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ :=
              Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr (by omega))
            have hs : (σ₀ ⟨((n₀ + d : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ : Ordinal.{u}) <
                (σ₀ ⟨((n₀ + (d + 1) : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ : Ordinal.{u}) :=
              hσ₀ hlt_ord
            have hstep : ((n₀ + d : ℕ) : Ordinal.{u}) + 1 ≤
                (σ₀ ⟨((n₀ + d : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le le_self_add⟩ : Ordinal.{u}) :=
              Order.add_one_le_of_lt (ih (by omega))
            exact lt_of_le_of_lt (by simpa [Nat.cast_add, add_assoc] using hstep) hs
        -- Extract finite/infinite coordinates of each ρ i
        let finVal (i : Fin D.1) : ℕ := if h : (ρ i : Ordinal.{u}) < ω then (lt_omega0.mp h).choose else 0
        let infVal (i : Fin D.1) : ℕ :=
          if h : ω ≤ (ρ i : Ordinal.{u}) then
            (lt_omega0.mp (lt_of_lt_of_le (by
              have := (ρ i).2
              rw [← Ordinal.add_sub_cancel_of_le h] at this
              exact (add_lt_add_iff_left ω).mp this) (natCast_lt_omega0 N).le)).choose
          else 0
        have hfinVal : ∀ i : Fin D.1, (ρ i : Ordinal.{u}) < ω → (ρ i : Ordinal.{u}) = (finVal i : Ordinal.{u}) := by
          intro i hi; simp only [finVal, dif_pos hi]; exact (lt_omega0.mp hi).choose_spec
        have hinfVal : ∀ i : Fin D.1, ω ≤ (ρ i : Ordinal.{u}) →
            infVal i < N ∧ (ρ i : Ordinal.{u}) = ω + (infVal i : Ordinal.{u}) := by
          intro i hi
          have hsub : (ρ i : Ordinal.{u}) - ω < (N : Ordinal.{u}) := by
            have := (ρ i).2
            rw [← Ordinal.add_sub_cancel_of_le hi] at this
            exact (add_lt_add_iff_left ω).mp this
          have hk := (lt_omega0.mp (lt_of_lt_of_le hsub (natCast_lt_omega0 N).le)).choose_spec
          simp only [infVal, dif_pos hi]
          exact ⟨Nat.cast_lt.mp (by rwa [← hk]), by rw [← hk, Ordinal.add_sub_cancel_of_le hi]⟩
        -- Choose M₀ ≥ max(n₀, all finVal i), M = σ₀(M₀) > M₀, and K = max(all infVal i) < N
        let M₀ : ℕ := Finset.univ.sup finVal ⊔ n₀
        have hM₀_ge_n₀ : n₀ ≤ M₀ := le_sup_right
        have hM₀_ge_fin : ∀ i : Fin D.1, finVal i ≤ M₀ := fun i =>
          le_trans (Finset.le_sup (f := finVal) (Finset.mem_univ i)) le_sup_left
        have hσ₀M₀_lt : (σ₀ ⟨(M₀ : Ordinal.{u}), (natCast_lt_omega0 M₀).trans_le le_self_add⟩ : Ordinal.{u}) < ω :=
          strictMono_lt_omega hσ₀ _ (natCast_lt_omega0 M₀)
        obtain ⟨M, hM⟩ := lt_omega0.mp hσ₀M₀_lt
        have hM₀_lt_M : M₀ < M := by
          have := hσ₀_gt M₀ hM₀_ge_n₀
          rw [hM] at this
          exact Nat.cast_lt.mp this
        let K : ℕ := Finset.univ.sup infVal
        have hK_ge : ∀ i : Fin D.1, infVal i ≤ K := fun i =>
          Finset.le_sup (f := infVal) (Finset.mem_univ i)
        have hK_lt_N : K < N := by
          have hN_pos : 0 < N := by
            have := (hinfVal iω hiω).1; omega
          have : Finset.univ.sup infVal < N := by
            rw [Finset.sup_lt_iff hN_pos]
            intro i _
            by_cases hi : ω ≤ (ρ i : Ordinal.{u})
            · exact (hinfVal i hi).1
            · simp only [infVal, dif_neg hi]; exact hN_pos
          exact this
        -- Define grid e = replicate M 0 ++ [1] ++ replicate K 0
        let e : List ℕ := List.replicate M 0 ++ [1] ++ List.replicate K 0
        have he_len : e.length = M + 1 + K := by simp [e]; omega
        let Pfun (j : ℕ) : ℕ :=
          if hj : j < D.1 then
            if (ρ ⟨j, hj⟩ : Ordinal.{u}) < ω then finVal ⟨j, hj⟩ else M + 1 + infVal ⟨j, hj⟩
          else 0
        let oldL (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
          (l.filter fun p => decide (p.1 < D.1 ∧ p.2 < D.1)).map fun p => (Pfun p.1, Pfun p.2)
        let Q : Data :=
          (M + 2 + K, D.2.map fun l => if l = l₀ then oldL l ++ [(M₀, M), (M + 1, M + 1)] else oldL l)
        have hP_lt : ∀ i : Fin D.1, Pfun i.val < Q.1 := by
          intro i
          simp only [Pfun, dif_pos i.2, Q, Fin.eta]
          split_ifs with hi
          · have := hM₀_ge_fin i; omega
          · have := hK_ge i; omega
        let P : Fin D.1 → Fin Q.1 := fun i => ⟨Pfun i.val, hP_lt i⟩
        have hpl_e := pl_one_jump.{u} M K
        have hpl_lt_top : ∀ j : Fin Q.1, pl.{u} e j.val < ω + (N : Ordinal.{u}) := by
          intro j
          have hjQ : j.val < M + 2 + K := j.2
          by_cases hj : j.val ≤ M
          · rw [hpl_e.1 j.val hj]; exact (natCast_lt_omega0 j.val).trans_le le_self_add
          · have hsub : j.val - (M + 1) ≤ K := by omega
            have hj_eq : j.val = M + 1 + (j.val - (M + 1)) := by omega
            rw [hj_eq, hpl_e.2 _ hsub]
            exact (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr (by omega))
        let X : Fin Q.1 → Iio (ω + (N : Ordinal.{u})) := fun j => ⟨pl.{u} e j.val, hpl_lt_top j⟩
        have hX_st : StrictMono X := fun i j hij => by
          show pl.{u} e i.val < pl.{u} e j.val
          have hjQ : j.val < M + 2 + K := j.2
          exact plc_lt _ e hij (by omega)
        have hXP : X ∘ P = ρ := funext fun i => Subtype.ext (by
          change pl.{u} e (Pfun i.val) = (ρ i : Ordinal.{u})
          simp only [Pfun, dif_pos i.2, Fin.eta]
          split_ifs with hi
          · rw [hpl_e.1 _ (le_trans (hM₀_ge_fin i) hM₀_lt_M.le), ← hfinVal i hi]
          · rw [hpl_e.2 _ (hK_ge i), ← (hinfVal i (not_lt.mp hi)).2])
        have hP_st : StrictMono P := fun i j hij => by
          have hlt : X (P i) < X (P j) := by
            change (X ∘ P) i < (X ∘ P) j
            rw [hXP]; exact hρ hij
          exact hX_st.lt_iff_lt.mp hlt
        have hEQ : Ext (rel Q) X := by
          rintro ⟨l', hl'⟩
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
          have hold_ok : ∀ (σ : Iio (ω + (N : Ordinal.{u})) → Iio (ω + (N : Ordinal.{u}))),
              (∀ i j : Fin D.1, (i.val, j.val) ∈ l → σ (ρ i) = ρ j) →
              ∀ a b : Fin Q.1, (a.val, b.val) ∈ oldL l → σ (X a) = X b := by
            intro σ hσl a b hab
            obtain ⟨q, hq, heq⟩ := List.mem_map.mp hab
            obtain ⟨hql, hqb⟩ := List.mem_filter.mp hq
            have hqb := of_decide_eq_true hqb
            let i : Fin D.1 := ⟨q.1, hqb.1⟩
            let j : Fin D.1 := ⟨q.2, hqb.2⟩
            have ha : a = P i := Fin.ext (congrArg Prod.fst heq).symm
            have hb : b = P j := Fin.ext (congrArg Prod.snd heq).symm
            rw [ha, hb]
            change σ ((X ∘ P) i) = (X ∘ P) j
            rw [hXP]
            exact hσl i j hql
          split_ifs with hll
          · subst hll
            refine ⟨σ₀, hσ₀, fun a b hab => ?_⟩
            rcases List.mem_append.mp hab with hab | hab
            · exact hold_ok σ₀ hσ₀p a b hab
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
              rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · apply Subtype.ext
                have hXa : X a = ⟨(M₀ : Ordinal.{u}), (natCast_lt_omega0 M₀).trans_le le_self_add⟩ :=
                  Subtype.ext (by change pl.{u} e a.val = _; rw [ha, hpl_e.1 M₀ hM₀_lt_M.le])
                have hXb : (X b : Ordinal.{u}) = (M : Ordinal.{u}) := by
                  change pl.{u} e b.val = _; rw [hb, hpl_e.1 M le_rfl]
                rw [hXa, hXb, hM]
              · have hN_pos : 0 < N := by have := (hinfVal iω hiω).1; omega
                have hXa : X a = ⟨ω + ((0 : ℕ) : Ordinal.{u}), (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr hN_pos)⟩ :=
                  Subtype.ext (by
                    change pl.{u} e a.val = ω + ((0 : ℕ) : Ordinal.{u})
                    rw [ha, show M + 1 = M + 1 + 0 by omega, hpl_e.2 0 (Nat.zero_le K)])
                have hXb : X b = X a := by
                  apply Subtype.ext; change pl.{u} e b.val = pl.{u} e a.val; rw [ha, hb]
                rw [hXb, hXa]
                exact strictMono_fix_ge_omega hσ₀ 0 hN_pos
          · obtain ⟨σ, hσ, hσp⟩ := hE ⟨l, hl⟩
            exact ⟨σ, hσ, hold_ok σ hσp⟩
        have hG : Gaps Q e := by
          refine ⟨by simp [Q, e]; omega, fun i hi => ?_, gaps_all_of_pl_ext hX_st hEQ (fun _ => rfl)⟩
          have hi' : i < M + 1 + K := by simp [Q] at hi; omega
          by_cases hiM : i = M
          · right
            rw [hiM]
            have heM : e.getD M 0 = 1 := by
              rw [List.getD_eq_getElem _ _ (by omega)]
              simp only [e, List.append_assoc]
              rw [List.getElem_append_right (by simp)]
              simp
            have heM₀ : e.getD M₀ 0 = 0 := by
              rw [List.getD_eq_getElem _ _ (by omega)]
              have h1 : M₀ < (List.replicate M 0).length := by simp; omega
              simp only [e, List.append_assoc, List.getElem_append_left h1, List.getElem_replicate]
            refine ⟨oldL l₀ ++ [(M₀, M), (M + 1, M + 1)], ?_, ?_, M₀, hM₀_lt_M, ?_, M₀, hM₀_lt_M, le_rfl, ?_⟩
            · exact List.mem_map.mpr ⟨l₀, hl₀, by simp⟩
            · exact List.mem_append_right _ (by simp)
            · rw [heM, heM₀]
            · exact List.mem_append_right _ (by simp)
          · left
            rw [List.getD_eq_getElem _ _ (by omega)]
            by_cases hlt : i < M
            · have h1 : i < (List.replicate M 0).length := by simp; omega
              simp only [e, List.append_assoc, List.getElem_append_left h1, List.getElem_replicate]
            · simp only [e]
              rw [List.getElem_append_right (by simp; omega)]
              simp
        have hC : Contains D Q P := by
          refine ⟨hP_st, fun l hl => ⟨if l = l₀ then oldL l ++ [(M₀, M), (M + 1, M + 1)] else oldL l,
            List.mem_map_of_mem hl, fun i j hij => ?_⟩⟩
          have hmem : ((P i).val, (P j).val) ∈ oldL l :=
            List.mem_map.mpr ⟨(i.val, j.val), List.mem_filter.mpr ⟨hij, by simp [i.2, j.2]⟩, rfl⟩
          split_ifs
          · exact List.mem_append_left _ hmem
          · exact hmem
        exact ⟨Q, P, X, hG.closed, by simp [Q], hC, hX_st, hEQ, hXP⟩
      · -- Subcase 2a: no mover strictly moves any seed; D itself is already closed with e = replicate (D.1 - 1) 0
        push Not at hmove
        let e : List ℕ := List.replicate (D.1 - 1) 0
        have hG : Gaps D e := by
          refine ⟨by simp [e], fun i hi => .inl ?_, fun l hl p hp q hq hp1 hp2 hq1 hq2 => ?_⟩
          · rw [List.getD_eq_getElem _ _ (by simp [e]; omega), List.getElem_replicate]
          · obtain ⟨hp_le, -, -⟩ := (ext_iff hρ).mp hE ⟨l, hl⟩ ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ hp
            obtain ⟨hq_le, -, -⟩ := (ext_iff hρ).mp hE ⟨l, hl⟩ ⟨q.1, hq1⟩ ⟨q.2, hq2⟩ hq
            have hp_eq : p.1 = p.2 := le_antisymm hp_le (hmove l hl ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ hp)
            have hq_eq : q.1 = q.2 := le_antisymm hq_le (hmove l hl ⟨q.1, hq1⟩ ⟨q.2, hq2⟩ hq)
            refine ⟨hp_le, fun c => (MainMeasBoth.leB_iff cast_strict.{0} _ _).mpr ?_⟩
            rw [sm_app, ← MainMeasBoth.plc_sub Nat.cast e c]
            change pl.{0} e p.2 + (pl.{0} e q.1 - pl.{0} e p.1) ≤ pl.{0} e q.2
            rw [← hp_eq, ← hq_eq, Ordinal.add_sub_cancel_of_le (plc_mono _ e c)]
        exact ⟨D, id, ρ, hG.closed, rfl, ⟨strictMono_id, fun l hl => ⟨l, hl, fun _ _ h => h⟩⟩, hρ, hE, rfl⟩

/-! ### Part 5: Uniform `+3` new-mover closure along every index order -/

private theorem ord_sub_antitone {a a' β : Ordinal.{u}} (h : a ≤ a') (h' : a' ≤ β) :
    β - a' ≤ β - a := by
  rw [← add_le_add_iff_left a, Ordinal.add_sub_cancel_of_le (h.trans h')]
  exact (add_le_add h le_rfl).trans_eq (Ordinal.add_sub_cancel_of_le h')

/-- Witness mover for all non-zero stair steps with index `t ≡ r (mod 3)`. -/
def witMod (e : List ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  ((List.range e.length).filter fun t => decide (e.getD t 0 ≠ 0 ∧ t % 3 = r)).flatMap fun t =>
    [(t - 1, t), (t + 1, t + 1)]

/-- Three witness movers covering all non-zero stair steps of `e`. -/
def wit3 (e : List ℕ) : List (List (ℕ × ℕ)) :=
  [witMod e 0, witMod e 1, witMod e 2]

/-- Filled pattern using at most `3` new movers. -/
def filled3 (D : Data) (P : ℕ → ℕ) (e : List ℕ) : Data :=
  (e.length + 1, MainMeasBoth.old D P ++ wit3 e)

theorem mem_witMod {e : List ℕ} {r : ℕ} {p : ℕ × ℕ} :
    p ∈ witMod e r ↔ ∃ t < e.length, e.getD t 0 ≠ 0 ∧ t % 3 = r ∧ (p = (t - 1, t) ∨ p = (t + 1, t + 1)) := by
  simp only [witMod, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨t, ⟨h1, h2, h3⟩, h4⟩; exact ⟨t, h1, h2, h3, h4⟩
  · rintro ⟨t, h1, h2, h3, h4⟩; exact ⟨t, ⟨h1, h2, h3⟩, h4⟩

section
variable {α : Ordinal.{u}} {D : Data} {ρ : Fin D.1 → Iio α} (hρ : StrictMono ρ) (E : Ext (rel D) ρ)
  {P : ℕ → ℕ} {e : List ℕ} (S : Stair e) {h : ℕ → Ordinal.{u}} (hh : StrictMono h)
  (hP : ∀ i : Fin D.1, P i ≤ e.length ∧ plc h e (P i) = ρ i) (lt : plc h e e.length < α)
include hρ E S hh hP lt

/-- All movers of `filled3 D P e` satisfy the extension inequalities. -/
theorem filled3_pairs : ∀ l ∈ (filled3 D P e).2, ∀ p ∈ l, ∀ q ∈ l, p.1 ≤ p.2 ∧ p.2 ≤ e.length ∧
    (p.1 ≤ q.1 → plc h e p.2 + (plc h e q.1 - plc h e p.1) ≤ plc h e q.2) ∧ plc h e p.2 + (α - plc h e p.1) ≤ α := by
  intro l hl p hp q hq
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨l', hl', H⟩ := MainMeasBoth.mem_old hl
    obtain ⟨a, b, g, rfl⟩ := H p hp
    obtain ⟨a', b', g', rfl⟩ := H q hq
    obtain ⟨h1, h2, h3⟩ := (ext_iff hρ).mp E ⟨l', hl'⟩ a b g
    refine ⟨(MainMeasBoth.place_le hρ hP a b).mpr h1, (hP b).1, fun c => ?_, ?_⟩
    · have := h3 a' b' g' ((MainMeasBoth.place_le hρ hP a a').mp c)
      rwa [(hP a).2, (hP b).2, (hP a').2, (hP b').2]
    · rwa [(hP a).2, (hP b).2]
  · simp only [wit3, List.mem_cons, List.not_mem_nil, or_false] at hl
    have hmem : ∃ r, l = witMod e r := by
      rcases hl with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    obtain ⟨r, rfl⟩ := hmem
    obtain ⟨t1, ht1, ne1, hr1, hp1⟩ := mem_witMod.mp hp
    obtain ⟨t2, ht2, ne2, hr2, hq2⟩ := mem_witMod.mp hq
    have ht1_pos : 0 < t1 := by rcases S t1 ht1 with z | ⟨p0, _⟩; exact absurd z ne1; exact p0
    have ht2_pos : 0 < t2 := by rcases S t2 ht2 with z | ⟨p0, _⟩; exact absurd z ne2; exact p0
    have fix1 (β : Ordinal.{u}) (hβ : plc h e (t1 + 1) ≤ β) :
        plc h e t1 + (β - plc h e (t1 - 1)) ≤ β := by
      have bt := (S.back ht1 _ le_rfl).1
      have st := S.place hh ht1 (e.getD t1 0 - 1) (by omega)
      have st' := S.place hh ht1 (e.getD t1 0) le_rfl
      rw [show t1 - e.getD t1 0 + (e.getD t1 0 - 1) + 1 = t1 by omega] at st
      rw [show t1 - e.getD t1 0 + e.getD t1 0 + 1 = t1 + 1 by omega] at st'
      have ab : ω ^ h (e.getD t1 0 - 1) < ω ^ h (e.getD t1 0) :=
        (opow_lt_opow_iff_right one_lt_omega0).mpr (hh (by omega))
      have le_b : plc h e (t1 - e.getD t1 0) ≤ β := (plc_mono h e (by omega)).trans hβ
      have le_prev : plc h e (t1 - 1) ≤ β := (plc_mono h e (by omega)).trans hβ
      have hsub : β - plc h e (t1 - 1) ≤ β - plc h e (t1 - e.getD t1 0) :=
        ord_sub_antitone (plc_mono h e (by omega)) le_prev
      have hfix_b : plc h e t1 + (β - plc h e (t1 - e.getD t1 0)) ≤ β := by
        rw [st, add_assoc, pw_absorb ab, Ordinal.add_sub_cancel_of_le le_b]
        rw [← add_le_add_iff_left (plc h e (t1 - e.getD t1 0)), Ordinal.add_sub_cancel_of_le le_b, ← st']
        exact hβ
      exact ((add_le_add_iff_left (plc h e t1)).mpr hsub).trans hfix_b
    have top1 : plc h e (t1 + 1) < α := (plc_mono h e ht1).trans_lt lt
    have hp_le : p.1 ≤ p.2 := by rcases hp1 with rfl | rfl <;> omega
    have hp_bound : p.2 ≤ e.length := by rcases hp1 with rfl | rfl <;> omega
    have hp_top : plc h e p.2 + (α - plc h e p.1) ≤ α := by
      rcases hp1 with rfl | rfl
      · exact fix1 α top1.le
      · exact (Ordinal.add_sub_cancel_of_le top1.le).le
    refine ⟨hp_le, hp_bound, fun c => ?_, hp_top⟩
    rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
    · have hgap : t1 + 1 ≤ q.1 := by rcases hq2 with rfl | rfl <;> omega
      have hq_le : q.1 ≤ q.2 := by rcases hq2 with rfl | rfl <;> omega
      have hle_q1 : plc h e (t1 + 1) ≤ plc h e q.1 := plc_mono h e hgap
      have hle_q2 : plc h e q.1 ≤ plc h e q.2 := plc_mono h e hq_le
      rcases hp1 with rfl | rfl
      · exact (fix1 (plc h e q.1) hle_q1).trans hle_q2
      · rw [Ordinal.add_sub_cancel_of_le hle_q1]; exact hle_q2
    · rcases hp1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · rw [Ordinal.sub_self, add_zero]
      · exact fix1 _ le_rfl
      · dsimp only at c; omega
      · rw [Ordinal.sub_self, add_zero]
    · have : q.1 < p.1 := by rcases hp1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;> omega
      omega

/-- `filled3 D P e` is closed. -/
theorem filled3_gaps : Gaps (filled3 D P e) e := by
  refine ⟨rfl, fun i hi => ?_, fun l hl p hp q hq _ _ _ _ => ?_⟩
  · have hi : i < e.length := hi
    rcases S i hi with z | ⟨p0, z⟩
    · exact .inl z
    · refine .inr ⟨witMod e (i % 3), List.mem_append_right _ ?_, ?_, i - 1, by omega, z, i - 1, by omega, le_rfl, ?_⟩
      · simp only [wit3, List.mem_cons, List.not_mem_nil, or_false]
        have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases this with h0 | h1 | h2
        · simp [h0]
        · simp [h1]
        · simp [h2]
      · exact mem_witMod.mpr ⟨i, hi, by omega, rfl, .inr rfl⟩
      · exact mem_witMod.mpr ⟨i, hi, by omega, rfl, .inl rfl⟩
  · obtain ⟨h1, _, h3, -⟩ := filled3_pairs hρ E S hh hP lt l hl p hp q hq
    refine ⟨h1, fun c => (MainMeasBoth.leB_iff hh _ _).mpr ?_⟩
    rw [sm_app, ← MainMeasBoth.plc_sub h e c]
    exact h3 c

/-- The places of `filled3 D P e` form a copy along `α`. -/
theorem filled3_copy : ∃ X : Fin (filled3 D P e).1 → Iio α,
    StrictMono X ∧ Ext (rel (filled3 D P e)) X ∧ ∀ i, (X i : Ordinal.{u}) = plc h e i := by
  have b (i : Fin (filled3 D P e).1) : plc h e i < α := (plc_mono h e (Nat.le_of_lt_succ i.2)).trans_lt lt
  have st : StrictMono fun i : Fin (filled3 D P e).1 => (⟨plc h e i, b i⟩ : Iio α) :=
    fun i j l => plc_lt h e l (Nat.le_of_lt_succ j.2)
  refine ⟨_, st, (ext_iff st).mpr fun a i j g => ?_, fun _ => rfl⟩
  obtain ⟨h1, -, -, h4⟩ := filled3_pairs hρ E S hh hP lt a.1 a.2 _ g _ g
  exact ⟨h1, h4, fun i' j' g' l => (filled3_pairs hρ E S hh hP lt a.1 a.2 _ g _ g').2.2.1 l⟩

end

/-- **Uniform `+3` new-mover closure (arbitrary `α`)**: every copy of a pattern `D` along any
    index order `α` lies in a copy of a closed pattern `Q` containing `D` with at most `3` new
    movers (`Q.2.length ≤ D.2.length + 3`). -/
theorem fill_three_new_movers {α : Ordinal.{u}} (D : Data) {ρ : Fin D.1 → Iio α}
    (hρ : StrictMono ρ) (E : Ext (rel D) ρ) :
    ∃ (Q : Data) (P : Fin D.1 → Fin Q.1) (X : Fin Q.1 → Iio α),
      Closed Q ∧ Q.2.length ≤ D.2.length + 3 ∧ Contains D Q P ∧ StrictMono X ∧ Ext (rel Q) X ∧ X ∘ P = ρ := by
  rcases D with ⟨_ | m, L⟩
  · have g : Gaps (0, L) [] := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    exact ⟨(0, L), id, ρ, g.closed, by omega, ⟨strictMono_id, fun l hl => ⟨l, hl, fun i => i.elim0⟩⟩, hρ, E, rfl⟩
  · obtain ⟨P, e, h, S, hh, hP, lt⟩ := exists_stair ρ hρ
    obtain ⟨X, h1, h2, h3⟩ := filled3_copy hρ E S hh hP lt
    refine ⟨filled3 (m + 1, L) P e, fun i => ⟨P i, Nat.lt_succ_of_le (hP i).1⟩, X,
      (filled3_gaps hρ E S hh hP lt).closed, by simp [filled3, MainMeasBoth.old, wit3],
      ⟨fun a b l => Fin.mk_lt_mk.mpr (lt_of_not_ge fun hba => not_lt_of_ge ((MainMeasBoth.place_le hρ hP b a).mp hba) l),
       fun l hl => ?_⟩,
      h1, h2, funext fun i => Subtype.ext ((h3 _).trans (hP i).2)⟩
    refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem hl), fun i j g =>
      List.mem_map.mpr ⟨(i.val, j.val), List.mem_filter.mpr ⟨g, decide_eq_true ⟨i.2, j.2⟩⟩, rfl⟩⟩

/-! ### Lifting mover-count bounds to `JPat` (`gen_in`) -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- Generic `gen_in` parameterized by a seed-pattern closure theorem preserving a mover-count bound `B`. -/
private theorem gen_in_of_fill {α : Ordinal.{w}} [Nonempty (Iio α)] {n : ℕ}
    (B : ℕ → ℕ → Prop)
    (hfill : ∀ (D : Data) (ρ : Fin D.1 → Iio α), StrictMono ρ → Ext (rel D) ρ →
      ∃ (Q : Data) (P : Fin D.1 → Fin Q.1) (X : Fin Q.1 → Iio α),
        Closed Q ∧ B D.2.length Q.2.length ∧ Contains D Q P ∧ StrictMono X ∧ Ext (rel Q) X ∧ X ∘ P = ρ)
    (P : JPat n) (x : Fin n → (MainMeasSum.plus r h).Iter (Iio α)) (hx : JCop r h P x) :
    ∃ (D : Data) (v : List (MainMeasSum.Tm (Fin D.1))) (N : ℕ) (e : Fin n → Fin (nms v).length)
      (y : Fin (nms v).length → (MainMeasSum.plus r h).Iter (Iio α)),
      Closed D ∧ B P.movs.length (gen r h D v N).movs.length ∧
      MainMeasExp.Pw N (v ++ sds D.1) ∧ P.In (gen r h D v N) e ∧ JCop r h (gen r h D v N) y ∧ y ∘ e = x := by
  classical
  obtain ⟨H, M⟩ := hx
  choose L hL using fun a => MainMeasSum.all_named r h (x a)
  choose! σ hσ Hσ using M
  obtain ⟨i0⟩ := ‹Nonempty (Iio α)›
  let F : Finset (Iio α) := insert i0 (Finset.univ.biUnion fun a => MainMeasSum.supp (L a))
  have hF {a : Fin n} {t : MainMeasCalc.Nm (Iio α)} (ht : t ∈ L a) {i} (hi : t.1 = some i) : i ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, MainMeasSum.over_supp _ ht i hi⟩)
  let S : Finset (Iio α) := F ∪ P.movs.toFinset.biUnion fun l => F.image (σ l)
  let ρ : Fin S.card → Iio α := S.orderEmbOfFin rfl
  have hρ : StrictMono ρ := (S.orderEmbOfFin rfl).strictMono
  have sur (x : Iio α) (hx : x ∈ S) : ∃ i, ρ i = x := by
    have : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  have sF (x : Iio α) (hx : x ∈ F) : ∃ i, ρ i = x := sur x (Finset.mem_union_left _ hx)
  have sI {l} (hl : l ∈ P.movs) (x : Iio α) (hx : x ∈ F) : ∃ i, ρ i = σ l x :=
    sur _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, List.mem_toFinset.mpr hl, Finset.mem_image_of_mem _ hx⟩))
  let mv (l : List (Fin n × Fin n × Bool)) : List (ℕ × ℕ) :=
    ((Finset.univ.filter fun q : Fin S.card × Fin S.card => σ l (ρ q.1) = ρ q.2).toList).map fun q => (q.1.val, q.2.val)
  have hmv (l) (i j : Fin S.card) : (i.val, j.val) ∈ mv l ↔ σ l (ρ i) = ρ j := by
    simp only [mv, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i', j'⟩, h, e1, e2⟩
      rwa [Fin.ext e1, Fin.ext e2] at h
    · exact fun h => ⟨(i, j), h, rfl, rfl⟩
  obtain ⟨Q, p, X, cQ, hB, c, h1, h2, h3⟩ := hfill (S.card, P.movs.map mv) ρ hρ (by
    rintro ⟨l', hl'⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    exact ⟨σ l, hσ l hl, fun i j g => (hmv l i j).mp g⟩)
  have ne : Nonempty (Fin S.card) := ⟨(sF i0 (Finset.mem_insert_self _ _)).choose⟩
  have : Nonempty (Iio α) := ⟨i0⟩
  choose! inv hinv using sF
  let nm (a : Fin n) : MainMeasSum.Tm (Fin Q.1) := (L a).map (MainMeasCalc.ren fun i => p (inv i))
  have back (a : Fin n) : (nm a).map (MainMeasCalc.ren X) = L a := by
    rw [ren_comp]
    conv_rhs => rw [← List.map_id (L a)]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨_ | i, l⟩ := t
    · rfl
    · have : X (p (inv i)) = i := (congrFun h3 (inv i)).trans (hinv i (hF ht rfl))
      exact congrArg (fun j => ((some j, l) : MainMeasCalc.Nm (Iio α))) this
  let v : List (MainMeasSum.Tm (Fin Q.1)) := List.ofFn nm
  obtain ⟨N1, hN1⟩ := MainMeasExp.exists_pw (v ++ sds Q.1)
  obtain ⟨N2, hN2⟩ := MainMeasExp.exists_bound P.facts
  let N := max N1 N2
  have hN : MainMeasExp.Pw N (v ++ sds Q.1) := Pw.up hN1 (le_max_left _ _)
  choose e he using fun a => mem_nms (v := v) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩) : nm a ∈ v ++ sds Q.1)
  have hy : JCop r h (gen r h Q v N) (ptr r h v X) := (gen_copy r h Q v hN _).mpr ⟨X, h1, h2, rfl⟩
  have ye : ptr r h v X ∘ e = x := funext fun a => by
    change MainMeasSum.pt r h ((nms v)[e a].map (MainMeasCalc.ren X)) = x a
    rw [he, back, hL]
  have hB' : B P.movs.length (gen r h Q v N).movs.length := by
    simpa [gen, List.length_map] using hB
  refine ⟨Q, v, N, e, _, cQ, hB', hN, ⟨fun f hf => ?_, fun l hl => ?_⟩, hy, ye⟩
  · have w : (f.1.map e).In (· < N) := MainMeasExp.in_map e (by
      have := hN2 f hf
      rcases hf' : f.1 with b | a | ⟨j, a, b⟩
      · trivial
      · trivial
      · rw [hf'] at this
        exact lt_of_lt_of_le this (le_max_right _ _))
    refine (MainMeasExp.mem_ty r h).mpr ⟨w, ?_⟩
    have a1 := (MainMeasExp.cop_ty r h r h _).mp hy.1 (f.1.map e) w
    rw [a1, MainMeasExp.fholds_map, ye]
    exact H f hf
  · obtain ⟨l', hl', K⟩ := c.2 (mv l) (List.mem_map_of_mem hl)
    refine ⟨_, List.mem_map_of_mem hl', fun q hq => mem_genM.mpr ?_⟩
    have im := fun i (hi : i ∈ F) => sI hl i hi
    choose! iv hiv using im
    let κ (k : Fin Q.1) : Fin Q.1 := if hk : ∃ i ∈ F, p (inv i) = k then p (iv hk.choose) else k
    have hκ (i : Iio α) (hi : i ∈ F) : κ (p (inv i)) = p (iv i) := by
      have hk : ∃ i' ∈ F, p (inv i') = p (inv i) := ⟨i, hi, rfl⟩
      simp only [κ, dif_pos hk]
      have e1 := c.1.injective hk.choose_spec.2
      have e2 : hk.choose = i := by rw [← hinv _ hk.choose_spec.1, e1, hinv i hi]
      rw [e2]
    dsimp only
    rw [he, he]
    refine ⟨κ, fun t ht k hk => ?_, ?_⟩
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hk
      have iF := hF ht' hi
      rw [hκ i iF]
      exact K _ _ ((hmv l _ _).mpr (by rw [hinv i iF, hiv i iF]))
    · rw [← MainMeasSum.pt_eq_iff r h, ← ren_eq r h h1, back, hL]
      have e1 : ((nm q.1).map (MainMeasCalc.ren κ)).map (MainMeasCalc.ren X) = (L q.1).map (MainMeasCalc.ren (σ l)) := by
        rw [ren_comp, ren_comp]
        refine ren_congr fun t ht i hi => ?_
        have iF := hF ht hi
        change X (κ (p (inv i))) = σ l i
        rw [hκ i iF, ← hiv i iF]
        exact congrFun h3 _
      rw [e1, ← MainMeasSum.ext_name r h (hσ l hl), hL]
      exact Hσ l hl q hq

/-- **`gen_in` with zero new movers below `ω * 2`**. -/
theorem gen_in_no_new_movers_lt_omega_mul_two {α : Ordinal.{w}} [Nonempty (Iio α)] (hα : α < ω * 2)
    {n : ℕ} (P : JPat n) (x : Fin n → (MainMeasSum.plus r h).Iter (Iio α)) (hx : JCop r h P x) :
    ∃ (D : Data) (v : List (MainMeasSum.Tm (Fin D.1))) (N : ℕ) (e : Fin n → Fin (nms v).length)
      (y : Fin (nms v).length → (MainMeasSum.plus r h).Iter (Iio α)),
      Closed D ∧ (gen r h D v N).movs.length = P.movs.length ∧
      MainMeasExp.Pw N (v ++ sds D.1) ∧ P.In (gen r h D v N) e ∧ JCop r h (gen r h D v N) y ∧ y ∘ e = x := by
  have := gen_in_of_fill r h (fun a b => b = a)
    (fun D _ hρ hE => fill_no_new_movers_lt_omega_mul_two hα hρ hE) P x hx
  exact this

/-- **`gen_in` with at most `3` new movers along every index order `α`**. -/
theorem gen_in_three_new_movers {α : Ordinal.{w}} [Nonempty (Iio α)]
    {n : ℕ} (P : JPat n) (x : Fin n → (MainMeasSum.plus r h).Iter (Iio α)) (hx : JCop r h P x) :
    ∃ (D : Data) (v : List (MainMeasSum.Tm (Fin D.1))) (N : ℕ) (e : Fin n → Fin (nms v).length)
      (y : Fin (nms v).length → (MainMeasSum.plus r h).Iter (Iio α)),
      Closed D ∧ (gen r h D v N).movs.length ≤ P.movs.length + 3 ∧
      MainMeasExp.Pw N (v ++ sds D.1) ∧ P.In (gen r h D v N) e ∧ JCop r h (gen r h D v N) y ∧ y ∘ e = x :=
  gen_in_of_fill r h (fun a b => b ≤ a + 3)
    (fun D _ hρ hE => fill_three_new_movers D hρ hE) P x hx

/-! ### Part 6: Lifting impossibility (`α ≥ ω * 2`) to `JPat` -/

/-- A 5-point `JPat` with `1` mover whose copy at `(0, 1, 2, ω, ω + 1)` forces at least `2` movers
    in every closed `gen r h Q v N` containing it along any `α ≥ ω * 2`. -/
def counterJPat : JPat 5 where
  facts := []
  movs := [[(0, 2, true), (3, 4, true)]]

noncomputable def counterJCopy {α : Ordinal.{w}} (hα : ω * 2 ≤ α) :
    Fin 5 → (MainMeasSum.plus r h).Iter (Iio α) :=
  fun i => (MainMeasSum.plus r h).seed (counterRho hα i)

theorem counterJCopy_jcop {α : Ordinal.{w}} (hα : ω * 2 ≤ α) :
    JCop r h counterJPat (counterJCopy r h hα) := by
  refine ⟨fun _ hf => absurd hf List.not_mem_nil, fun l hl => ?_⟩
  simp only [counterJPat, List.mem_singleton] at hl
  subst hl
  obtain ⟨σ, hσ, hσp⟩ := counterRho_ext hα ⟨[(0, 2), (3, 4)], by simp [counterD]⟩
  refine ⟨σ, hσ, fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · dsimp only [counterJCopy]
    rw [(MainMeasSum.plus r h).ext_seed]
    exact iff_of_true (congrArg _ (hσp ⟨0, by decide⟩ ⟨2, by decide⟩ (by simp [rel]))) rfl
  · dsimp only [counterJCopy]
    rw [(MainMeasSum.plus r h).ext_seed]
    exact iff_of_true (congrArg _ (hσp ⟨3, by decide⟩ ⟨4, by decide⟩ (by simp [rel]))) rfl

/-- **Impossibility at the `JPat` level (`α ≥ ω * 2`)**: every closed `gen r h Q v N` containing
    `counterJPat` with a copy extending `counterJCopy r h hα` must have at least `2` movers
    (strictly more than `counterJPat.movs.length = 1`). -/
theorem jpat_new_movers_unavoidable_ge_omega_mul_two {α : Ordinal.{w}} [Nonempty (Iio α)]
    (hα : ω * 2 ≤ α) (Q : Data) (v : List (MainMeasSum.Tm (Fin Q.1))) (N : ℕ)
    (e : Fin 5 → Fin (nms v).length) (y : Fin (nms v).length → (MainMeasSum.plus r h).Iter (Iio α))
    (hclosed : Closed Q) (hN : MainMeasExp.Pw N (v ++ sds Q.1))
    (hIn : counterJPat.In (gen r h Q v N) e)
    (hy : JCop r h (gen r h Q v N) y) (hye : y ∘ e = counterJCopy r h hα) :
    2 ≤ (gen r h Q v N).movs.length := by
  obtain ⟨X, hX, hEX, rfl⟩ := (gen_copy r h Q v hN y).mp hy
  -- Each (nms v)[e i] evaluates under X to seed (counterRho hα i), so it contains a term with seed P i where X (P i) = counterRho hα i
  have hex : ∀ i : Fin 5, ∃ p : Fin Q.1, X p = counterRho hα i ∧ ∃ t ∈ (nms v)[e i], t.1 = some p := by
    intro i
    have hpt : MainMeasSum.pt r h ((nms v)[e i].map (MainMeasCalc.ren X)) =
        MainMeasSum.pt r h [(some (counterRho hα i), [])] := by
      have h1 : ptr r h v X (e i) = (MainMeasSum.plus r h).seed (counterRho hα i) := congrFun hye i
      rw [ptr] at h1
      rw [h1, ← MainMeasSum.pt_seed]
    have hnrm : MainMeasSum.nrm ((nms v)[e i].map (MainMeasCalc.ren X)) =
        [(some (counterRho hα i), [])] := by
      have := (MainMeasSum.pt_eq_iff r h _ _).mp hpt
      simpa [MainMeasSum.nrm, MainMeasCalc.nf, MainMeasCalc.norm, MainMeasSum.put] using this
    have hmem : (some (counterRho hα i), []) ∈ MainMeasSum.nrm ((nms v)[e i].map (MainMeasCalc.ren X)) := by
      rw [hnrm]; exact List.mem_singleton_self _
    obtain ⟨t', ht', heq⟩ := MainMeasSum.nrm_mem hmem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨_ | p, l⟩ := t
    · simp [MainMeasCalc.ren, MainMeasCalc.nf] at heq
    · simp only [MainMeasCalc.ren, MainMeasCalc.nf, Option.map_some, Prod.mk.injEq, Option.some.injEq] at heq
      exact ⟨p, heq.1.symm, (some p, l), ht, rfl⟩
  choose P hPX hPmem using hex
  -- Extract the mover l ∈ Q.2 witnessing counterJPat's single mover
  obtain ⟨l', hl', H⟩ := hIn.2 [(0, 2, true), (3, 4, true)] (by simp [counterJPat])
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
  have hpair : ∀ a b : Fin 5, (e a, e b, true) ∈ genM v l → ((P a).val, (P b).val) ∈ l := by
    intro a b hab
    obtain ⟨κ, hκ1, hκ2⟩ := mem_genM.mp hab
    have hκeq : MainMeasSum.nrm ((nms v)[e a].map (MainMeasCalc.ren κ)) = MainMeasSum.nrm (nms v)[e b] :=
      hκ2.mpr rfl
    obtain ⟨t, ht, htp⟩ := hPmem a
    have hmem_l : ((P a).val, (κ (P a)).val) ∈ l := hκ1 t ht (P a) htp
    -- Show κ (P a) = P b via σ from Ext (rel Q) X
    obtain ⟨σ, hσ, hσp⟩ := hEX ⟨l, hl⟩
    have hren : (((nms v)[e a]).map (MainMeasCalc.ren κ)).map (MainMeasCalc.ren X) =
        (((nms v)[e a]).map (MainMeasCalc.ren X)).map (MainMeasCalc.ren σ) := by
      rw [ren_comp, ren_comp]
      exact ren_congr fun u hu q hq => (hσp q (κ q) (hκ1 u hu q hq)).symm
    have hpt1 : MainMeasSum.pt r h ((((nms v)[e a]).map (MainMeasCalc.ren κ)).map (MainMeasCalc.ren X)) =
        MainMeasSum.pt r h (((nms v)[e b]).map (MainMeasCalc.ren X)) :=
      (ren_eq r h hX _ _).mpr ((MainMeasSum.pt_eq_iff r h _ _).mpr hκeq)
    rw [hren, ← MainMeasSum.ext_name r h hσ] at hpt1
    have hpa : MainMeasSum.pt r h (((nms v)[e a]).map (MainMeasCalc.ren X)) =
        (MainMeasSum.plus r h).seed (counterRho hα a) := congrFun hye a
    have hpb : MainMeasSum.pt r h (((nms v)[e b]).map (MainMeasCalc.ren X)) =
        (MainMeasSum.plus r h).seed (counterRho hα b) := congrFun hye b
    rw [hpa, hpb, (MainMeasSum.plus r h).ext_seed] at hpt1
    have hσ_eq : σ (counterRho hα a) = counterRho hα b := (MainMeasSum.plus r h).seed_strict.injective hpt1
    have hX_eq : X (κ (P a)) = X (P b) := by
      rw [← hσp (P a) (κ (P a)) hmem_l, hPX a, hσ_eq, ← hPX b]
    have hκ_eq : κ (P a) = P b := hX.injective hX_eq
    rwa [hκ_eq] at hmem_l
  have hP_st : StrictMono P := fun i j hij => by
    have hlt : X (P i) < X (P j) := by rw [hPX i, hPX j]; exact counterRho_strictMono hα hij
    exact hX.lt_iff_lt.mp hlt
  have hC : Contains counterD Q P := by
    refine ⟨hP_st, fun m hm => ?_⟩
    simp only [counterD, List.mem_singleton] at hm
    subst hm
    refine ⟨l, hl, fun i j hij => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hij
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : i = ⟨0, by decide⟩ := Fin.ext hi
      have hj' : j = ⟨2, by decide⟩ := Fin.ext hj
      subst hi'; subst hj'
      exact hpair 0 2 (H (0, 2, true) (by simp))
    · have hi' : i = ⟨3, by decide⟩ := Fin.ext hi
      have hj' : j = ⟨4, by decide⟩ := Fin.ext hj
      subst hi'; subst hj'
      exact hpair 3 4 (H (3, 4, true) (by simp))
  have hQ2 := new_movers_unavoidable_ge_omega_mul_two hα hclosed hC hX hEX (funext hPX)
  simpa [gen, List.length_map] using hQ2

end

/-! ### Axiom checks -/

#print axioms closed_zero_movers_exp_zero
#print axioms closed_one_mover_exp_le_one
#print axioms closed_one_mover_pl_lt_omega_sq
#print axioms two_movers_unbounded_exp
#print axioms new_movers_unavoidable_ge_omega_mul_two
#print axioms fill_no_new_movers_lt_omega_mul_two
#print axioms fill_three_new_movers
#print axioms gen_in_no_new_movers_lt_omega_mul_two
#print axioms gen_in_three_new_movers
#print axioms jpat_new_movers_unavoidable_ge_omega_mul_two

end LogicUnity.CrossRepo.GeminiMeasBothNewMovers
