import LogicUnity.CrossRepo.Wilken2021TSIso
/-!
# W17 — Full Lemma 3.22 of Wilken 2021 (`tsτ` is strictly `<lex`-increasing)

W16 proved Lemma 3.22 when `γ ∈ M ∪ [τ, τ^ω]`. This file closes the last case,
`γ ∉ M`, `γ > τ^ω`, by strong induction on `γ` simultaneously for every base `τ ∈ E₁`.

Write `γ =NF γ̄·β` (`γ̄ = ω^W`, `β = ω^Q ∈ M`, Def. 3.20.2), `tsτ(γ̄) = (α₁,…,αₙ)`.
* **Claim A** (`join_lex_gt`): `tsτ(γ̄) <lex tsτ(γ)`: the insertion replaces some `α_{i₀}` by a
  strictly larger head.
* For `α ∈ (γ̄, γ) ∩ P`, every MNF step `α = ᾱ·c` has `ᾱ ∈ [γ̄, α)` and `c < β` (`stepData`).
  Three invariants, each proved by strong induction on `α`:
  - Sub-case 2.1 (`inv21`): `tsτ(α) = tsτ(γ̄)⌢v`, entries of `v` below `β`.
  - Sub-case 2.2, `β ≤ α_{i₀}` (`invI`): `tsτ(α) = (α₁,…,α_{i₀-1}, y, …)` with `α_{i₀} ≤ y < α_{i₀}·β`.
  - Sub-case 2.2, `β > α_{i₀}` (`invII`): either `(α₁,…,α_{i₀})` survives, or
    `tsτ(α) = (α₁,…,α_{i₀-1})⌢ts_{α_{i₀}}(ξ)` for some `ξ ∈ (α_{i₀}, β) ∩ P`. The second form is
    preserved by the **translation lemma** `tsJoin_shift` (insertion above `α_{i₀-1}` computed in
    base `α_{i₀}`, using W14's `muBase_between`) and the **factor lemma** `tsBase_mul_factor`.
    The bound `ts_{α_{i₀}}(ξ) <lex ts_{α_{i₀}}(β)` is the induction hypothesis at `β < γ` in base `α_{i₀}`.

Main results: `lemma_3_22_full`, `baseLexMono_full`, `tsExt_strictMono`, `tsExt_injective`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {t a b c g x y z ξ : TSOrd}

/-! ### Small ordinal facts -/

private theorem powlog₃ (p : IsAddPrincipal a) : ω ^ log ω a = a := by
  obtain ⟨w, e⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
  rw [← e, log_opow one_lt_omega0]

private theorem epsP₃ (e : IsEps x) : IsAddPrincipal x :=
  ⟨principal_of_eps e, ne_of_gt (zero_lt_one.trans (one_lt_of_eps e))⟩

private theorem baseOne₃ (ht : IsE1 t) : 1 ≤ t :=
  ht.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)

private theorem opowP (e : TSOrd) : IsAddPrincipal (ω ^ e) :=
  ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩

private theorem pos_of_P (p : IsAddPrincipal a) : 0 < a := pos_iff_ne_zero.mpr p.2

private theorem log_mul_opow (p : IsAddPrincipal a) (d : TSOrd) : log ω (a * ω ^ d) = log ω a + d := by
  conv_lhs => rw [← powlog₃ p, ← opow_add]
  exact log_opow one_lt_omega0 _

private theorem mulP (p : IsAddPrincipal a) (d : TSOrd) : IsAddPrincipal (a * ω ^ d) := by
  rw [← powlog₃ p, ← opow_add]; exact opowP _

/-- For a principal `p`, divisibility of `a + d` (`d ≠ 0`) is decided by `d`. -/
theorem principal_dvd_add_iff {p a d : TSOrd} (hp : IsPrincipal (· + ·) p) (p0 : p ≠ 0)
    (d0 : d ≠ 0) : p ∣ a + d ↔ p ∣ d := by
  obtain ⟨e, rfl⟩ := principal_eq_opow hp p0
  have key : (a + d) % ω ^ e = (a % ω ^ e + d) % ω ^ e := by
    conv_lhs => rw [← Ordinal.div_add_mod a (ω ^ e), add_assoc, Ordinal.mul_add_mod_self]
  rw [Ordinal.dvd_iff_mod_eq_zero, Ordinal.dvd_iff_mod_eq_zero, key]
  rcases lt_or_ge d (ω ^ e) with h | h
  · have s := hp (Ordinal.mod_lt a p0) h
    rw [Ordinal.mod_eq_of_lt s, Ordinal.mod_eq_of_lt h]
    refine ⟨fun z => ?_, fun z => absurd z d0⟩
    have z' : a % ω ^ e + d = 0 := z
    have k : d ≤ a % ω ^ e + d := le_add_self
    rw [z'] at k
    exact absurd (le_antisymm k zero_le) d0
  · rw [add_of_omega0_opow_le (Ordinal.mod_lt a p0) h]

/-- Multiplicative absorption below a multiplicative principal. -/
theorem mul_absorb (m : IsMultPrincipal c) (x0 : 0 < x) (h : x < c) : x * c = c :=
  isPrincipal_mul_iff_mul_left_eq.mp m.1 x x0 h

private theorem not_mult_of_mul {u v : TSOrd} (hu : u < y) (hv : v < y) (e : u * v = y) :
    ¬ IsMultPrincipal y :=
  fun m => (m.1 hu hv).ne e

private theorem lt_mul_right' (x0 : 0 < x) (c1 : 1 < c) : x < x * c := by
  simpa using mul_lt_mul_of_pos_left c1 x0

private theorem lt_of_mul_lt_left' {u v : TSOrd} (h : x * u < x * v) : u < v := by
  by_contra k
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left (not_lt.mp k) (zero_le (a := x)))) h

private theorem multOpow {q : TSOrd} (pq : IsPrincipal (· + ·) q) (q0 : q ≠ 0) :
    IsMultPrincipal (ω ^ q) := by
  obtain ⟨e, rfl⟩ := principal_eq_opow pq q0
  exact ⟨isPrincipal_mul_omega0_opow_opow e, one_lt_opow.mpr ⟨one_lt_omega0, (opow_pos _ omega0_pos).ne'⟩⟩

/-! ### Lexicographic helpers -/

theorem SeqLexLT.head_le {y y' : TSOrd} {w w' : List TSOrd} (h : SeqLexLT (y :: w) (y' :: w')) :
    y ≤ y' := by
  unfold SeqLexLT at h
  cases h with
  | cons _ => exact le_rfl
  | rel k => exact k.le

theorem SeqLexLT.headD_le {s u : List TSOrd} (h : SeqLexLT s u) (hs : s ≠ []) :
    s.headD 0 ≤ u.headD 0 := by
  cases s with
  | nil => exact absurd rfl hs
  | cons y w =>
    cases u with
    | nil => unfold SeqLexLT at h; cases h
    | cons y' w' => exact h.head_le

private theorem headD_lt_of_all {l : List TSOrd} {B : TSOrd} (B0 : 0 < B) (h : ∀ e ∈ l, e < B) :
    l.headD 0 < B := by
  cases l with
  | nil => exact B0
  | cons y w => exact h y (by simp)

/-! ### Candidates and insertion -/

private theorem tsMult_le₃ (t a : TSOrd) : ∀ y ∈ tsMult t a, y ≤ a := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    rw [tsMult]
    split
    · rename_i k
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact (ih _ k.2 y h).trans k.2.le
      · rw [List.mem_singleton.mp h]
    · intro y hy; rw [List.mem_singleton.mp hy]

private theorem cand_lt (mb : IsMultPrincipal b) (yb : y < b) (cb : c < b) :
    ∀ e ∈ tsCandidate y c, e < b := by
  unfold tsCandidate
  split
  · intro e he; exact (tsMult_le₃ y c e he).trans_lt cb
  · intro e he; rw [List.mem_singleton.mp he]; exact mb.1 yb cb

/-- The candidate head lies strictly above the entry it replaces. -/
theorem tsCandidate_head_gt (x0 : 0 < x) (pc : IsAddPrincipal c) (mc : IsMultPrincipal c)
    (h : c ≤ x ∨ (IsEps x ∧ x < c ∧ c < infOp x)) :
    ∃ e w, tsCandidate x c = e :: w ∧ x < e := by
  unfold tsCandidate
  split
  · rename_i xc
    obtain ⟨ex, _, cu⟩ := h.resolve_left (not_le.mpr xc)
    rw [← tsBase_mult (.inr ex) mc xc cu]
    exact tsBase_mult_head (.inr ex) pc mc xc cu
  · exact ⟨_, [], rfl, lt_mul_right' x0 mc.2⟩

private theorem ins_pos {t c y y' : TSOrd} {r : List TSOrd}
    (h : (tsCandidate y c).headD 0 ≤ muBase t y') :
    tsInsertRev t c (y :: y' :: r) = (y' :: r).reverse ++ tsCandidate y c := by
  rw [tsInsertRev.eq_3]; exact if_pos h

private theorem ins_neg {t c y y' : TSOrd} {r : List TSOrd}
    (h : ¬ (tsCandidate y c).headD 0 ≤ muBase t y') :
    tsInsertRev t c (y :: y' :: r) = tsInsertRev t c (y' :: r) := by
  rw [tsInsertRev.eq_3]; exact if_neg h

/-- Shape of the insertion of Def. 3.20.2.2: a prefix, then the candidate for the entry at the
insertion index, which fits under `µτ` of its predecessor. -/
theorem tsInsertRev_shape (t c : TSOrd) : ∀ rv : List TSOrd, rv ≠ [] →
    ∃ v1 z v2, rv.reverse = v1 ++ z :: v2 ∧ tsInsertRev t c rv = v1 ++ tsCandidate z c ∧
      (v1 = [] ∨ ∃ π, v1.getLast? = some π ∧ (tsCandidate z c).headD 0 ≤ muBase t π) := by
  intro rv
  induction rv with
  | nil => intro h; exact absurd rfl h
  | cons y rv ih =>
    intro _
    cases rv with
    | nil => exact ⟨[], y, [], rfl, by rw [tsInsertRev.eq_2]; rfl, .inl rfl⟩
    | cons y' rv' =>
      by_cases h : (tsCandidate y c).headD 0 ≤ muBase t y'
      · rw [ins_pos h]
        exact ⟨(y' :: rv').reverse, y, [], by simp, rfl, .inr ⟨y', by simp, h⟩⟩
      · rw [ins_neg h]
        obtain ⟨v1, z, v2, e, E, F⟩ := ih (by simp)
        refine ⟨v1, z, v2 ++ [y], ?_, E, F⟩
        rw [List.reverse_cons, e]; simp

private theorem split_last {Pre : List TSOrd} {π : TSOrd} (h : Pre.getLast? = some π) :
    ∃ P, Pre = P ++ [π] := by
  rcases List.eq_nil_or_concat Pre with h0 | ⟨P, π', h0⟩
  · rw [h0] at h; simp at h
  · rw [List.concat_eq_append] at h0
    rw [h0] at h
    simp at h
    exact ⟨P, by rw [h0, h]⟩

/-- Insertion behind a fixed prefix whose last entry accepts the candidate. -/
theorem tsInsertRev_after (t c : TSOrd) (Pre rv : List TSOrd) (hr : rv ≠ [])
    (fit : Pre = [] ∨ ∃ π, Pre.getLast? = some π ∧
      (tsCandidate (rv.reverse.headD 0) c).headD 0 ≤ muBase t π) :
    ∃ v1 z v2, rv.reverse = v1 ++ z :: v2 ∧
      tsInsertRev t c (rv ++ Pre.reverse) = Pre ++ (v1 ++ tsCandidate z c) := by
  rcases fit with rfl | ⟨π, hπ, h⟩
  · obtain ⟨v1, z, v2, e, E, _⟩ := tsInsertRev_shape t c rv hr
    exact ⟨v1, z, v2, e, by simpa using E⟩
  · obtain ⟨P, rfl⟩ := split_last hπ
    obtain ⟨v1, z, v2, e, E⟩ := tsInsertRev_persist (t := t) c π P rv hr h
    refine ⟨v1, z, v2, e, ?_⟩
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, E]
    simp

theorem tsJoin_pos {t c y : TSOrd} {s r : List TSOrd} (h : s.reverse = y :: r)
    (k : IsEps y ∧ r.headD t < y ∧ c ≤ muBase t y) : tsJoin t c s = s ++ [c] := by
  unfold tsJoin; simp only [h]; exact if_pos k

theorem tsJoin_neg {t c y : TSOrd} {s r : List TSOrd} (h : s.reverse = y :: r)
    (k : ¬ (IsEps y ∧ r.headD t < y ∧ c ≤ muBase t y)) :
    tsJoin t c s = tsInsertRev t c (y :: r) := by
  unfold tsJoin; simp only [h]; exact if_neg k

/-- Def. 3.20.2 behind a fixed prefix whose last entry accepts the candidate of the next entry. -/
theorem tsJoin_after (t c : TSOrd) (Pre : List TSOrd) (y : TSOrd) (w : List TSOrd)
    (fit : Pre = [] ∨ ∃ π, Pre.getLast? = some π ∧ (tsCandidate y c).headD 0 ≤ muBase t π) :
    tsJoin t c (Pre ++ y :: w) = Pre ++ y :: (w ++ [c]) ∨
    ∃ v1 z v2, y :: w = v1 ++ z :: v2 ∧
      tsJoin t c (Pre ++ y :: w) = Pre ++ (v1 ++ tsCandidate z c) := by
  obtain ⟨e, r, h⟩ : ∃ e r, (Pre ++ y :: w).reverse = e :: r := by
    cases hh : (Pre ++ y :: w).reverse with
    | nil => simp at hh
    | cons e r => exact ⟨e, r, rfl⟩
  by_cases k : IsEps e ∧ r.headD t < e ∧ c ≤ muBase t e
  · left; rw [tsJoin_pos h k]; simp
  · right
    rw [tsJoin_neg h k, ← h, List.reverse_append]
    have hd : (y :: w).reverse.reverse.headD 0 = y := by simp
    obtain ⟨v1, z, v2, E1, E2⟩ :=
      tsInsertRev_after t c Pre (y :: w).reverse (by simp) (by rw [hd]; exact fit)
    rw [List.reverse_reverse] at E1
    exact ⟨v1, z, v2, E1, E2⟩

/-! ### Translation: insertion above a prefix computed in a higher base -/

/-- The scan of Def. 3.20.2.2 inside a block of epsilon numbers above `x` is the same in base `τ`
and in base `x` (by `muBase_between`); the prefix survives when the relative result fits. -/
theorem tsInsertRev_shift (ht : IsE1 t) (ex : IsEps x) (tx : t < x) (c : TSOrd)
    (Pre : List TSOrd) : ∀ rv : List TSOrd, rv ≠ [] →
    (∀ e ∈ rv.tail, IsEps e ∧ x < e ∧ e < infOp t) →
    (Pre = [] ∨ ∃ π, Pre.getLast? = some π ∧ (tsInsertRev x c rv).headD 0 ≤ muBase t π) →
    tsInsertRev t c (rv ++ Pre.reverse) = Pre ++ tsInsertRev x c rv := by
  intro rv
  induction rv with
  | nil => intro h; exact absurd rfl h
  | cons y rv ih =>
    intro _ hE fit
    cases rv with
    | nil =>
      show tsInsertRev t c (y :: Pre.reverse) = Pre ++ tsInsertRev x c [y]
      rw [tsInsertRev.eq_2] at fit ⊢
      rcases fit with rfl | ⟨π, hπ, h⟩
      · simp [tsInsertRev.eq_2]
      · obtain ⟨P, rfl⟩ := split_last hπ
        rw [show (P ++ [π]).reverse = π :: P.reverse by simp, ins_pos h]
        simp
    | cons y' rv' =>
      have ey' := hE y' (by simp)
      have M := muBase_between ht ex ey'.1 tx ey'.2.1 ey'.2.2
      show tsInsertRev t c (y :: y' :: (rv' ++ Pre.reverse)) = _
      by_cases h : (tsCandidate y c).headD 0 ≤ muBase x y'
      · rw [ins_pos (t := t) (by rw [M]; exact h), ins_pos h]; simp
      · rw [ins_neg (t := t) (by rw [M]; exact h), ins_neg h]
        rw [ins_neg h] at fit
        exact ih (by simp) (fun e he => hE e (List.mem_cons_of_mem _ he)) fit

private theorem pre_lt {Pre : List TSOrd} (tx : t < x) (hP : ∀ π ∈ Pre, π < x) :
    Pre.reverse.headD t < x := by
  cases h : Pre.reverse with
  | nil => exact tx
  | cons e r => exact hP e (List.mem_reverse.mp (by rw [h]; simp))

/-- **Translation lemma.** Def. 3.20.2 applied to `Pre⌢R⌢y` in base `τ` agrees with the same step
applied to `R⌢y` in base `x`, provided `Pre < x < (R⌢y)` entrywise at the seam and the relative
result fits under `µτ` of the last prefix entry. -/
theorem tsJoin_shift (ht : IsE1 t) (ex : IsEps x) (tx : t < x) (c : TSOrd) (Pre R : List TSOrd)
    (y : TSOrd) (hR : ∀ e ∈ R, IsEps e ∧ x < e ∧ e < infOp t) (yu : y < infOp t)
    (hx : x < (R ++ [y]).headD 0) (hP : ∀ π ∈ Pre, π < x)
    (fit : Pre = [] ∨ ∃ π, Pre.getLast? = some π ∧ (tsJoin x c (R ++ [y])).headD 0 ≤ muBase t π) :
    tsJoin t c (Pre ++ (R ++ [y])) = Pre ++ tsJoin x c (R ++ [y]) := by
  have h1 : (R ++ [y]).reverse = y :: R.reverse := by simp
  have h2 : (Pre ++ (R ++ [y])).reverse = y :: (R.reverse ++ Pre.reverse) := by simp
  have iff : (IsEps y ∧ (R.reverse ++ Pre.reverse).headD t < y ∧ c ≤ muBase t y) ↔
      (IsEps y ∧ R.reverse.headD x < y ∧ c ≤ muBase x y) := by
    cases hr : R.reverse with
    | nil =>
      have R0 : R = [] := List.reverse_eq_nil_iff.mp hr
      subst R0
      have xy : x < y := by simpa using hx
      have pl := pre_lt tx hP
      simp only [List.nil_append, List.headD_nil]
      constructor
      · rintro ⟨e, _, m⟩
        exact ⟨e, xy, by rwa [← muBase_between ht ex e tx xy yu]⟩
      · rintro ⟨e, _, m⟩
        exact ⟨e, pl.trans xy, by rwa [muBase_between ht ex e tx xy yu]⟩
    | cons e' rr =>
      have em : e' ∈ R := List.mem_reverse.mp (by rw [hr]; simp)
      have xe := (hR e' em).2.1
      simp only [List.cons_append, List.headD_cons]
      constructor
      · rintro ⟨e, l, m⟩
        exact ⟨e, l, by rwa [← muBase_between ht ex e tx (xe.trans l) yu]⟩
      · rintro ⟨e, l, m⟩
        exact ⟨e, l, by rwa [muBase_between ht ex e tx (xe.trans l) yu]⟩
  by_cases k : IsEps y ∧ R.reverse.headD x < y ∧ c ≤ muBase x y
  · rw [tsJoin_pos h2 (iff.mpr k), tsJoin_pos h1 k]; simp
  · rw [tsJoin_neg h2 (fun j => k (iff.mp j)), tsJoin_neg h1 k]
    rw [tsJoin_neg h1 k] at fit
    exact tsInsertRev_shift ht ex tx c Pre (y :: R.reverse) (by simp)
      (fun e he => hR e (List.mem_reverse.mp he)) fit

/-! ### The factor lemma -/

/-- If `ω^q` divides the logarithm of `ξ > x`, then `ts_x(ξ·ω^q)` is one Def. 3.20.2 step from
`ts_x(ξ)`. -/
theorem tsBase_mul_factor (hx : IsE1 x) (pξ : IsAddPrincipal ξ) (xξ : x < ξ) {q : TSOrd}
    (pq : IsPrincipal (· + ·) q) (q0 : q ≠ 0) (dq : q ∣ log ω ξ) (u : ξ * ω ^ q < infOp x) :
    tsBase x (ξ * ω ^ q) = tsJoin x (ω ^ q) (tsBase x ξ) := by
  have g1 := baseOne₃ hx
  have ξ1 : 1 < ξ := g1.trans_lt xξ
  have L0 : log ω ξ ≠ 0 := by
    intro z; have Y := powlog₃ pξ; rw [z, opow_zero] at Y; exact ξ1.ne Y
  have cξ : ω ^ q ≤ ξ := by
    rw [← powlog₃ pξ]; exact opow_le_opow_right omega0_pos (Ordinal.le_of_dvd L0 dq)
  have c1 : 1 < ω ^ q := one_lt_opow.mpr ⟨one_lt_omega0, q0⟩
  have E : ξ * ω ^ q = ω ^ (log ω ξ + q) := by rw [opow_add, powlog₃ pξ]
  have py : IsAddPrincipal (ξ * ω ^ q) := by rw [E]; exact opowP _
  have ξy : ξ < ξ * ω ^ q := lt_mul_right' (zero_lt_one.trans ξ1) c1
  have cy : ω ^ q < ξ * ω ^ q :=
    (lt_mul_right' (zero_lt_one.trans c1) c1).trans_le
      (mul_le_mul_of_nonneg_right cξ (zero_le (a := ω ^ q)))
  have nm : ¬ IsMultPrincipal (ξ * ω ^ q) := not_mult_of_mul ξy cy rfl
  have xy := xξ.trans ξy
  by_cases sm : ξ * ω ^ q ≤ x ^ ω
  · rw [tsBase_small hx sm (fun h => nm h.1)]
    have Tξ : tsBase x ξ = [ξ] := by
      by_cases mξ : IsMultPrincipal ξ
      · exact tsBase_mult_small hx pξ mξ xξ (ξy.le.trans sm) (ξy.trans u)
      · exact tsBase_small hx (ξy.le.trans sm) (fun h => mξ h.1)
    rw [Tξ]
    have ne : ¬ IsEps ξ := fun e => absurd ((pow_omega_lt_eps hx e xξ).trans ξy) (not_lt.mpr sm)
    rw [tsJoin_neg (y := ξ) (r := []) rfl (fun k => ne k.1), tsInsertRev.eq_2, tsCandidate,
      if_neg (not_lt.mpr cξ)]
  · rw [not_le] at sm
    obtain ⟨_, l0, _, _, _, _, _⟩ := tsBase_bar_factor hx py xy u
    obtain ⟨_, _, _, _, _, Ep, Eb⟩ := bar_mnf_split hx py nm sm u
    have LS : lastSplit (log ω (ξ * ω ^ q)) = (log ω ξ, q) := by
      rw [E, log_opow one_lt_omega0]; exact lastSplit_eq ⟨rfl, pq, q0, dq⟩
    have LS1 : (lastSplit (log ω (ξ * ω ^ q))).1 = log ω ξ := by rw [LS]
    have LS2 : (lastSplit (log ω (ξ * ω ^ q))).2 = q := by rw [LS]
    rw [LS1, powlog₃ pξ] at Ep
    rw [LS2] at Eb
    have unf : tsBase x (ξ * ω ^ q) = tsJoin x (ξ * ω ^ q / bar (baseΩ x) (ξ * ω ^ q))
        (tsBase x (bar (baseΩ x) (ξ * ω ^ q))) := by
      rw [tsBase, max_eq_left g1, tsAt, if_neg u.ne, if_neg (fun h => nm h.1),
        if_neg (not_le.mpr sm), dif_pos l0, tsBase, max_eq_left g1]
    rw [unf, Eb, Ep]

/-- `ts_x(x·c)` is the candidate of Def. 3.20.2.2 at `x`. -/
theorem tsBase_mul_cand (ex : IsEps x) (mc : IsMultPrincipal c)
    (u : c < infOp x) : tsBase x (x * c) = tsCandidate x c := by
  have x0 : 0 < x := zero_lt_one.trans (one_lt_of_eps ex)
  unfold tsCandidate
  split
  · rename_i xc
    rw [mul_absorb mc x0 xc, tsBase_mult (.inr ex) mc xc u]
  · rename_i cx
    rw [not_lt] at cx
    obtain ⟨XM, _, XG⟩ := powOmega_facts ex
    have xy : x < x * c := lt_mul_right' x0 mc.2
    have cy : c < x * c :=
      (lt_mul_right' (zero_lt_one.trans mc.2) mc.2).trans_le
        (mul_le_mul_of_nonneg_right cx (zero_le (a := c)))
    exact tsBase_small (.inr ex) (XM.1 XG (cx.trans_lt XG)).le
      (fun h => not_mult_of_mul xy cy rfl h.1)

/-! ### The data of `γ ∉ M`, `γ > τ^ω` -/

/-- `γ =NF ω^W · ω^Q` with `ω^Q ∈ M`, `ω^W ≥ τ^ω`, and `tsτ(γ)` is one join step from `tsτ(ω^W)`. -/
theorem gData (ht : IsE1 t) (pg : IsAddPrincipal g) (m : ¬ IsMultPrincipal g) (w : t ^ ω < g)
    (gu : g < infOp t) :
    ∃ W Q, IsLastSplit W Q (log ω g) ∧ W ≠ 0 ∧ t ≤ ω ^ W ∧ t ^ ω ≤ ω ^ W ∧ ω ^ W < g ∧
      ω ^ W * ω ^ Q = g ∧ IsMultPrincipal (ω ^ Q) ∧ ω ^ Q ≤ ω ^ W ∧
      tsBase t g = tsJoin t (ω ^ Q) (tsBase t (ω ^ W)) := by
  have g1 := baseOne₃ ht
  have d : t < g := (left_le_opow _ omega0_pos).trans_lt w
  obtain ⟨tl, l0, P0, E1, _, _, _⟩ := tsBase_bar_factor ht pg d gu
  obtain ⟨_, _, _, _, M, Ep, Eb⟩ := bar_mnf_split ht pg m w gu
  have la : log ω g ≠ 0 := by
    intro z
    have Y := powlog₃ pg
    rw [z, opow_zero] at Y
    rw [← Y] at d
    exact (not_lt.mpr g1) d
  have S := lastSplit_spec la
  have w0 : (lastSplit (log ω g)).1 ≠ 0 := by
    intro z
    rw [z, opow_zero] at Ep
    rw [Ep, Ordinal.div_one] at M
    exact m M
  have QW : ω ^ (lastSplit (log ω g)).2 ≤ ω ^ (lastSplit (log ω g)).1 :=
    opow_le_opow_right omega0_pos (Ordinal.le_of_dvd w0 S.2.2.2)
  have unf : tsBase t g = tsJoin t (g / bar (baseΩ t) g) (tsBase t (bar (baseΩ t) g)) := by
    rw [tsBase, max_eq_left g1, tsAt, if_neg gu.ne, if_neg (fun h => m h.1), if_neg w.not_ge,
      dif_pos l0, tsBase, max_eq_left g1]
  rw [Eb] at E1 unf M
  rw [Ep] at tl l0 E1 unf
  refine ⟨_, _, S, w0, tl, ?_, l0, E1, M, QW, unf⟩
  by_contra k
  rw [not_le] at k
  rcases ht with rfl | e
  · rw [one_opow] at k; exact absurd k (not_lt.mpr tl)
  · obtain ⟨XM, _, _⟩ := powOmega_facts e
    have this : ω ^ (lastSplit (log ω g)).1 * ω ^ (lastSplit (log ω g)).2 < t ^ ω :=
      XM.1 k (QW.trans_lt k)
    rw [E1] at this
    exact lt_asymm this w

/-- One MNF step for `α ∈ (ω^W, γ) ∩ P`: `α =NF ω^A · ω^d` with `A ≥ W`, `ω^d < ω^Q`, `d ∣ A`. -/
theorem stepData (ht : IsE1 t) {W Q : TSOrd} (hS : IsLastSplit W Q (log ω g)) (W0 : W ≠ 0)
    (hTB : t ^ ω ≤ ω ^ W) (gu : g < infOp t) (pg : IsAddPrincipal g) (pa : IsAddPrincipal a)
    (Ba : ω ^ W < a) (ag : a < g) :
    ∃ A d, IsPrincipal (· + ·) d ∧ d ≠ 0 ∧ d ∣ A ∧ log ω a = A + d ∧ W ≤ A ∧ ω ^ A < a ∧
      ω ^ d < ω ^ Q ∧ tsBase t a = tsJoin t (ω ^ d) (tsBase t (ω ^ A)) := by
  have g1 := baseOne₃ ht
  have Ya := powlog₃ pa
  have Yg := powlog₃ pg
  have au := ag.trans gu
  have Wl : W < log ω a := by
    rw [← Ya] at Ba; exact (opow_lt_opow_iff_right one_lt_omega0).mp Ba
  have lg : log ω a < W + Q := by
    rw [← Ya, ← Yg, hS.1] at ag; exact (opow_lt_opow_iff_right one_lt_omega0).mp ag
  set D := log ω a - W with hDdef
  have hD : W + D = log ω a := Ordinal.add_sub_cancel_of_le Wl.le
  have D0 : D ≠ 0 := by intro z; rw [z, add_zero] at hD; exact Wl.ne hD
  have DQ : D < Q := by rw [← hD] at lg; exact (add_lt_add_iff_left W).mp lg
  have S2 := lastSplit_spec D0
  have AP := IsLastSplit.append hS.2.1 hS.2.2.1 hS.2.2.2 S2 DQ
  rw [hD] at AP
  set A := W + (lastSplit D).1 with hA
  set d := (lastSplit D).2 with hd
  have dD : d ≤ D := by rw [S2.1]; exact le_add_self
  have A0 : A ≠ 0 := fun z => W0 (le_antisymm (z ▸ le_self_add) zero_le)
  have dA : d ≤ A := Ordinal.le_of_dvd A0 AP.2.2.2
  have Alt : A < log ω a := by rw [AP.1]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr AP.2.2.1)
  have dlt : d < log ω a := dA.trans_lt Alt
  have Aa : ω ^ A < a := by rw [← Ya]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr Alt
  have da : ω ^ d < a := by rw [← Ya]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr dlt
  have Ea : ω ^ A * ω ^ d = a := by rw [← opow_add, ← AP.1, Ya]
  have nm : ¬ IsMultPrincipal a := not_mult_of_mul Aa da Ea
  have wa : t ^ ω < a := hTB.trans_lt Ba
  have ta : t < a := (left_le_opow _ omega0_pos).trans_lt wa
  obtain ⟨_, l0, _, _, _, _, _⟩ := tsBase_bar_factor ht pa ta au
  obtain ⟨_, _, _, _, _, Ep, Eb⟩ := bar_mnf_split ht pa nm wa au
  have LS := lastSplit_eq AP
  have LS1 : (lastSplit (log ω a)).1 = A := by rw [LS]
  have LS2 : (lastSplit (log ω a)).2 = d := by rw [LS]
  rw [LS1] at Ep
  rw [LS2] at Eb
  have unf : tsBase t a = tsJoin t (a / bar (baseΩ t) a) (tsBase t (bar (baseΩ t) a)) := by
    rw [tsBase, max_eq_left g1, tsAt, if_neg au.ne, if_neg (fun h => nm h.1), if_neg wa.not_ge,
      dif_pos l0, tsBase, max_eq_left g1]
  rw [Eb, Ep] at unf
  refine ⟨A, d, AP.2.1, AP.2.2.1, AP.2.2.2, AP.1, le_self_add, Aa,
    (opow_lt_opow_iff_right one_lt_omega0).mpr (dD.trans_lt DQ), unf⟩

/-! ### Claim A: `tsτ(γ̄) <lex tsτ(γ)` -/

theorem join_lex_gt (ht : IsE1 t) {r : List TSOrd} {z : TSOrd}
    (hr : ∀ y ∈ r, IsEps y ∧ t < y ∧ y < infOp t) (z0 : 0 < z) (bz : b ≤ z)
    (pb : IsAddPrincipal b) (mb : IsMultPrincipal b) (bu : b < infOp t) :
    SeqLexLT (r ++ [z]) (tsJoin t b (r ++ [z])) := by
  have h : (r ++ [z]).reverse = z :: r.reverse := by simp
  by_cases k : IsEps z ∧ r.reverse.headD t < z ∧ b ≤ muBase t z
  · rw [tsJoin_pos h k]; exact SeqLexLT.of_prefix _ (by simp)
  · rw [tsJoin_neg h k]
    obtain ⟨v1, x, v2, e, E, _⟩ := tsInsertRev_shape t b (z :: r.reverse) (by simp)
    rw [E]
    rw [show (z :: r.reverse).reverse = r ++ [z] by simp] at e
    rw [e]
    have xm : x ∈ r ++ [z] := by rw [e]; simp
    have hx : 0 < x ∧ (b ≤ x ∨ (IsEps x ∧ x < b ∧ b < infOp x)) := by
      rcases List.mem_append.mp xm with h | h
      · obtain ⟨ex, tx, _⟩ := hr x h
        refine ⟨zero_lt_one.trans (one_lt_of_eps ex), ?_⟩
        rcases le_or_gt b x with l | l
        · exact .inl l
        · exact .inr ⟨ex, l, bu.trans_le (infOp_mono_le ht (.inr ex) tx.le)⟩
      · rw [List.mem_singleton.mp h]; exact ⟨z0, .inl bz⟩
    obtain ⟨h', w', E', lt⟩ := tsCandidate_head_gt hx.1 pb mb hx.2
    rw [E']
    exact SeqLexLT.mid v1 lt v2 w'

/-! ### The three invariants for `α ∈ (γ̄, γ)` -/

section Inv
variable {W Q : TSOrd} (ht : IsE1 t) (hS : IsLastSplit W Q (log ω g)) (W0 : W ≠ 0)
  (hTB : t ^ ω ≤ ω ^ W) (gu : g < infOp t) (pg : IsAddPrincipal g) (mb : IsMultPrincipal (ω ^ Q))
include ht hS W0 hTB gu pg mb

/-- Sub-case 2.1 (`tsτ(γ) = tsτ(γ̄)⌢β`): every `tsτ(α)`, `α ∈ [γ̄, γ)`, extends `tsτ(γ̄)` by
entries below `β`. -/
theorem inv21 {r : List TSOrd} {z : TSOrd} (hS0 : tsBase t (ω ^ W) = r ++ [z])
    (k : IsEps z ∧ r.reverse.headD t < z ∧ ω ^ Q ≤ muBase t z) :
    ∀ a, IsAddPrincipal a → ω ^ W ≤ a → a < g →
      ∃ v, tsBase t a = r ++ [z] ++ v ∧ ∀ y ∈ v, y < ω ^ Q := by
  intro a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
  intro pa Ba ag
  rcases Ba.eq_or_lt with rfl | Ba
  · exact ⟨[], by simp [hS0], by simp⟩
  obtain ⟨A, d, _, _, _, _, WA, Aa, dQ, E⟩ := stepData ht hS W0 hTB gu pg pa Ba ag
  obtain ⟨v, ev, vb⟩ := ih _ Aa (opowP A) (opow_le_opow_right omega0_pos WA) (Aa.trans ag)
  rw [E, ev]
  have b0 : (0 : TSOrd) < ω ^ Q := opow_pos _ omega0_pos
  cases v with
  | nil =>
    refine ⟨[ω ^ d], ?_, by simpa using dQ⟩
    rw [List.append_nil, tsJoin_pos (by simp) ⟨k.1, k.2.1, dQ.le.trans k.2.2⟩]
  | cons y v =>
    have yb := vb y (by simp)
    have fit : (tsCandidate y (ω ^ d)).headD 0 ≤ muBase t z :=
      (headD_lt_of_all b0 (cand_lt mb yb dQ)).le.trans k.2.2
    rcases tsJoin_after t (ω ^ d) (r ++ [z]) y v (.inr ⟨z, by simp, fit⟩) with
      h | ⟨v1, z', v2, ee, h⟩
    · refine ⟨y :: (v ++ [ω ^ d]), h, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact yb
      rcases List.mem_append.mp he with he | he
      · exact vb e (by simp [he])
      · rw [List.mem_singleton.mp he]; exact dQ
    · refine ⟨v1 ++ tsCandidate z' (ω ^ d), h, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact vb e (by rw [ee]; simp [he])
      · exact cand_lt mb (vb z' (by rw [ee]; simp)) dQ e he

omit ht hS W0 hTB gu pg mb in
private theorem mul_lt_of_lt_mul (px : IsAddPrincipal x) (py : IsAddPrincipal y) (xy : x ≤ y)
    (yb : y < x * b) (cb : c < b) (mb' : IsMultPrincipal b) : y * c < x * b := by
  rcases xy.eq_or_lt with rfl | xy
  · exact mul_lt_mul_of_pos_left cb (pos_of_P px)
  · obtain ⟨E, _, _, _⟩ := principal_quotient px py xy
    have eb : y / x < b := lt_of_mul_lt_left' (by rw [E]; exact yb)
    rw [← E, mul_assoc]
    exact mul_lt_mul_of_pos_left (mb'.1 eb cb) (pos_of_P px)

/-- Sub-case 2.2 with `β ≤ α_{i₀}`: the entry at the insertion index stays in `[α_{i₀}, α_{i₀}·β)`. -/
theorem invI {Pre post : List TSOrd} {x : TSOrd} (hS0 : tsBase t (ω ^ W) = Pre ++ x :: post)
    (px : IsAddPrincipal x) (bx : ω ^ Q ≤ x)
    (fit : Pre = [] ∨ ∃ π, Pre.getLast? = some π ∧ x * ω ^ Q ≤ muBase t π) :
    ∀ a, IsAddPrincipal a → ω ^ W ≤ a → a < g →
      ∃ y w, tsBase t a = Pre ++ y :: w ∧ IsAddPrincipal y ∧ x ≤ y ∧ y < x * ω ^ Q := by
  intro a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
  intro pa Ba ag
  rcases Ba.eq_or_lt with rfl | Ba
  · exact ⟨x, post, hS0, px, le_rfl, lt_mul_right' (pos_of_P px) mb.2⟩
  obtain ⟨A, d, _, _, _, _, WA, Aa, dQ, E⟩ := stepData ht hS W0 hTB gu pg pa Ba ag
  obtain ⟨y, w, ev, py, xy, yb⟩ :=
    ih _ Aa (opowP A) (opow_le_opow_right omega0_pos WA) (Aa.trans ag)
  rw [E, ev]
  have yc : tsCandidate y (ω ^ d) = [y * ω ^ d] := by
    rw [tsCandidate, if_neg (not_lt.mpr (dQ.le.trans (bx.trans xy)))]
  have ylt := mul_lt_of_lt_mul px py xy yb dQ mb
  have fit' : Pre = [] ∨ ∃ π, Pre.getLast? = some π ∧
      (tsCandidate y (ω ^ d)).headD 0 ≤ muBase t π := by
    rcases fit with h | ⟨π, hπ, h⟩
    · exact .inl h
    · exact .inr ⟨π, hπ, by rw [yc]; exact ylt.le.trans h⟩
  rcases tsJoin_after t (ω ^ d) Pre y w fit' with h | ⟨v1, z', v2, e, h⟩
  · exact ⟨y, w ++ [ω ^ d], h, py, xy, yb⟩
  · cases v1 with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      rw [h, yc]
      exact ⟨y * ω ^ d, [], rfl, mulP py d,
        xy.trans (Ordinal.le_mul_left y (opow_pos d omega0_pos)), ylt⟩
    | cons y'' v1 =>
      obtain ⟨rfl, _⟩ := List.cons.inj e
      exact ⟨y, v1 ++ tsCandidate z' (ω ^ d), by rw [h]; simp, py, xy, yb⟩

/-- Sub-case 2.2 with `β > α_{i₀} =: x`: either `(α₁,…,α_{i₀})` survives, or the tail after
`α_{i₀-1}` is a tracking sequence in base `x` of some `ξ ∈ (x, β)`. -/
theorem invII {Pre post : List TSOrd} {x : TSOrd} (hS0 : tsBase t (ω ^ W) = Pre ++ x :: post)
    (ex : IsEps x) (tx : t < x) (xb : x < ω ^ Q) (hP : ∀ π ∈ Pre, π < x)
    (fit : Pre = [] ∨ ∃ π, Pre.getLast? = some π ∧ (tsBase x (ω ^ Q)).headD 0 ≤ muBase t π)
    (IH : ∀ ξ, IsAddPrincipal ξ → x ≤ ξ → ξ < ω ^ Q → SeqLexLT (tsBase x ξ) (tsBase x (ω ^ Q)))
    (IHx : ∀ ξ, IsAddPrincipal ξ → x < ξ → ξ < ω ^ Q → SeqLexLT [x] (tsBase x ξ)) :
    ∀ a, IsAddPrincipal a → ω ^ W ≤ a → a < g →
      (∃ w, tsBase t a = Pre ++ x :: w) ∨
      (∃ ξ, tsBase t a = Pre ++ tsBase x ξ ∧ IsAddPrincipal ξ ∧ x < ξ ∧ ξ < ω ^ Q ∧
        ∀ p, IsPrincipal (· + ·) p → p ≠ 0 → p ∣ log ω a → p ∣ log ω ξ) := by
  have hx : IsE1 x := .inr ex
  have px := epsP₃ ex
  have x0 := pos_of_P px
  have bu : ω ^ Q < infOp x := by
    have Bg : ω ^ Q ≤ g := by
      rw [← powlog₃ pg, hS.1]; exact opow_le_opow_right omega0_pos le_add_self
    exact (Bg.trans_lt gu).trans_le (infOp_mono_le ht hx tx.le)
  have bt : ω ^ Q < infOp t := by
    have Bg : ω ^ Q ≤ g := by
      rw [← powlog₃ pg, hS.1]; exact opow_le_opow_right omega0_pos le_add_self
    exact Bg.trans_lt gu
  -- the relative result fits under `µτ` of the last prefix entry whenever it is below `ts_x(β)`
  have fitOf : ∀ ξ, IsAddPrincipal ξ → x ≤ ξ → ξ < ω ^ Q →
      Pre = [] ∨ ∃ π, Pre.getLast? = some π ∧ (tsBase x ξ).headD 0 ≤ muBase t π := by
    intro ξ pξ xξ ξb
    rcases fit with h | ⟨π, hπ, h⟩
    · exact .inl h
    · refine .inr ⟨π, hπ, ((IH ξ pξ xξ ξb).headD_le ?_).trans h⟩
      obtain ⟨y, w, E, _⟩ := tsBase_head_ge hx pξ xξ (ξb.trans bu)
      rw [E]; simp
  intro a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
  intro pa Ba ag
  rcases Ba.eq_or_lt with rfl | Ba
  · exact .inl ⟨post, hS0⟩
  obtain ⟨A, d, pd, d0, dA, la, WA, Aa, dQ, E⟩ := stepData ht hS W0 hTB gu pg pa Ba ag
  have pc := opowP d
  have mc := multOpow pd d0
  have divA : ∀ p, IsPrincipal (· + ·) p → p ≠ 0 → p ∣ log ω a → p ∣ d := fun p hp p0 h =>
    (principal_dvd_add_iff hp p0 d0).mp (la ▸ h)
  rw [E]
  rcases ih _ Aa (opowP A) (opow_le_opow_right omega0_pos WA) (Aa.trans ag) with
    ⟨w, ev⟩ | ⟨ξ, ev, pξ, xξ, ξb, dv⟩
  · -- form 1: `(α₁,…,α_{i₀})` survives so far
    rw [ev]
    have xc : x * ω ^ d < ω ^ Q := mb.1 xb dQ
    have cand := tsBase_mul_cand ex mc (dQ.trans bu)
    have fit1 : Pre = [] ∨ ∃ π, Pre.getLast? = some π ∧
        (tsCandidate x (ω ^ d)).headD 0 ≤ muBase t π := by
      rw [← cand]; exact fitOf _ (mulP px d) (lt_mul_right' x0 mc.2).le xc
    rcases tsJoin_after t (ω ^ d) Pre x w fit1 with h | ⟨v1, z', v2, e, h⟩
    · exact .inl ⟨w ++ [ω ^ d], h⟩
    · cases v1 with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        refine .inr ⟨x * ω ^ d, by rw [h, ← cand]; simp, mulP px d, lt_mul_right' x0 mc.2, xc,
          fun p hp p0 hd => ?_⟩
        rw [log_mul_opow px]
        exact (principal_dvd_add_iff hp p0 d0).mpr (divA p hp p0 hd)
      | cons y'' v1 =>
        obtain ⟨rfl, _⟩ := List.cons.inj e
        exact .inl ⟨v1 ++ tsCandidate z' (ω ^ d), by rw [h]; simp⟩
  · -- form 2: the tail is `ts_x(ξ)`
    have dξ : d ∣ log ω ξ := dv d pd d0 (by rw [log_opow one_lt_omega0]; exact dA)
    have ξ'b : ξ * ω ^ d < ω ^ Q := mb.1 ξb dQ
    have F := tsBase_mul_factor hx pξ xξ pd d0 dξ (ξ'b.trans bu)
    have xξ' : x < ξ * ω ^ d := xξ.trans (lt_mul_right' (pos_of_P pξ) mc.2)
    obtain ⟨_, _, _, ⟨R, y, eR, _, hR⟩, _⟩ := lemma_3_21_full hx pξ xξ.le (ξb.trans bu)
    obtain ⟨R', y', eR', _, yξ⟩ := tsBase_bounded hx pξ xξ.le (ξb.trans bu)
    rw [eR] at eR'
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eR'
    have head : x < (R ++ [y]).headD 0 := by
      cases R with
      | nil =>
        have k := IHx ξ pξ xξ ξb
        rw [eR] at k
        unfold SeqLexLT at k
        cases k with
        | rel k => exact k
        | cons k => cases k
      | cons e R => exact (hR e (by simp)).2.1
    have sh := tsJoin_shift ht ex tx (ω ^ d) Pre R y
      (fun e he => ⟨(hR e he).1, (hR e he).2.1, ((hR e he).2.2.trans ξb).trans bt⟩)
      ((yξ.trans_lt ξb).trans bt) head hP (by rw [← eR, ← F]; exact fitOf _ (mulP pξ d) xξ'.le ξ'b)
    rw [ev, eR, sh, ← eR, ← F]
    refine .inr ⟨ξ * ω ^ d, rfl, mulP pξ d, xξ', ξ'b, fun p hp p0 hd => ?_⟩
    rw [log_mul_opow pξ]
    exact (principal_dvd_add_iff hp p0 d0).mpr (divA p hp p0 hd)

end Inv

/-! ### Lemma 3.22, all cases -/

/-- The statement of Lemma 3.22 below a fixed `γ`, for every base. -/
def LexBelow (g : TSOrd) : Prop :=
  ∀ t, IsE1 t → IsAddPrincipal g → t ≤ g → g < infOp t →
    ∀ a, IsAddPrincipal a → t ≤ a → a < g → SeqLexLT (tsBase t a) (tsBase t g)

theorem lexBelow_all : ∀ g, LexBelow g := by
  intro g
  induction g using Ordinal.lt_wf.induction with
  | h g ih =>
  intro t ht pg tg gu a pa ta ag
  by_cases hm : MultOrSmall t g
  · exact lemma_3_22_gen_left ht g hm gu a pa ta ag
  have m : ¬ IsMultPrincipal g := fun h => hm ⟨pg, tg, .inl h⟩
  have w : t ^ ω < g := not_le.mp (fun h => hm ⟨pg, tg, .inr h⟩)
  obtain ⟨W, Q, hS, W0, tB, hTB, Bg, Eg, mb, bB, Eg'⟩ := gData ht pg m w gu
  have pB := opowP W
  have pb := opowP Q
  have Bu := Bg.trans gu
  have bg : ω ^ Q < g := bB.trans_lt Bg
  -- the shape of `tsτ(γ̄)`
  obtain ⟨_, _, C2, ⟨r, z, eS, pw, hr⟩, _⟩ := lemma_3_21_full ht pB tB Bu
  have LB : log ω (ω ^ W) = W := log_opow one_lt_omega0 W
  have LW := lastSplit_spec W0
  obtain ⟨r', z', eS', pz, qz, zB, _⟩ := C2 _ _ (by rw [LB]; exact LW)
  rw [eS] at eS'
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eS'
  have bz : ω ^ Q ≤ z := by
    have qd : Q ∣ (lastSplit W).2 := by
      have k := hS.2.2.2
      rw [LW.1] at k
      exact (principal_dvd_add_iff hS.2.1 hS.2.2.1 LW.2.2.1).mp k
    exact (opow_le_opow_right omega0_pos (Ordinal.le_of_dvd LW.2.2.1 qd)).trans qz
  have hr' : ∀ y ∈ r, IsEps y ∧ t < y ∧ y < infOp t :=
    fun y hy => ⟨(hr y hy).1, (hr y hy).2.1, (hr y hy).2.2.trans Bu⟩
  have claimA : SeqLexLT (tsBase t (ω ^ W)) (tsBase t g) := by
    rw [Eg', eS]
    exact join_lex_gt ht hr' (pos_of_P pz) bz pb mb (bg.trans gu)
  rcases lt_trichotomy a (ω ^ W) with h | rfl | h
  · exact (ih _ Bg t ht pB tB Bu a pa ta h).trans claimA
  · exact claimA
  -- Claim C: `γ̄ < α < γ`
  have hrev : (r ++ [z]).reverse = z :: r.reverse := by simp
  rw [Eg', eS]
  by_cases k : IsEps z ∧ r.reverse.headD t < z ∧ ω ^ Q ≤ muBase t z
  · rw [tsJoin_pos hrev k]
    obtain ⟨v, ev, vb⟩ := inv21 ht hS W0 hTB gu pg mb eS k a pa h.le ag
    rw [ev]
    cases v with
    | nil => rw [List.append_nil]; exact SeqLexLT.of_prefix _ (by simp)
    | cons y v => exact SeqLexLT.mid _ (vb y (by simp)) _ _
  rw [tsJoin_neg hrev k]
  obtain ⟨Pre, x, post, e, E, fit⟩ := tsInsertRev_shape t (ω ^ Q) (z :: r.reverse) (by simp)
  rw [show (z :: r.reverse).reverse = r ++ [z] by simp] at e
  rw [E]
  have eS2 : tsBase t (ω ^ W) = Pre ++ x :: post := by rw [eS, e]
  have xm : x ∈ r ++ [z] := by rw [e]; simp
  by_cases bx : ω ^ Q ≤ x
  · -- Case I
    have px : IsAddPrincipal x := by
      rcases List.mem_append.mp xm with h | h
      · exact epsP₃ (hr x h).1
      · rw [List.mem_singleton.mp h]; exact pz
    have cx : tsCandidate x (ω ^ Q) = [x * ω ^ Q] := by
      rw [tsCandidate, if_neg (not_lt.mpr bx)]
    rw [cx] at fit ⊢
    obtain ⟨y, w', ev, _, _, yb⟩ := invI ht hS W0 hTB gu pg mb eS2 px bx fit a pa h.le ag
    rw [ev]
    exact SeqLexLT.mid Pre yb w' []
  · -- Case II
    rw [not_le] at bx
    have xz : x ≠ z := fun q => absurd (q ▸ bz) (not_le.mpr bx)
    -- `x` is a reference entry, and everything before it is below it
    obtain ⟨post', z'', hpost⟩ : ∃ post' z'', post = post' ++ [z''] := by
      rcases List.eq_nil_or_concat post with h0 | ⟨p', z'', h0⟩
      · rw [h0] at e
        obtain ⟨_, q⟩ := List.append_singleton_inj.mp e
        exact absurd q.symm xz
      · exact ⟨p', z'', by rw [h0, List.concat_eq_append]⟩
    rw [hpost, show Pre ++ x :: (post' ++ [z'']) = (Pre ++ x :: post') ++ [z''] by simp] at e
    obtain ⟨er, _⟩ := List.append_singleton_inj.mp e
    have xr : x ∈ r := by rw [er]; simp
    obtain ⟨ex, tx, xB⟩ := hr x xr
    have hP : ∀ π ∈ Pre, π < x := by
      rw [er] at pw
      intro π hπ
      exact (List.pairwise_append.mp pw).2.2 π hπ x (by simp)
    have hx : IsE1 x := .inr ex
    have bux : ω ^ Q < infOp x := (bg.trans gu).trans_le (infOp_mono_le ht hx tx.le)
    have cx : tsCandidate x (ω ^ Q) = tsBase x (ω ^ Q) := by
      rw [tsCandidate, if_pos bx, tsBase_mult hx mb bx bux]
    rw [cx] at fit ⊢
    have IH : ∀ ξ, IsAddPrincipal ξ → x ≤ ξ → ξ < ω ^ Q →
        SeqLexLT (tsBase x ξ) (tsBase x (ω ^ Q)) :=
      fun ξ pξ xξ ξb => ih _ bg x hx pb (xξ.trans ξb.le) bux ξ pξ xξ ξb
    have IHx : ∀ ξ, IsAddPrincipal ξ → x < ξ → ξ < ω ^ Q → SeqLexLT [x] (tsBase x ξ) := by
      intro ξ pξ xξ ξb
      have k := ih ξ (ξb.trans bg) x hx pξ xξ.le (ξb.trans bux) x (epsP₃ ex) le_rfl xξ
      rwa [tsBase_self hx] at k
    rcases invII ht hS W0 hTB gu pg mb eS2 ex tx bx hP fit IH IHx a pa h.le ag with
      ⟨w', ev⟩ | ⟨ξ, ev, pξ, xξ, ξb, _⟩
    · rw [ev]
      obtain ⟨D1, Dw, ED, xD⟩ := tsBase_mult_head hx pb mb bx bux
      rw [ED]
      exact SeqLexLT.mid Pre xD w' Dw
    · rw [ev]
      exact SeqLexLT.append_left Pre (IH ξ pξ xξ.le ξb)

/-- **Lemma 3.22** (3.15 of [17]), in full: for `τ ∈ E₁` and `α < γ` in `[τ, τ^∞) ∩ P`,
`tsτ(α) <lex tsτ(γ)`. -/
theorem lemma_3_22_full {t a g : TSOrd} (ht : IsE1 t) (pa : IsAddPrincipal a)
    (pg : IsAddPrincipal g) (ta : t ≤ a) (d : a < g) (u : g < infOp t) :
    SeqLexLT (tsBase t a) (tsBase t g) :=
  lexBelow_all g t ht pg (ta.trans d.le) u a pa ta d

/-- The full base Lemma 3.22 in W16's format. -/
theorem baseLexMono_full : BaseLexMono fun _ => True :=
  fun _ _ _ ht _ _ px py l d u => lemma_3_22_full ht px py l d u

/-- **Lemma 3.22 for Def. 3.24** (unconditional): `ts : P → TS` is strictly `<lex`-increasing. -/
theorem tsExt_strictMono {a g : TSOrd} (pa : IsAddPrincipal a) (pg : IsAddPrincipal g)
    (d : a < g) : SeqLexLT (tsExt a) (tsExt g) :=
  tsExt_strictMono_lex baseLexMono_full pa pg d

/-- `ts` is injective on `P`. -/
theorem tsExt_injective {a g : TSOrd} (pa : IsAddPrincipal a) (pg : IsAddPrincipal g)
    (h : tsExt a = tsExt g) : a = g := by
  rcases lt_trichotomy a g with k | k | k
  · have := tsExt_strictMono pa pg k; rw [h] at this; exact absurd this (SeqLexLT.irrefl _)
  · exact k
  · have := tsExt_strictMono pg pa k; rw [h] at this; exact absurd this (SeqLexLT.irrefl _)

/-- `ts` reflects the order: `ts(α) <lex ts(γ) ↔ α < γ` on `P`. -/
theorem tsExt_lex_iff {a g : TSOrd} (pa : IsAddPrincipal a) (pg : IsAddPrincipal g) :
    SeqLexLT (tsExt a) (tsExt g) ↔ a < g := by
  refine ⟨fun h => ?_, tsExt_strictMono pa pg⟩
  rcases lt_trichotomy a g with k | rfl | k
  · exact k
  · exact absurd h (SeqLexLT.irrefl _)
  · exact absurd (h.trans (tsExt_strictMono pg pa k)) (SeqLexLT.irrefl _)

#print axioms principal_dvd_add_iff
#print axioms mul_absorb
#print axioms SeqLexLT.head_le
#print axioms SeqLexLT.headD_le
#print axioms tsCandidate_head_gt
#print axioms tsInsertRev_shape
#print axioms tsInsertRev_after
#print axioms tsJoin_pos
#print axioms tsJoin_neg
#print axioms tsJoin_after
#print axioms tsInsertRev_shift
#print axioms tsJoin_shift
#print axioms tsBase_mul_factor
#print axioms tsBase_mul_cand
#print axioms gData
#print axioms stepData
#print axioms join_lex_gt
#print axioms inv21
#print axioms invI
#print axioms invII
#print axioms lexBelow_all
#print axioms lemma_3_22_full
#print axioms baseLexMono_full
#print axioms tsExt_strictMono
#print axioms tsExt_injective
#print axioms tsExt_lex_iff
end LogicUnity.CrossRepo.Wilken2021
