import LogicUnity.TrackA.RawTransfer

/-!
# LogicUnity.TrackA.RawRank3

The raw-row link for patterns with rows `N`, `C`, `T`, second part (notes A-R27): the
transient rule for `M` (the completion step does nothing on these patterns), the cases,
and the rank theorems from Qi's literal rows.

* `M_pat3` — `M (pat3 x) = some (pat3 (M3 x))` for a whole-pattern term with a transient step.
* `case_pat3_trans` — and its case is `M`.
* `raw_of_U3` — the term rank relation `HasRankU3` is Qi's rank relation on the patterns.
* `raw_theorem_J3`, `raw_rank3` — `HasRankRaw (pat3 x) α ↔ α = t3 x` for `Top x`.
* `raw_rank3_range` — the ranks of these patterns, computed on the literal rows, are
  exactly the ordinals below `φ(ω, 0)`.
* `raw_rank_pEp` — Qi's `p_ep`, as literal rows, has rank `ε₀`.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal U3

/-! ### The completion step does nothing -/

theorem comp_nil (p : Pat) (i : ℕ) : comp p i [] = p := by simp [comp]

theorem chainXs_stop (q : Pat) {lo x : ℕ} (h : ¬ lo < x) : ∀ fuel : ℕ, chainXs q lo fuel x = [x]
  | 0 => rfl
  | f + 1 => by simp [chainXs, h]

/-- The completion set of a row is empty. -/
def Triv (q : Pat) (r : Row × ℕ) : Prop :=
  ((chainXs q (r.1.getD (r.2 - 1) 0) (r.1.getD r.2 0) (r.1.getD r.2 0)).drop 1).dropLast = []

theorem triv_root (q : Pat) (hq : q.getD 1 ([], 0) = ([0, 1, 2, 3], 1)) (j : ℕ) :
    Triv q ([0, 1, 2, j, j + 1], 2) := by
  have hz : fromEnd (q.getD (1 + 1 - 1) ([], 0)).1 3 = 1 := by
    show fromEnd (q.getD 1 ([], 0)).1 3 = 1
    rw [hq]; rfl
  show ((if 1 < 1 + 1 then (1 + 1) :: chainXs q 1 1 (fromEnd (q.getD (1 + 1 - 1) ([], 0)).1 3)
    else [1 + 1]).drop 1).dropLast = []
  rw [if_pos (by norm_num), hz, chainXs_stop q (lt_irrefl 1)]
  rfl

theorem triv_T (q : Pat) {u v c j : ℕ} (hvc : v < c)
    (hq : q.getD (c - 1) ([], 0) = ([u, v, c, c + 1], 1)) : Triv q ([u, v, c, j, j + 1], 2) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hz : fromEnd (q.getD (c' + 1 - 1) ([], 0)).1 3 = v := by rw [hq]; rfl
  show ((if v < c' + 1 then (c' + 1) :: chainXs q v c' (fromEnd (q.getD (c' + 1 - 1) ([], 0)).1 3)
    else [c' + 1]).drop 1).dropLast = []
  rw [if_pos hvc, hz, chainXs_stop q (lt_irrefl v)]
  rfl

theorem fullcomp_triv {q : Pat} {k : ℕ} {r : Row × ℕ} (hr : q[k]? = some r) (ht : Triv q r) :
    fullcomp q (k + 1) = q := by
  obtain ⟨s, l⟩ := r
  have ht' : ((chainXs q (s.getD (l - 1) 0) (s.getD l 0) (s.getD l 0)).drop 1).dropLast = [] := ht
  unfold fullcomp
  simp only [Nat.add_sub_cancel]
  rw [hr]
  show comp q (k + 1) ((chainXs q (s.getD (l - 1) 0) (s.getD l 0) (s.getD l 0)).drop 1).dropLast = q
  rw [ht', comp_nil]

/-- If every suitable row of `p.Copied` has an empty completion set, `p.M = p.Copied`. -/
theorem M_of_triv {p q : Pat} (hc : copied p = some q)
    (ht : ∀ r ∈ q, suitable r.1 = true → Triv q r) : M p = some q := by
  have key : ∀ ks : List ℕ, (∀ k ∈ ks, k < q.length ∧ suitable (q.getD k ([], 0)).1 = true) →
      ks.foldl (fun acc k => fullcomp acc (k + 1)) q = q := by
    intro ks
    induction ks with
    | nil => intro _; rfl
    | cons k ks ih =>
      intro h
      obtain ⟨hk, hsu⟩ := h k (by simp)
      have e : q[k]? = some (q.getD k ([], 0)) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have hmem : q.getD k ([], 0) ∈ q := List.mem_of_getElem? e
      rw [List.foldl_cons, fullcomp_triv e (ht _ hmem hsu)]
      exact ih fun k' hk' => h k' (by simp [hk'])
  unfold M
  rw [hc]
  show some (((List.range q.length).reverse.filter
    (fun k => suitable (q.getD k ([], 0)).1)).foldl (fun acc k => fullcomp acc (k + 1)) q) = some q
  rw [key]
  intro k hk
  rw [List.mem_filter, List.mem_reverse, List.mem_range] at hk
  exact hk

theorem getD_len {α : Type} (l : List α) (x : α) (tl : List α) (d : α) {n : ℕ}
    (h : n = l.length) : (l ++ x :: tl).getD n d = x := by
  subst h; simp

theorem getD_one_base (Y : Pat) : (base ++ Y).getD 1 ([], 0) = ([0, 1, 2, 3], 1) := rfl

/-- Every suitable row of a well-formed term has an empty completion set, in any pattern
that contains it after the base rows (and, for a limit forest, after its continuation
row). -/
theorem triv_enc3 (x : U3) :
    (Ok x → ∀ (pre' rest : Pat) (a u i : ℕ), (base ++ pre').length + 1 = i → a < i →
      ∀ r ∈ enc3 x a u 0 i, suitable r.1 = true →
        Triv (base ++ pre' ++ enc3 x a u 0 i ++ rest) r) ∧
    (OkF x → ∀ (pre' rest : Pat) (c u v : ℕ), (base ++ pre').length + 1 = c → v < c →
      ∀ r ∈ enc3 x c u v (c + 1), suitable r.1 = true →
        Triv (base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc3 x c u v (c + 1) ++ rest)) r) := by
  induction x with
  | nil =>
    exact ⟨fun _ _ _ _ _ _ _ _ r hr => by simp [enc3] at hr,
      fun _ _ _ _ _ _ _ _ r hr => by simp [enc3] at hr⟩
  | child init k ihi ihk =>
    refine ⟨fun hx pre' rest a u i hpre hai r hr hsu => ?_,
      fun hx pre' rest c u v hpre hvc r hr hsu => ?_⟩
    · have hinit : Ok init := by
        cases hx with
        | child h _ => exact h
      have hk : Ok k := by
        cases hx with
        | child _ h => exact h
      simp only [enc3, List.mem_append, List.mem_cons] at hr
      rcases hr with hr | rfl | hr
      · have e : base ++ pre' ++ enc3 (.child init k) a u 0 i ++ rest
            = base ++ pre' ++ enc3 init a u 0 i
              ++ (nodeRow a (i + size3 init)
                :: enc3 k (i + size3 init) a 0 (i + size3 init + 1) ++ rest) := by
          simp [enc3, List.append_assoc]
        rw [e]
        exact ihi.1 hinit pre' _ a u i hpre hai r hr hsu
      · by_cases ha : a = 0
        · subst ha
          have e : nodeRow 0 (i + size3 init)
              = (([0, 1, 2, i + size3 init, i + size3 init + 1] : Row), 2) := rfl
          rw [e]
          exact triv_root _ (by simp only [List.append_assoc]; exact getD_one_base _) _
        · have e : nodeRow a (i + size3 init)
              = (([0, 1, 2, a, i + size3 init, i + size3 init + 1] : Row), 3) := by
            unfold nodeRow; rw [if_neg ha]
          rw [e] at hsu
          simp [suitable] at hsu
      · have e : base ++ pre' ++ enc3 (.child init k) a u 0 i ++ rest
            = base ++ (pre' ++ enc3 init a u 0 i ++ [nodeRow a (i + size3 init)])
              ++ enc3 k (i + size3 init) a 0 (i + size3 init + 1) ++ rest := by
          simp [enc3, List.append_assoc]
        rw [e]
        exact ihk.1 hk _ rest _ a _
          (by simp only [List.length_append, length_enc3, List.length_singleton] at hpre ⊢; omega)
          (by omega) r hr hsu
    · have hinit : OkF init := by
        cases hx with
        | root h _ => exact h
      have hk : Ok k := by
        cases hx with
        | root _ h => exact h
      simp only [enc3, List.mem_append, List.mem_cons] at hr
      rcases hr with hr | rfl | hr
      · have e : base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc3 (.child init k) c u v (c + 1) ++ rest)
            = base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc3 init c u v (c + 1)
              ++ (nodeRow c (c + 1 + size3 init)
                :: enc3 k (c + 1 + size3 init) c 0 (c + 1 + size3 init + 1) ++ rest)) := by
          simp [enc3, List.append_assoc]
        rw [e]
        exact ihi.2 hinit pre' _ c u v hpre hvc r hr hsu
      · have hc0 : c ≠ 0 := by omega
        have e : nodeRow c (c + 1 + size3 init)
            = (([0, 1, 2, c, c + 1 + size3 init, c + 1 + size3 init + 1] : Row), 3) := by
          unfold nodeRow; rw [if_neg hc0]
        rw [e] at hsu
        simp [suitable] at hsu
      · have e : base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc3 (.child init k) c u v (c + 1) ++ rest)
            = base ++ (pre' ++ ([u, v, c, c + 1], 1) :: (enc3 init c u v (c + 1)
                ++ [nodeRow c (c + 1 + size3 init)]))
              ++ enc3 k (c + 1 + size3 init) c 0 (c + 1 + size3 init + 1) ++ rest := by
          simp [enc3, List.append_assoc]
        rw [e]
        exact ihk.1 hk _ rest _ c _
          (by simp only [List.length_append, length_enc3, List.length_cons,
            List.length_nil] at hpre ⊢; omega)
          (by omega) r hr hsu
  | unit init l ihi ihl =>
    refine ⟨fun hx pre' rest a u i hpre hai r hr hsu => ?_, fun hx => by cases hx⟩
    have hinit : Ok init := by
      cases hx with
      | unit h _ => exact h
    have hl : OkF l := by
      cases hx with
      | unit _ h => exact h
    simp only [enc3, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · have e : base ++ pre' ++ enc3 (.unit init l) a u 0 i ++ rest
          = base ++ pre' ++ enc3 init a u 0 i
            ++ (([u, a, i + size3 init, i + size3 init + 1], 1)
              :: enc3 l (i + size3 init) u a (i + size3 init + 1) ++ rest) := by
        simp [enc3, List.append_assoc]
      rw [e]
      exact ihi.1 hinit pre' _ a u i hpre hai r hr hsu
    · simp [suitable] at hsu
    · have e : base ++ pre' ++ enc3 (.unit init l) a u 0 i ++ rest
          = base ++ (pre' ++ enc3 init a u 0 i)
            ++ ([u, a, i + size3 init, i + size3 init + 1], 1)
              :: (enc3 l (i + size3 init) u a (i + size3 init + 1) ++ rest) := by
        simp [enc3, List.append_assoc]
      rw [e]
      exact ihl.2 hl _ rest _ u a
        (by simp only [List.length_append, length_enc3] at hpre ⊢; omega) (by omega) r hr hsu
  | tr init ihi =>
    refine ⟨fun hx => (by cases hx), fun hx pre' rest c u v hpre hvc r hr hsu => ?_⟩
    have hinit : OkF init := by
      cases hx with
      | tr h => exact h
    simp only [enc3, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with hr | rfl
    · have e : base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc3 (.tr init) c u v (c + 1) ++ rest)
          = base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc3 init c u v (c + 1)
            ++ (([u, v, c, c + 1 + size3 init, c + 1 + size3 init + 1], 2) :: rest)) := by
        simp [enc3, List.append_assoc]
      rw [e]
      exact ihi.2 hinit pre' _ c u v hpre hvc r hr hsu
    · exact triv_T _ hvc (getD_len _ _ _ _ (by omega))

theorem good_pat3 {y : U3} (hy : Ok y) :
    ∀ r ∈ pat3 y, suitable r.1 = true → Triv (pat3 y) r := by
  intro r hr hsu
  have e : pat3 y = base ++ [] ++ enc3 y 0 0 0 3 ++ [] := by simp [pat3]
  rw [e]
  rw [pat3, List.mem_append] at hr
  rcases hr with hr | hr
  · exfalso
    simp only [base, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> simp [suitable] at hsu
  · exact (triv_enc3 y).1 hy [] [] 0 0 3 rfl (by norm_num) r hr hsu

/-- **The transient rule on patterns**: `M` is the term rule `M3`. -/
theorem M_pat3 {x : U3} (hx : Top x) (hs : steps3 x ≠ 0) :
    M (pat3 x) = some (pat3 (M3 x)) :=
  M_of_triv (copied_pat3 hx hs) (good_pat3 ((ok_M3 x).1 hx.ok))

/-! ### The case of a pattern with a transient step -/

/-- The last row of a term with a transient step is a continuation or transfer row. -/
theorem enc3_last_trans (x : U3) :
    (Ok x → steps3 x ≠ 0 → ∀ (a u i : ℕ), a ≠ 0 → u ≠ 0 → 0 < i →
      ∃ (X : Pat) (s : Row) (l : ℕ), enc3 x a u 0 i = X ++ [(s, l)] ∧ s.take 3 ≠ [0, 1, 2]) ∧
    (OkF x → steps3 x ≠ 0 → ∀ (c u v i : ℕ), c ≠ 0 → 0 < i →
      ∃ (X : Pat) (s : Row) (l : ℕ), enc3 x c u v i = X ++ [(s, l)] ∧ s.take 3 ≠ [0, 1, 2]) := by
  induction x with
  | nil => exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | tr _ _ => exact ⟨fun h => (by cases h), fun _ h => absurd rfl h⟩
  | child init k _ ihk =>
    refine ⟨fun hx hs a u i ha hu hi => ?_, fun hx hs c u v i hc hi => ?_⟩
    · have hk : Ok k := by
        cases hx with
        | child _ h => exact h
      obtain ⟨X, s, l, h, hne⟩ := ihk.1 hk hs (i + size3 init) a (i + size3 init + 1)
        (by omega) ha (by omega)
      exact ⟨enc3 init a u 0 i ++ nodeRow a (i + size3 init) :: X, s, l, by
        rw [enc3, h]; simp [List.append_assoc], hne⟩
    · have hk : Ok k := by
        cases hx with
        | root _ h => exact h
      obtain ⟨X, s, l, h, hne⟩ := ihk.1 hk hs (i + size3 init) c (i + size3 init + 1)
        (by omega) hc (by omega)
      exact ⟨enc3 init c u v i ++ nodeRow c (i + size3 init) :: X, s, l, by
        rw [enc3, h]; simp [List.append_assoc], hne⟩
  | unit init l _ ihl =>
    refine ⟨fun hx hs a u i ha hu hi => ?_, fun hx => by cases hx⟩
    have hl : OkF l := by
      cases hx with
      | unit _ h => exact h
    cases l with
    | nil =>
      exact ⟨enc3 init a u 0 i, [u, a, i + size3 init, i + size3 init + 1], 1, by simp [enc3],
        by intro h; simp at h; omega⟩
    | tr l' =>
      exact ⟨enc3 init a u 0 i ++ ([u, a, i + size3 init, i + size3 init + 1], 1)
          :: enc3 l' (i + size3 init) u a (i + size3 init + 1),
        [u, a, i + size3 init, i + size3 init + 1 + size3 l', i + size3 init + 1 + size3 l' + 1],
        2, by simp [enc3, List.append_assoc], by intro h; simp at h; omega⟩
    | unit _ _ => cases hl
    | child l' d =>
      obtain ⟨X, s, l2, h, hne⟩ := ihl.2 hl hs (i + size3 init) u a (i + size3 init + 1)
        (by omega) (by omega)
      exact ⟨enc3 init a u 0 i ++ ([u, a, i + size3 init, i + size3 init + 1], 1) :: X, s, l2, by
        rw [enc3, h]; simp [List.append_assoc], hne⟩

theorem case_pat3_trans {x : U3} (hx : Top x) (hs : steps3 x ≠ 0) : case (pat3 x) = .M := by
  have hcop : copied (pat3 x) ≠ none := by rw [copied_pat3 hx hs]; simp
  cases hx with
  | nil => exact absurd rfl hs
  | @child init k hinit hk =>
    cases hk with
    | nil => exact absurd rfl hs
    | @child i' k' hi' hk' =>
      obtain ⟨X, s, l, h, hne⟩ := (enc3_last_trans k').1 hk' hs
        (3 + size3 init + 1 + size3 i') (3 + size3 init) (3 + size3 init + 1 + size3 i' + 1)
        (by omega) (by omega) (by omega)
      have e : pat3 (.child init (.child i' k'))
          = (base ++ (enc3 init 0 0 0 3 ++ nodeRow 0 (3 + size3 init)
              :: (enc3 i' (3 + size3 init) 0 0 (3 + size3 init + 1)
                ++ nodeRow (3 + size3 init) (3 + size3 init + 1 + size3 i') :: X))) ++ [(s, l)] := by
        simp [pat3, enc3, h, List.append_assoc]
      have hl : (base ++ (enc3 init 0 0 0 3 ++ nodeRow 0 (3 + size3 init)
              :: (enc3 i' (3 + size3 init) 0 0 (3 + size3 init + 1)
                ++ nodeRow (3 + size3 init) (3 + size3 init + 1 + size3 i') :: X))).length ≠ 1 := by
        simp [base]
      unfold case
      rw [if_neg hcop]
      rw [e] at hcop ⊢
      rw [if_neg (by simp [base]), kind_concat hl, if_neg (fun h => hne h.1),
        if_neg (fun h => hne h.1)]

/-! ### Whole-pattern terms are closed under the rules -/

theorem mid_rep3 {i c : U3} (hi : Mid i) (hc : Ok c) : ∀ n : ℕ, Mid (rep3 n i c)
  | 0 => hi
  | n + 1 => Mid.child (mid_rep3 hi hc n) hc

theorem top_rep3 {i c : U3} (hi : Top i) (hc : Mid c) : ∀ n : ℕ, Top (rep3 n i c)
  | 0 => hi
  | n + 1 => Top.child (top_rep3 hi hc n) hc

theorem mid_M3 {k : U3} (h : Mid k) : Mid (M3 k) := by
  cases h with
  | nil => exact Mid.nil
  | child hi hk => exact Mid.child hi ((ok_M3 _).1 hk)

theorem top_M3 {x : U3} (h : Top x) : Top (M3 x) := by
  cases h with
  | nil => exact Top.nil
  | child hi hk => exact Top.child hi (mid_M3 hk)

theorem mid_E3 (m : ℕ) {k : U3} (h : Mid k) : Mid (E3 m k) := by
  cases h with
  | nil => exact Mid.nil
  | @child i' k' hi hk =>
    cases k' with
    | nil => exact hi
    | child c' d =>
      cases d with
      | nil =>
        cases hk with
        | child hc' _ => exact mid_rep3 hi hc' _
      | child _ _ => exact Mid.child hi ((ok_E3 m _).1 hk)
      | unit _ _ => exact Mid.child hi ((ok_E3 m _).1 hk)
      | tr _ => exact Mid.child hi ((ok_E3 m _).1 hk)
    | unit _ _ => exact Mid.child hi ((ok_E3 m _).1 hk)
    | tr _ => cases hk

theorem top_E3 (m : ℕ) {x : U3} (h : Top x) : Top (E3 m x) := by
  cases h with
  | nil => exact Top.nil
  | @child i k hi hk =>
    cases k with
    | nil => exact hi
    | child c' d =>
      cases d with
      | nil =>
        cases hk with
        | child hc' _ => exact top_rep3 hi hc' _
      | child _ _ => exact Top.child hi (mid_E3 m hk)
      | unit _ _ => exact Top.child hi (mid_E3 m hk)
      | tr _ => exact Top.child hi (mid_E3 m hk)
    | unit _ _ => cases hk
    | tr _ => cases hk

/-! ### The rank theorems from the literal rows -/

/-- The term rank relation is Qi's rank relation on the patterns. -/
theorem raw_of_U3 {x : U3} {α : Ordinal.{0}} (h : HasRankU3 x α) :
    Top x → HasRankRaw (pat3 x) α := by
  induction h with
  | nil => intro _; exact HasRankRaw.zero rfl
  | @succ i α _ ih =>
    intro hx
    have hi : Top i := by
      cases hx with
      | child hi _ => exact hi
    have e : pat3 (.child i .nil) = base ++ enc3 i 0 0 0 3 ++ [nodeRow 0 (3 + size3 i)] := by
      simp [pat3, enc3, List.append_assoc]
    refine HasRankRaw.succ ?_ ?_
    · rw [e, case_node]; rfl
    · rw [e, List.dropLast_concat]; exact ih hi
  | @trans x α hs _ ih =>
    intro hx
    exact HasRankRaw.trans (case_pat3_trans hx hs) (M_pat3 hx hs) (ih (top_M3 hx))
  | @lim x hl f _ ih =>
    intro hx
    exact HasRankRaw.lim f (fun m => pat3 (E3 (m + 1) x)) (case_pat3_lim hx.ok hl)
      (fun m => E_pat3 (m + 1) hx.ok hl) (fun m => ih m (top_E3 (m + 1) hx))

/-- **Theorem J for transfer rows, from Qi's literal rows.** -/
theorem raw_theorem_J3 {x : U3} (hx : Top x) : HasRankRaw (pat3 x) (t3 x) :=
  raw_of_U3 (theorem_J3 hx.ok) hx

/-- Qi's rank of a pattern with rows `N`, `C`, `T` is exactly the operator valuation. -/
theorem raw_rank3 {x : U3} (hx : Top x) (α : Ordinal.{0}) :
    HasRankRaw (pat3 x) α ↔ α = t3 x :=
  ⟨fun h => hasRankRaw_unique h (raw_theorem_J3 hx), fun h => h ▸ raw_theorem_J3 hx⟩

/-- **The ranks of the patterns with rows `N`, `C`, `T`, computed by Qi's operations on
the literal rows, are exactly the ordinals below `φ(ω, 0)`.** -/
theorem raw_rank3_range (α : Ordinal.{0}) :
    (∃ x : U3, Top x ∧ HasRankRaw (pat3 x) α) ↔ α < veblen ω 0 :=
  ⟨fun ⟨x, hx, h⟩ => by rw [(raw_rank3 hx α).1 h]; exact t3_lt_phiOmega hx.ok,
    fun h => by
      obtain ⟨x, hx, e⟩ := top_surjective α h
      exact ⟨x, hx, e ▸ raw_theorem_J3 hx⟩⟩

/-- `p_ep` with `k` transfer rows before its limit row has rank `φ(k+1, 0)` under Qi's
operations on its literal rows. -/
theorem raw_rank_theta (k : ℕ) : HasRankRaw (pat3 (theta k)) (veblen ((k : Ordinal.{0}) + 1) 0) := by
  rw [← t3_theta]; exact raw_theorem_J3 (top_theta k)

/-- **Qi's pattern `p_ep`, as the literal rows of his paper, has rank `ε₀`.** -/
theorem raw_rank_pEp :
    HasRankRaw [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
      ([3, 4, 5, 6], 1), ([0, 1, 2, 5, 6, 7], 3)] (veblen 1 0) := by
  have e : pat3 (theta 0) = [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1), ([0, 1, 2, 5, 6, 7], 3)] := by decide
  have h := raw_rank_theta 0
  rw [e] at h
  simpa using h

end LogicUnity.TrackA.Raw

#print axioms LogicUnity.TrackA.Raw.M_pat3
#print axioms LogicUnity.TrackA.Raw.raw_theorem_J3
#print axioms LogicUnity.TrackA.Raw.raw_rank3_range
#print axioms LogicUnity.TrackA.Raw.raw_rank_pEp
