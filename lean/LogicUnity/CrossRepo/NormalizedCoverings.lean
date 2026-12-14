import LogicUnity.CrossRepo.PatternCoverings

/-!
# LogicUnity.CrossRepo.NormalizedCoverings

Rank monotonicity of the realization covering on normalized patterns (I-1 component 5;
draft `tracks/A-reflection-algebra/notes/drafts/I1-NORMALIZED-COVERINGS-draft.md`, script
`tracks/A-reflection-algebra/code/i1_normalized_coverings.py`).

* `rank_X` — the first hereditarily normalized pattern that is not a forest,
  `(0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2 (0,1,2,4,5)/2 (0,1,2,3,5,6)/3`, has rank `ω`:
  its `E(m)` is the forest pattern of `2 ^ (m+1)` roots.
* `prefix_mono` — for any class `C` of patterns closed under deletion of the last row and
  under the `E`-terms of its limit members, none of whose members is in Qi's transient
  (`M`) case, rank is monotone under prefixes.
* `HN` — hereditarily normalized patterns: every row above the base is a root row
  `(0,1,2,i,i+1)/2` or a limit row `(0,1,2,u,i,i+1)/3` (`3 ≤ u ≤ i-1`).  `HN` is such a
  class (`hn_dropLast`, `hn_E`, `hn_case`), so `hn_prefix_mono`.
* `hn_covers_prefix` — between `HN` patterns the realization covering `Covers` is exactly
  the prefix relation; hence `hn_covers_rank_mono`: **`Covers` is rank-monotone on
  hereditarily normalized patterns** (whenever both ranks exist).
* `noM_prefix_mono` — prefix monotonicity for every pattern none of whose recursion
  descendants (deletions and `E`-terms) is transient.
* `lrn_not_rank_monotone` — last-row normalization is not enough: five rows, both ending in
  a root, rank `ω ^ ω + 1` covers into rank `1` (`P₂`, `Q₁` of `PatternCoverings` plus a
  root).
* `noM_covers_not_rank_monotone` — nor is the absence of transient steps: seven rows, rank
  `ω ^ ω` covers into rank `ω`, the image row being a non-copyable (deleted) row.
-/

namespace LogicUnity.CrossRepo.NormalizedCoverings

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PatternCoverings

/-! ### The first non-forest hereditarily normalized pattern -/

/-- Two roots, then a limit row pointing back to the first root. -/
def X : Pat := base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([0, 1, 2, 4, 5] : Row), 2),
  (([0, 1, 2, 3, 5, 6] : Row), 3)]

theorem X_dropLast : base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([0, 1, 2, 4, 5] : Row), 2)]
    = base ++ enc (F.rep 2 .nil .nil) 0 3 := by decide

theorem E_X (m : ℕ) : E X m = some (pat (F.rep (2 * 2 ^ m) .nil .nil)) := by
  have e : X = (base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([0, 1, 2, 4, 5] : Row), 2)]) ++
      [(([0, 1, 2, 3, 5, 6] : Row), 3)] := by simp [X]
  rw [e, E_concat, X_dropLast]
  have h3 : fromEnd [0, 1, 2, 3, 5, 6] 3 = 3 := rfl
  rw [h3, Eiter_block (pre := base) (c := .nil) (p := 0) (a := 3) rfl le_rfl (by norm_num) m 2]
  rfl

theorem o_rep_roots (n : ℕ) : (F.rep n .nil .nil).o = n := by
  rw [F.o_rep]; simp [F.o]

/-- **The pattern `X` has rank `ω`.** -/
theorem rank_X : HasRankRaw X ω := by
  have h := HasRankRaw.lim (p := X) (fun m => ((2 * 2 ^ (m + 1) : ℕ) : Ordinal.{0}))
    (fun m => pat (F.rep (2 * 2 ^ (m + 1)) .nil .nil)) (by decide) (fun m => E_X (m + 1))
    (fun m => by have := raw_theorem_O (F.rep (2 * 2 ^ (m + 1)) .nil .nil)
                 rwa [o_rep_roots] at this)
  have hs : (⨆ m : ℕ, ((2 * 2 ^ (m + 1) : ℕ) : Ordinal.{0})) = ω := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => (natCast_lt_omega0 _).le
    · rw [omega0_le]
      intro n
      refine le_trans ?_ (Ordinal.le_iSup _ n)
      have : n ≤ 2 * 2 ^ (n + 1) := by
        have := Nat.lt_two_pow_self (n := n + 1)
        omega
      exact_mod_cast this
  rwa [hs] at h

/-! ### Prefix monotonicity for classes without transient steps -/

theorem case_zero_length {Q : Pat} (h : case Q = .zero) : Q.length = 2 := by
  unfold case at h
  by_contra hn
  rw [if_neg hn] at h
  split_ifs at h
  unfold kind at h
  rw [if_neg hn] at h
  split at h
  · cases h
  · split_ifs at h

theorem prefix_dropLast {P Q : Pat} (h : P <+: Q) : P = Q ∨ P <+: Q.dropLast := by
  rcases Q.eq_nil_or_concat with hQ | ⟨L, b, hQ⟩
  · subst hQ; exact Or.inl (List.prefix_nil.1 h)
  · subst hQ
    rw [List.concat_eq_append] at h ⊢
    rw [List.dropLast_concat]
    exact List.prefix_concat_iff.1 h

theorem optMap_map_append {α : Type} {f : α → Option (Row × ℕ)} {l : List α} {A r : Pat}
    (h : Option.map (A ++ ·) (optMap f l) = some r) : A <+: r := by
  cases e : optMap f l with
  | none => rw [e] at h; cases h
  | some y => rw [e] at h; cases h; exact List.prefix_append _ _

theorem copied_prefix {p r : Pat} (h : copied p = some r) : p.dropLast <+: r := by
  unfold copied at h
  split_ifs at h
  split at h
  · cases h
  · unfold copiedWith at h
    split_ifs at h
    exact optMap_map_append h

theorem Eiter_prefix (a : ℕ) : ∀ (m : ℕ) (q r : Pat), Eiter a m q = some r → q <+: r
  | 0, q, r, h => by cases h; exact List.prefix_refl _
  | m + 1, q, r, h => by
    change (Estep a q).bind (Eiter a m) = some r at h
    cases e : Estep a q with
    | none => rw [e] at h; cases h
    | some q' =>
      rw [e] at h
      have h1 : q <+: q' := by
        have := copied_prefix (show copied _ = some q' from e)
        simpa using this
      exact h1.trans (Eiter_prefix a m q' r h)

theorem E_prefix {Q r : Pat} {m : ℕ} (h : E Q m = some r) : Q.dropLast <+: r := by
  unfold E at h
  split at h
  · cases h
  · exact Eiter_prefix _ _ _ _ h

/-- **Prefix monotonicity.**  Let `C` be closed under deleting the last row (of a pattern
that is not the base) and under the `E`-terms of its limit members, and let no member of
`C` be in the transient case.  Then for `Q ∈ C`, every prefix `P` of `Q` (with at least
the two base rows) has rank at most the rank of `Q`. -/
theorem prefix_mono {C : Pat → Prop}
    (hdrop : ∀ Q, C Q → case Q ≠ .zero → C Q.dropLast)
    (hE : ∀ Q m q, C Q → case Q = .limit → E Q (m + 1) = some q → C q)
    (hM : ∀ Q, C Q → case Q ≠ .M)
    {Q : Pat} {β : Ordinal.{0}} (hQ : HasRankRaw Q β) :
    C Q → ∀ {P : Pat} {α : Ordinal.{0}}, P <+: Q → 2 ≤ P.length → HasRankRaw P α → α ≤ β := by
  induction hQ with
  | @zero Q hc =>
    intro _ P α hPQ hP hα
    have hl := case_zero_length hc
    have : P = Q := List.IsPrefix.eq_of_length hPQ (by have := hPQ.length_le; omega)
    subst this
    exact (hasRankRaw_unique hα (HasRankRaw.zero hc)).le
  | @del Q β hc hd ih =>
    intro hC P α hPQ hP hα
    rcases prefix_dropLast hPQ with e | h
    · subst e; exact (hasRankRaw_unique hα (HasRankRaw.del hc hd)).le
    · exact ih (hdrop Q hC (by rw [hc]; decide)) h hP hα
  | @succ Q β hc hd ih =>
    intro hC P α hPQ hP hα
    rcases prefix_dropLast hPQ with e | h
    · subst e; exact (hasRankRaw_unique hα (HasRankRaw.succ hc hd)).le
    · exact (ih (hdrop Q hC (by rw [hc]; decide)) h hP hα).trans (Order.le_succ β)
  | @lim Q f q hc hq hf ih =>
    intro hC P α hPQ hP hα
    rcases prefix_dropLast hPQ with e | h
    · subst e; exact (hasRankRaw_unique hα (HasRankRaw.lim f q hc hq hf)).le
    · have h0 : P <+: q 0 := h.trans (E_prefix (hq 0))
      exact (ih 0 (hE Q 0 (q 0) hC hc (hq 0)) h0 hP hα).trans (Ordinal.le_iSup f 0)
  | @trans Q q' β hc _ _ _ =>
    intro hC
    exact absurd hc (hM Q hC)

/-! ### Hereditarily normalized patterns -/

/-- **Hereditarily normalized**: the base, then at every index `k ≥ 2` (row `k+1`) a root
row or a limit row `nodeRow u (k+1)` pointing back to a row `3 ≤ u ≤ k`. -/
def HN (Q : Pat) : Prop :=
  2 ≤ Q.length ∧ Q.take 2 = base ∧
    ∀ k (hk : k < Q.length), 2 ≤ k → ∃ u, (u = 0 ∨ (3 ≤ u ∧ u ≤ k)) ∧ Q[k] = nodeRow u (k + 1)

theorem hn_low {Q : Pat} (h : HN Q) {k : ℕ} (hk : k < Q.length) (h2 : k < 2) :
    Q[k] = base[k]'(by simp [base]; omega) := by
  have e : (Q.take 2)[k]'(by simp; omega) = Q[k] := List.getElem_take
  rw [← e]; simp only [h.2.1]

theorem hn_entries {Q : Pat} (h : HN Q) {r : Row × ℕ} (hr : r ∈ Q) {x : ℕ} (hx : x ∈ r.1) :
    x ≤ Q.length + 1 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
  by_cases h2 : k < 2
  · rw [hn_low h hk h2] at hx
    have := h.1
    interval_cases k <;> simp [base] at hx <;> omega
  · obtain ⟨u, hu, e⟩ := h.2.2 k hk (by omega)
    rw [e] at hx
    unfold nodeRow at hx
    split_ifs at hx <;> simp at hx <;> omega

theorem hn_split {Q : Pat} (h : HN Q) (h3 : 3 ≤ Q.length) :
    ∃ X u, (u = 0 ∨ (3 ≤ u ∧ u < Q.length)) ∧ Q = base ++ X ++ [nodeRow u Q.length] := by
  obtain ⟨u, hu, e⟩ := h.2.2 (Q.length - 1) (by omega) (by omega)
  refine ⟨Q.dropLast.drop 2, u, by omega, ?_⟩
  have hne : Q ≠ [] := by intro h0; simp [h0] at h3
  have hd : Q.dropLast.take 2 = base := by
    rw [List.dropLast_eq_take, List.take_take, show min 2 (Q.length - 1) = 2 by omega, h.2.1]
  have hl : Q.getLast hne = nodeRow u Q.length := by
    rw [List.getLast_eq_getElem, e]; congr 1; omega
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [hl, ← hd, List.take_append_drop]

theorem case_length2 {Q : Pat} (h : Q.length = 2) : case Q = .zero := by
  unfold case; rw [if_pos h]

theorem hn_case {Q : Pat} (h : HN Q) : case Q ≠ .M := by
  by_cases h2 : Q.length = 2
  · rw [case_length2 h2]; decide
  · obtain ⟨X, u, _, e⟩ := hn_split h (by have := h.1; omega)
    rw [e, case_node]
    split_ifs <;> decide

theorem hn_dropLast {Q : Pat} (h : HN Q) (hc : case Q ≠ .zero) : HN Q.dropLast := by
  have h3 : 3 ≤ Q.length := by
    have := h.1
    by_contra hn
    exact hc (case_length2 (by omega))
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [List.dropLast_eq_take, List.take_take, show min 2 (Q.length - 1) = 2 by omega, h.2.1]
  · intro k hk h2
    have hk' : k < Q.length := by simp at hk; omega
    obtain ⟨u, hu, e⟩ := h.2.2 k hk' h2
    exact ⟨u, hu, by rw [List.getElem_dropLast]; exact e⟩

/-- One round of `E` on a hereditarily normalized pattern: the rows from `a` on are copied,
shifted by `d = n + 1 - a`. -/
theorem hn_Estep {q : Pat} (h : HN q) {a : ℕ} (ha : 3 ≤ a) (hal : a ≤ q.length) :
    Estep a q = some (q ++ (q.drop (a - 1)).map (shRow a (q.length + 1 - a))) := by
  set d := q.length + 1 - a with hd
  have hmap : optMap (fun r : Row × ℕ =>
      (ap r.1 [a, q.length + 1, q.length + 2] 1).map (fun s => (s, r.2))) (q.drop (a - 1))
        = some ((q.drop (a - 1)).map (shRow a d)) := by
    have e1 : q.length + 1 = a + d := by omega
    have e2 : q.length + 2 = a + d + 1 := by omega
    rw [e1, e2]
    apply optMap_eq_map
    intro r hr
    rw [ap_shift (by omega) (fun y hy => by
      have := hn_entries h (List.mem_of_mem_drop hr) hy
      omega)]
    rfl
  have hc := copied_snoc (pre := q.take (a - 1)) (blk := q.drop (a - 1)) (a := a)
    (n := q.length) (by simp; omega) (by simp; omega) h.1 hmap
  rw [List.take_append_drop] at hc
  exact hc

theorem hn_Estep_hn {q : Pat} (h : HN q) {a : ℕ} (ha : 3 ≤ a) (hal : a ≤ q.length) :
    HN (q ++ (q.drop (a - 1)).map (shRow a (q.length + 1 - a))) := by
  set d := q.length + 1 - a with hd
  refine ⟨by simp; have := h.1; omega, ?_, ?_⟩
  · rw [List.take_append_of_le_length h.1, h.2.1]
  · intro k hk h2
    by_cases hkq : k < q.length
    · rw [List.getElem_append_left hkq]
      exact h.2.2 k hkq h2
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_map, List.getElem_drop]
      have hk2 : k < q.length + (q.length - (a - 1)) := by simpa using hk
      obtain ⟨v, hv, e⟩ := h.2.2 (a - 1 + (k - q.length)) (by omega) (by omega)
      rw [e, shRow_nodeRow ha (by omega)]
      refine ⟨sh a d v, ?_, ?_⟩
      · unfold sh
        rcases hv with hv | hv
        · left; rw [if_pos (by omega)]; exact hv
        · right; split_ifs <;> omega
      · congr 1; omega

theorem hn_Eiter {a : ℕ} (ha : 3 ≤ a) : ∀ (m : ℕ) (q r : Pat), HN q → a ≤ q.length →
    Eiter a m q = some r → HN r
  | 0, q, r, h, _, e => by cases e; exact h
  | m + 1, q, r, h, hal, e => by
    change (Estep a q).bind (Eiter a m) = some r at e
    rw [hn_Estep h ha hal] at e
    exact hn_Eiter ha m _ r (hn_Estep_hn h ha hal) (by simp; omega) e

theorem hn_E {Q : Pat} (h : HN Q) (hc : case Q = .limit) {m : ℕ} {q : Pat}
    (e : E Q m = some q) : HN q := by
  have h3 : 3 ≤ Q.length := by
    by_contra hn
    have := h.1
    rw [case_length2 (by omega)] at hc
    cases hc
  obtain ⟨X, u, hu, eQ⟩ := hn_split h h3
  have hd : HN (base ++ X) := by
    have := hn_dropLast h (by rw [hc]; decide)
    rwa [eQ, List.dropLast_concat] at this
  have hlen : (base ++ X).length + 1 = Q.length := by
    have := congrArg List.length eQ
    simp only [List.length_append, List.length_singleton] at this
    simp only [List.length_append]; omega
  rcases hu with hu | hu
  · subst hu
    rw [eQ, case_node, if_pos rfl] at hc
    cases hc
  · have hn : nodeRow u Q.length = (([0, 1, 2, u, Q.length, Q.length + 1] : Row), 3) := by
      simp [nodeRow, show u ≠ 0 by omega]
    rw [eQ, hn, E_concat] at e
    have hf : fromEnd [0, 1, 2, u, Q.length, Q.length + 1] 3 = u := rfl
    rw [hf] at e
    exact hn_Eiter hu.1 m _ q hd (by omega) e

/-- **Prefix monotonicity on hereditarily normalized patterns.** -/
theorem hn_prefix_mono {P Q : Pat} {α β : Ordinal.{0}} (hQ : HN Q) (hPQ : P <+: Q)
    (hP : 2 ≤ P.length) (hα : HasRankRaw P α) (hβ : HasRankRaw Q β) : α ≤ β :=
  prefix_mono (C := HN) (fun _ h hc => hn_dropLast h hc) (fun _ _ _ h hc e => hn_E h hc e)
    (fun _ h => hn_case h) hβ hQ hPQ hP hα

/-! ### Between hereditarily normalized patterns, `Covers` is the prefix relation -/

/-- The value of the arrow from `0` in a node row. -/
def top0 (u : ℕ) : ℕ := if u = 0 then 2 else u

theorem arrow_node {u j x y : ℕ} (h : Arrow (nodeRow u j) x y) :
    (x = 0 ∧ y = top0 u) ∨ (x = 1 ∧ y = j) ∨ (x = 2 ∧ y = j + 1) := by
  by_cases hu : u = 0
  · subst hu
    have e : nodeRow 0 j = rootRow j := by simp [nodeRow, rootRow]
    rw [e] at h; simpa [top0] using arrow_root h
  · have e : nodeRow u j = childRow u j := by simp [nodeRow, childRow, hu]
    rw [e] at h; simpa [top0, hu] using arrow_child h

theorem node_arrow0 (u j : ℕ) : Arrow (nodeRow u j) 0 (top0 u) := by
  by_cases hu : u = 0
  · subst hu; exact ⟨0, by simp [nodeRow], by simp [nodeRow], by simp [nodeRow, top0]⟩
  · exact ⟨0, by simp [nodeRow, hu], by simp [nodeRow, hu], by simp [nodeRow, top0, hu]⟩

theorem node_arrow1 (u j : ℕ) : Arrow (nodeRow u j) 1 j := by
  by_cases hu : u = 0
  · subst hu; exact ⟨1, by simp [nodeRow], by simp [nodeRow], by simp [nodeRow]⟩
  · exact ⟨1, by simp [nodeRow, hu], by simp [nodeRow, hu], by simp [nodeRow, hu]⟩

theorem node_arrow2 (u j : ℕ) : Arrow (nodeRow u j) 2 (j + 1) := by
  by_cases hu : u = 0
  · subst hu; exact ⟨2, by simp [nodeRow], by simp [nodeRow], by simp [nodeRow]⟩
  · exact ⟨2, by simp [nodeRow, hu], by simp [nodeRow, hu], by simp [nodeRow, hu]⟩

theorem base2_arrow01 : Arrow (([0, 1, 2, 3] : Row), 1) 0 1 := ⟨0, by decide, rfl, rfl⟩
theorem base2_arrow23 : Arrow (([0, 1, 2, 3] : Row), 1) 2 3 := ⟨2, by decide, rfl, rfl⟩

theorem hn_rows {Q : Pat} (h : HN Q) {r : Row × ℕ} (hr : r ∈ Q) :
    r = (([0, 1, 2] : Row), 1) ∨ r = (([0, 1, 2, 3] : Row), 1) ∨
      ∃ j, 2 ≤ j ∧ ∃ v, (v = 0 ∨ (3 ≤ v ∧ v ≤ j)) ∧ (∃ hj : j < Q.length, Q[j] = r) ∧
        r = nodeRow v (j + 1) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
  by_cases h2 : k < 2
  · rw [hn_low h hk h2]
    interval_cases k
    · left; rfl
    · right; left; rfl
  · obtain ⟨u, hu, e⟩ := h.2.2 k hk (by omega)
    exact Or.inr (Or.inr ⟨k, by omega, u, hu, ⟨hk, rfl⟩, e⟩)

theorem top0_ge {u : ℕ} (hu : u = 0 ∨ 3 ≤ u) : 2 ≤ top0 u := by
  unfold top0; split_ifs <;> omega

/-- **Between hereditarily normalized patterns the realization covering is the prefix
relation** (the covering map is forced to be the identity). -/
theorem hn_covers_prefix {P Q : Pat} (hP : HN P) (hQ : HN Q) (hc : Covers P Q) : P <+: Q := by
  obtain ⟨f, fm, fl, f0, f1, f2, fr⟩ := hc
  have mem1 : (([0, 1, 2, 3] : Row), 1) ∈ P := by
    have hl : 1 < P.length := by have := hP.1; omega
    have e : P[1] = (([0, 1, 2, 3] : Row), 1) := by rw [hn_low hP hl (by omega)]; rfl
    rw [← e]; exact List.getElem_mem _
  have f3 : f 3 = 3 := by
    obtain ⟨r', hr', _, harr⟩ := fr _ mem1
    have a01 := harr 0 1 base2_arrow01
    have a23 := harr 2 3 base2_arrow23
    rw [f0, f1] at a01; rw [f2] at a23
    rcases hn_rows hQ hr' with rfl | rfl | ⟨j, _, v, hv, _, rfl⟩
    · rcases arrow_base1 a23 with h | h <;> omega
    · rcases arrow_base2 a23 with h | h | h <;> omega
    · have := top0_ge (u := v) (hv.imp_right fun h => h.1)
      rcases arrow_node a01 with h | h | h <;> omega
  have step : ∀ k (hk : k < P.length), 2 ≤ k → ∃ u, (u = 0 ∨ (3 ≤ u ∧ u ≤ k)) ∧
      P[k] = nodeRow u (k + 1) ∧ ∃ j, 2 ≤ j ∧ ∃ v, (v = 0 ∨ (3 ≤ v ∧ v ≤ j)) ∧
        (∃ hj : j < Q.length, Q[j] = nodeRow v (j + 1)) ∧
        f (k + 1) = j + 1 ∧ f (k + 2) = j + 2 ∧ top0 v = f (top0 u) := by
    intro k hk h2
    obtain ⟨u, hu, e⟩ := hP.2.2 k hk h2
    refine ⟨u, hu, e, ?_⟩
    obtain ⟨r', hr', _, harr⟩ := fr _ (List.getElem_mem hk)
    rw [e] at harr
    have a0 := harr _ _ (node_arrow0 u (k + 1))
    have a1 := harr _ _ (node_arrow1 u (k + 1))
    have a2 : Arrow r' (f 2) (f (k + 2)) := harr _ _ (node_arrow2 u (k + 1))
    rw [f0] at a0; rw [f1] at a1; rw [f2] at a2
    have hu2 : f 2 ≤ f (top0 u) := fm.monotone (top0_ge (by omega))
    rcases hn_rows hQ hr' with rfl | rfl | ⟨j, hj2, v, hv, hQj, rfl⟩
    · rcases arrow_base1 a2 with h | h <;> omega
    · rcases arrow_base2 a0 with h | h | h <;> omega
    · refine ⟨j, hj2, v, hv, hQj, ?_, ?_, ?_⟩
      · rcases arrow_node a1 with h | h | h <;> omega
      · rcases arrow_node a2 with h | h | h <;> omega
      · rcases arrow_node a0 with h | h | h <;> omega
  have fid : ∀ i, i ≤ P.length + 1 → f i = i := by
    intro i
    induction i with
    | zero => intro _; exact f0
    | succ i ih =>
      intro hi
      by_cases h3 : i + 1 ≤ 3
      · have : i ≤ 2 := by omega
        interval_cases i
        · exact f1
        · exact f2
        · exact f3
      · obtain ⟨u, _, _, j, _, v, _, _, e1, e2, _⟩ := step (i - 1) (by omega) (by omega)
        have e1' : f i = j + 1 := by rw [show i = i - 1 + 1 by omega]; exact e1
        have e2' : f (i + 1) = j + 2 := by rw [show i + 1 = i - 1 + 2 by omega]; exact e2
        have := ih (by omega)
        omega
  have hlen : P.length ≤ Q.length := by
    have := fid _ le_rfl
    omega
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  rw [List.getElem_take]
  by_cases hk2 : k < 2
  · rw [hn_low hP h1 hk2, hn_low hQ (by omega) hk2]
  · obtain ⟨u, hu, eP, j, _, v, hv, ⟨hj, eQ⟩, e1, _, e0⟩ := step k h1 (by omega)
    rw [fid _ (by omega)] at e1
    have hjk : j = k := by omega
    subst hjk
    rw [fid _ (by unfold top0; split_ifs <;> omega)] at e0
    have huv : u = v := by
      unfold top0 at e0
      split_ifs at e0 <;> omega
    rw [eP, eQ, huv]

/-- **`Covers` is rank-monotone on hereditarily normalized patterns.** -/
theorem hn_covers_rank_mono {P Q : Pat} {α β : Ordinal.{0}} (hP : HN P) (hQ : HN Q)
    (hc : Covers P Q) (hα : HasRankRaw P α) (hβ : HasRankRaw Q β) : α ≤ β :=
  hn_prefix_mono hQ (hn_covers_prefix hP hQ hc) hP.1 hα hβ

/-! ### `X` is hereditarily normalized; last-row normalization is not enough -/

theorem hn_X : HN X := by
  refine ⟨by decide, by decide, ?_⟩
  intro k hk h2
  have : k < 5 := by simpa [X, base] using hk
  interval_cases k
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨3, Or.inr ⟨le_rfl, by norm_num⟩, rfl⟩

/-- `P₂` (rank `ω ^ ω`) followed by a root. -/
def P₅ : Pat := PatternCoverings.P₂ ++ [(([0, 1, 2, 5, 6] : Row), 2)]
/-- `Q₁` (rank `0`) followed by a root. -/
def Q₅ : Pat := PatternCoverings.Q₁ ++ [(([0, 1, 2, 5, 6] : Row), 2)]

theorem rank_P₅ : HasRankRaw P₅ (ω ^ ω + 1) :=
  HasRankRaw.succ (by decide) (by simpa [P₅] using rank_P₂)

theorem rank_Q₅ : HasRankRaw Q₅ 1 := by
  have := HasRankRaw.succ (p := Q₅) (by decide) (by simpa [Q₅] using rank_Q₁)
  simpa using this

theorem covers_P₅_Q₅ : Covers P₅ Q₅ := by
  refine ⟨id, strictMono_id, by decide, rfl, rfl, rfl, ?_⟩
  intro r hr
  simp only [P₅, P₂, base, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((rfl | rfl) | rfl | rfl) | rfl
  · exact ⟨_, by simp [Q₅, Q₁, base], rfl, fun _ _ h => h⟩
  · exact ⟨_, by simp [Q₅, Q₁, base], rfl, fun _ _ h => h⟩
  · refine ⟨(([0, 1, 2, 3, 4] : Row) ++ [5], 2), by simp [Q₅, Q₁], rfl, fun x y h => ?_⟩
    exact arrow_append h
  · exact ⟨_, by simp [Q₅, Q₁], rfl, fun _ _ h => h⟩
  · exact ⟨_, by simp [Q₅], rfl, fun _ _ h => h⟩

/-- **Last-row normalization does not repair monotonicity**: both patterns end in a root
row (Qi's successor kind), have five rows, and `P₅` (rank `ω ^ ω + 1`) covers into `Q₅`
(rank `1`) by the identity.  The middle rows of `Q₅` are transient. -/
theorem lrn_not_rank_monotone :
    case P₅ = .successor ∧ case Q₅ = .successor ∧ P₅.length = Q₅.length ∧ Covers P₅ Q₅ ∧
      HasRankRaw P₅ (ω ^ ω + 1) ∧ HasRankRaw Q₅ 1 :=
  ⟨by decide, by decide, rfl, covers_P₅_Q₅, rank_P₅, rank_Q₅⟩

/-! ### The general form: no transient step anywhere in the recursion -/

/-- `Reach Q R`: `R` occurs in Qi's recursion from `Q`, deleting last rows and passing to
the `E`-terms of limits (the `M` branch is not followed). -/
inductive Reach : Pat → Pat → Prop
  | refl (Q : Pat) : Reach Q Q
  | drop {Q R : Pat} : case Q ≠ .zero → Reach Q.dropLast R → Reach Q R
  | ext {Q R q : Pat} {m : ℕ} : case Q = .limit → E Q (m + 1) = some q → Reach q R → Reach Q R

/-- No pattern reached from `Q` is in the transient case. -/
def NoM (Q : Pat) : Prop := ∀ R, Reach Q R → case R ≠ .M

/-- **Prefix monotonicity without transient steps**: if no pattern reached from `Q` by
deletions and `E`-terms is transient, every prefix of `Q` has rank at most that of `Q`. -/
theorem noM_prefix_mono {P Q : Pat} {α β : Ordinal.{0}} (hQ : NoM Q) (hPQ : P <+: Q)
    (hP : 2 ≤ P.length) (hα : HasRankRaw P α) (hβ : HasRankRaw Q β) : α ≤ β :=
  prefix_mono (C := NoM) (fun _ h hc R hR => h R (Reach.drop hc hR))
    (fun _ _ _ h hc e R hR => h R (Reach.ext hc e hR)) (fun Q h => h Q (Reach.refl Q))
    hβ hQ hPQ hP hα

/-! ### Without transient steps, `Covers` still fails: rows landing in deleted rows -/

/-- The chain of three nodes: rank `ω ^ ω`. -/
def P₇ : Pat := base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([0, 1, 2, 3, 4, 5] : Row), 3),
  (([0, 1, 2, 4, 5, 6] : Row), 3)]

/-- A root with one child, then three rows that are not copyable (Qi's deletion case); the
last contains every arrow of the last row of `P₇`. -/
def Q₇ : Pat := base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([0, 1, 2, 3, 4, 5] : Row), 3),
  (([0, 3, 5, 6] : Row), 1), (([0, 1, 3, 4, 5, 6, 7] : Row), 3),
  (([0, 1, 2, 4, 5, 6, 7, 8] : Row), 3)]

theorem rank_P₇ : HasRankRaw P₇ (ω ^ ω) := by
  have h := raw_theorem_O chain3
  have e : chain3.o = ω ^ ω := by simp [chain3, F.o]
  have e' : pat chain3 = P₇ := by decide
  rwa [e, e'] at h

theorem rank_Q₇ : HasRankRaw Q₇ ω := by
  have h := raw_theorem_O (.snoc .nil (.snoc .nil .nil))
  have e : (F.snoc .nil (.snoc .nil .nil)).o = ω := by simp [F.o]
  have e' : pat (.snoc .nil (.snoc .nil .nil))
      = base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([0, 1, 2, 3, 4, 5] : Row), 3)] := by decide
  rw [e, e'] at h
  exact HasRankRaw.del (by decide) (HasRankRaw.del (by decide) (HasRankRaw.del (by decide) h))

/-- Every pattern on the recursion path of `Q₇` and its prefixes is in the zero, deletion or
limit case: no transient step (checked on the prefixes; `noM_prefix_mono` covers prefixes). -/
theorem Q₇_prefix_cases :
    case Q₇ = .del ∧ case Q₇.dropLast = .del ∧ case Q₇.dropLast.dropLast = .del ∧
      case Q₇.dropLast.dropLast.dropLast = .limit := by decide

theorem covers_P₇_Q₇ : Covers P₇ Q₇ := by
  refine ⟨id, strictMono_id, by decide, rfl, rfl, rfl, ?_⟩
  intro r hr
  simp only [P₇, base, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | rfl | rfl | rfl
  · exact ⟨_, by simp [Q₇, base], rfl, fun _ _ h => h⟩
  · exact ⟨_, by simp [Q₇, base], rfl, fun _ _ h => h⟩
  · exact ⟨_, by simp [Q₇], rfl, fun _ _ h => h⟩
  · exact ⟨_, by simp [Q₇], rfl, fun _ _ h => h⟩
  · refine ⟨(([0, 1, 2, 4, 5, 6] : Row) ++ [7] ++ [8], 3), by simp [Q₇], rfl, fun x y h => ?_⟩
    exact arrow_append (arrow_append h)

/-- **Deletion rows also break `Covers`-monotonicity**: `P₇` (rank `ω ^ ω`, a forest)
covers by the identity into `Q₇` (rank `ω`), whose recursion never takes the transient
branch.  The last row of `P₇` lands in a non-copyable row that the rank discards. -/
theorem noM_covers_not_rank_monotone :
    Covers P₇ Q₇ ∧ HasRankRaw P₇ (ω ^ ω) ∧ HasRankRaw Q₇ ω ∧ ω < ω ^ ω :=
  ⟨covers_P₇_Q₇, rank_P₇, rank_Q₇,
    by simpa using (Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0⟩

end LogicUnity.CrossRepo.NormalizedCoverings

#print axioms LogicUnity.CrossRepo.NormalizedCoverings.rank_X
#print axioms LogicUnity.CrossRepo.NormalizedCoverings.prefix_mono
#print axioms LogicUnity.CrossRepo.NormalizedCoverings.hn_prefix_mono
#print axioms LogicUnity.CrossRepo.NormalizedCoverings.hn_covers_prefix
#print axioms LogicUnity.CrossRepo.NormalizedCoverings.hn_covers_rank_mono
#print axioms LogicUnity.CrossRepo.NormalizedCoverings.hn_X
#print axioms LogicUnity.CrossRepo.NormalizedCoverings.lrn_not_rank_monotone
#print axioms LogicUnity.CrossRepo.NormalizedCoverings.noM_prefix_mono
#print axioms LogicUnity.CrossRepo.NormalizedCoverings.noM_covers_not_rank_monotone
