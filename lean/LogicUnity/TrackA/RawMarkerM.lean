import LogicUnity.TrackA.RawMarker

/-!
# LogicUnity.TrackA.RawMarkerM

The raw-row link for marker forests with a pending copy, second part (notes A-R33): the
transient rule and the cases.

Whole-pattern terms of `U5`: `Top5` (roots), `Kids5` (children only: the items of a root
or of a marker), `Wf5` (items below), `WfF5` (limit forests).

* `copied_unit_nil5`, `copied_unit_tr5`, `copied_unit_trc5` — the three copies: along a
  continuation row, a transfer row, and a pending-copy row `K` (a copy of the node and its
  earlier items as a child of the marker).
* `copied_pat5` — `Top5 x → steps5 x ≠ 0 → copied (pat5 x) = some (pat5 (M5 x))`.
* `M_pat5` — completion does nothing, so `M (pat5 x) = some (pat5 (M5 x))`.
* `case_pat5_trans` — and the raw case is `M`.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal U5

mutual
/-- Items of a node below the roots. -/
inductive Wf5 : U5 → Prop
  | nil : Wf5 nil
  | child {i k : U5} : Wf5 i → Wf5 k → Wf5 (child i k)
  | unit {i l : U5} : Wf5 i → WfF5 l → Wf5 (unit i l)
/-- Limit forests. -/
inductive WfF5 : U5 → Prop
  | nil : WfF5 nil
  | root {l k : U5} : WfF5 l → Wf5 k → WfF5 (child l k)
  | tr {l k : U5} : WfF5 l → Kids5 k → WfF5 (tr l k)
  | trc {l k : U5} : WfF5 l → Kids5 k → WfF5 (trc l k)
/-- Children only. -/
inductive Kids5 : U5 → Prop
  | nil : Kids5 nil
  | child {i k : U5} : Kids5 i → Wf5 k → Kids5 (child i k)
end

/-- The term of a whole pattern. -/
inductive Top5 : U5 → Prop
  | nil : Top5 nil
  | child {i k : U5} : Top5 i → Kids5 k → Top5 (child i k)

theorem wf5_ok (x : U5) : (Wf5 x → Ok x) ∧ (WfF5 x → OkF x) ∧ (Kids5 x → Ok x) := by
  induction x with
  | nil => exact ⟨fun _ => Ok.nil, fun _ => OkF.nil, fun _ => Ok.nil⟩
  | child i k ihi ihk =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · cases h with
      | child hi hk => exact Ok.child (ihi.1 hi) (ihk.1 hk)
    · cases h with
      | root hl hk => exact OkF.root (ihi.2.1 hl) (ihk.1 hk)
    · cases h with
      | child hi hk => exact Ok.child (ihi.2.2 hi) (ihk.1 hk)
  | unit i l ihi ihl =>
    refine ⟨fun h => ?_, fun h => (by cases h), fun h => (by cases h)⟩
    cases h with
    | unit hi hl => exact Ok.unit (ihi.1 hi) (ihl.2.1 hl)
  | tr i k ihi ihk =>
    refine ⟨fun h => (by cases h), fun h => ?_, fun h => (by cases h)⟩
    cases h with
    | tr hl hk => exact OkF.tr (ihi.2.1 hl) (ihk.2.2 hk)
  | trc i k ihi ihk =>
    refine ⟨fun h => (by cases h), fun h => ?_, fun h => (by cases h)⟩
    cases h with
    | trc hl hk => exact OkF.trc (ihi.2.1 hl) (ihk.2.2 hk)

theorem Top5.ok {x : U5} (h : Top5 x) : Ok x := by
  induction h with
  | nil => exact Ok.nil
  | child _ hk ih => exact Ok.child ih ((wf5_ok _).2.2 hk)

/-! ### The three copies -/

/-- `ap` along a pending-copy row `K(u, w, c, a')` at index `j`. -/
theorem apEntry_K {u w c a' j v : ℕ} (huw : u < w) (hwc : w < c) (hca : c < a') (haj : a' < j)
    (hv : v ≤ c) (hg : v ≤ u ∨ w ≤ v) :
    apEntry [u, w, c, a', j, j + 1] 3 v = some (sub u a' (j - w) v) := by
  have e1 : fromEnd [u, w, c, a', j, j + 1] (3 + 1) = c := rfl
  have e2 : fromEnd [u, w, c, a', j, j + 1] (3 + 2) = w := rfl
  have e3 : fromEnd [u, w, c, a', j, j + 1] 2 = j := rfl
  have e4 : ([u, w, c, a', j, j + 1] : Row).headD 0 = u := rfl
  unfold apEntry
  rw [e1, e2, e3, e4, if_neg (Nat.not_lt.2 hv)]
  rcases Nat.lt_trichotomy v u with h | h | h
  · simp [sub, h]
  · subst h; simp [sub, huw]
  · have h1 : ¬ v < u := by omega
    have h2 : ¬ v < w := by omega
    have h3 : v ≠ u := by omega
    simp [sub, h1, h2, h3]; omega

theorem block_entries5 {init : U5} {a u B : ℕ} (hu : 3 ≤ u) (hua : u < a)
    (hB : a + 1 + size5 init ≤ B) :
    ∀ r ∈ nodeRow u a :: enc5 init a u 0 (a + 1), ∀ y ∈ r.1, y ≤ B ∧ (y ≤ u ∨ a ≤ y) := by
  intro r hr y hy
  rw [List.mem_cons] at hr
  rcases hr with rfl | hr
  · unfold nodeRow at hy
    rw [if_neg (by omega)] at hy
    simp at hy; omega
  · have h1 := enc5_le (B := B) (by omega) init a u 0 (a + 1) (by omega) (by omega) (by omega)
      (by omega) r hr y hy
    have h2 := enc5_mem init a u 0 (a + 1) r hr y hy
    omega

theorem block_map5 {init : U5} {a u tgt d : ℕ} (hu : 3 ≤ u) (hua : u < a) (ht : tgt ≠ 0) :
    (nodeRow u a :: enc5 init a u 0 (a + 1)).map (mapRow (sub u tgt d))
      = nodeRow tgt (a + d) :: enc5 init (a + d) tgt 0 (a + d + 1) := by
  have hsh : Shift (sub u tgt d) a d := shift_sub hu ht hua
  have e1 : sub u tgt d u = tgt := by unfold sub; rw [if_neg (by omega), if_pos rfl]
  have e2 : sub u tgt d a = a + d := hsh.ge a le_rfl
  have e4 : a + 1 + d = a + d + 1 := by omega
  rw [List.map_cons, mapRow_nodeRow hsh le_rfl, enc5_map hsh init a u 0 (a + 1) (by omega), e1,
    e2, hsh.z0, e4]

/-- A continuation row as last row. -/
theorem copied_unit_nil5 {pre0 : Pat} {init : U5} {a u : ℕ} (hpre : pre0.length + 1 = a)
    (hu : 3 ≤ u) (hua : u < a) :
    copied ((pre0 ++ [nodeRow u a]) ++ enc5 (.unit init .nil) a u 0 (a + 1))
      = some ((pre0 ++ [nodeRow u a]) ++ enc5 (.child init init) a u 0 (a + 1)) := by
  obtain ⟨j, hj⟩ : ∃ j, j = a + 1 + size5 init := ⟨_, rfl⟩
  have e : (pre0 ++ [nodeRow u a]) ++ enc5 (.unit init .nil) a u 0 (a + 1)
      = pre0 ++ (nodeRow u a :: enc5 init a u 0 (a + 1)) ++ [] ++ [([u, a, j, j + 1], 1)] := by
    subst hj; simp [enc5, List.append_assoc]
  have hmap : optMap (fun r : Row × ℕ => (ap r.1 [u, a, j, j + 1] 1).map (fun s => (s, r.2)))
      (nodeRow u a :: enc5 init a u 0 (a + 1))
      = some ((nodeRow u a :: enc5 init a u 0 (a + 1)).map (mapRow (sub u a (j - a)))) := by
    apply optMap_eq_map
    intro r hr
    have hent := block_entries5 (B := j) hu hua (by omega) r hr
    have hc : ¬ (([u, a, j, j + 1] : Row).length < 1 + 2 ∨ fromEnd [u, a, j, j + 1] (1 + 2) = 0) := by
      intro h
      rcases h with h | h
      · simp at h
      · have : fromEnd [u, a, j, j + 1] (1 + 2) = a := rfl
        omega
    rw [ap_of_entries hc (fun y hy => apEntry_C hua (by omega) (hent y hy).1 (hent y hy).2)]
    rfl
  have hB : (nodeRow u a :: enc5 init a u 0 (a + 1)).length
      = fromEnd [u, a, j, j + 1] (1 + 1) - fromEnd [u, a, j, j + 1] (1 + 2) := by
    rw [List.length_cons, length_enc5]
    show _ = j - a
    omega
  have e3 : a + (j - a) = j := by omega
  rw [e, copied_block (by simp) hpre hB (by simp only [List.length_nil]; omega) hmap,
    block_map5 hu hua (by omega), e3]
  subst hj
  simp [enc5, List.append_assoc]

/-- A transfer row (a marker without children) as last row. -/
theorem copied_unit_tr5 {pre0 : Pat} {init l' : U5} {a u : ℕ} (hpre : pre0.length + 1 = a)
    (hu : 3 ≤ u) (hua : u < a) :
    copied ((pre0 ++ [nodeRow u a]) ++ enc5 (.unit init (.tr l' .nil)) a u 0 (a + 1))
      = some ((pre0 ++ [nodeRow u a]) ++ enc5 (.unit init (.child l' init)) a u 0 (a + 1)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = a + 1 + size5 init := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = c + 1 + size5 l' := ⟨_, rfl⟩
  have e : (pre0 ++ [nodeRow u a]) ++ enc5 (.unit init (.tr l' .nil)) a u 0 (a + 1)
      = pre0 ++ (nodeRow u a :: enc5 init a u 0 (a + 1))
        ++ (([u, a, c, c + 1], 1) :: enc5 l' c u a (c + 1)) ++ [([u, a, c, j, j + 1], 2)] := by
    subst hj; subst hc; simp [enc5, List.append_assoc]
  have hmap : optMap (fun r : Row × ℕ => (ap r.1 [u, a, c, j, j + 1] 2).map (fun s => (s, r.2)))
      (nodeRow u a :: enc5 init a u 0 (a + 1))
      = some ((nodeRow u a :: enc5 init a u 0 (a + 1)).map (mapRow (sub u c (j - a)))) := by
    apply optMap_eq_map
    intro r hr
    have hent := block_entries5 (B := c) hu hua (by omega) r hr
    have hcond : ¬ (([u, a, c, j, j + 1] : Row).length < 2 + 2 ∨
        fromEnd [u, a, c, j, j + 1] (2 + 2) = 0) := by
      intro h
      rcases h with h | h
      · simp at h
      · have : fromEnd [u, a, c, j, j + 1] (2 + 2) = a := rfl
        omega
    rw [ap_of_entries hcond (fun y hy =>
      apEntry_T hua (by omega) (by omega) (hent y hy).1 (hent y hy).2)]
    rfl
  have hB : (nodeRow u a :: enc5 init a u 0 (a + 1)).length
      = fromEnd [u, a, c, j, j + 1] (2 + 1) - fromEnd [u, a, c, j, j + 1] (2 + 2) := by
    rw [List.length_cons, length_enc5]
    show _ = c - a
    omega
  have e3 : a + (j - a) = j := by omega
  rw [e, copied_block (by simp) hpre hB (by omega) hmap, block_map5 hu hua (by omega), e3]
  subst hj; subst hc
  simp [enc5, List.append_assoc]

/-- **A pending copy as last row**: it is replaced by a copy of the node and its earlier
items, as a child of the marker. -/
theorem copied_unit_trc5 {pre0 : Pat} {init l' k' : U5} {a u : ℕ} (hpre : pre0.length + 1 = a)
    (hu : 3 ≤ u) (hua : u < a) :
    copied ((pre0 ++ [nodeRow u a]) ++ enc5 (.unit init (.trc l' k')) a u 0 (a + 1))
      = some ((pre0 ++ [nodeRow u a])
          ++ enc5 (.unit init (.tr l' (.child k' init))) a u 0 (a + 1)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = a + 1 + size5 init := ⟨_, rfl⟩
  obtain ⟨jT, hjT⟩ : ∃ jT, jT = c + 1 + size5 l' := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = jT + 1 + size5 k' := ⟨_, rfl⟩
  have e : (pre0 ++ [nodeRow u a]) ++ enc5 (.unit init (.trc l' k')) a u 0 (a + 1)
      = pre0 ++ (nodeRow u a :: enc5 init a u 0 (a + 1))
        ++ (([u, a, c, c + 1], 1) :: (enc5 l' c u a (c + 1)
              ++ ([u, a, c, jT, jT + 1], 2) :: enc5 k' jT c 0 (jT + 1)))
        ++ [([u, a, c, jT, j, j + 1], 3)] := by
    subst hj; subst hjT; subst hc; simp [enc5, List.append_assoc]
  have hmap : optMap (fun r : Row × ℕ =>
      (ap r.1 [u, a, c, jT, j, j + 1] 3).map (fun s => (s, r.2)))
      (nodeRow u a :: enc5 init a u 0 (a + 1))
      = some ((nodeRow u a :: enc5 init a u 0 (a + 1)).map (mapRow (sub u jT (j - a)))) := by
    apply optMap_eq_map
    intro r hr
    have hent := block_entries5 (B := c) hu hua (by omega) r hr
    have hcond : ¬ (([u, a, c, jT, j, j + 1] : Row).length < 3 + 2 ∨
        fromEnd [u, a, c, jT, j, j + 1] (3 + 2) = 0) := by
      intro h
      rcases h with h | h
      · simp at h
      · have : fromEnd [u, a, c, jT, j, j + 1] (3 + 2) = a := rfl
        omega
    rw [ap_of_entries hcond (fun y hy =>
      apEntry_K hua (by omega) (by omega) (by omega) (hent y hy).1 (hent y hy).2)]
    rfl
  have hB : (nodeRow u a :: enc5 init a u 0 (a + 1)).length
      = fromEnd [u, a, c, jT, j, j + 1] (3 + 1) - fromEnd [u, a, c, jT, j, j + 1] (3 + 2) := by
    rw [List.length_cons, length_enc5]
    show _ = c - a
    omega
  have e3 : a + (j - a) = j := by omega
  rw [e, copied_block (by simp) hpre hB (by omega) hmap, block_map5 hu hua (by omega), e3]
  subst hj; subst hjT; subst hc
  simp [enc5, List.append_assoc]

/-! ### The transient rule at the level of `Copied` -/

/-- In every context: items of a node, a limit forest, children of a row. -/
theorem copied_enc5 (x : U5) :
    (Wf5 x → steps5 x ≠ 0 → ∀ (pre0 : Pat) (a u : ℕ), pre0.length + 1 = a → 3 ≤ u → u < a →
      copied ((pre0 ++ [nodeRow u a]) ++ enc5 x a u 0 (a + 1))
        = some ((pre0 ++ [nodeRow u a]) ++ enc5 (M5 x) a u 0 (a + 1))) ∧
    (WfF5 x → steps5 x ≠ 0 → ∀ (pre : Pat) (c u a i : ℕ), pre.length + 1 = i → 3 ≤ c → c < i →
      copied (pre ++ enc5 x c u a i) = some (pre ++ enc5 (M5 x) c u a i)) ∧
    (Kids5 x → steps5 x ≠ 0 → ∀ (pre : Pat) (j w i : ℕ), pre.length + 1 = i → 3 ≤ j → j < i →
      copied (pre ++ enc5 x j w 0 i) = some (pre ++ enc5 (M5 x) j w 0 i)) := by
  induction x with
  | nil => exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | trc _ _ _ _ =>
    exact ⟨fun h => (by cases h), fun _ h => absurd rfl h, fun h => (by cases h)⟩
  | child init k _ ihk =>
    have hM : M5 (.child init k) = .child init (M5 k) := rfl
    refine ⟨fun hx hs pre0 a u hpre hu hua => ?_, fun hx hs pre c u a i hpre hc hci => ?_,
      fun hx hs pre j w i hpre hj hji => ?_⟩
    · have hk : Wf5 k := by
        cases hx with
        | child _ hk => exact hk
      have h1 : ∀ k' : U5, (pre0 ++ [nodeRow u a]) ++ enc5 (.child init k') a u 0 (a + 1)
          = ((pre0 ++ [nodeRow u a] ++ enc5 init a u 0 (a + 1))
              ++ [nodeRow a (a + 1 + size5 init)])
            ++ enc5 k' (a + 1 + size5 init) a 0 (a + 1 + size5 init + 1) := by
        intro k'; simp [enc5, List.append_assoc]
      rw [hM, h1 k, h1 (M5 k)]
      exact ihk.1 hk hs _ _ _
        (by simp only [List.length_append, length_enc5, List.length_singleton]; omega)
        (by omega) (by omega)
    · have hk : Wf5 k := by
        cases hx with
        | root _ hk => exact hk
      have h1 : ∀ k' : U5, pre ++ enc5 (.child init k') c u a i
          = ((pre ++ enc5 init c u a i) ++ [nodeRow c (i + size5 init)])
            ++ enc5 k' (i + size5 init) c 0 (i + size5 init + 1) := by
        intro k'; simp [enc5, List.append_assoc]
      rw [hM, h1 k, h1 (M5 k)]
      exact ihk.1 hk hs _ _ _
        (by simp only [List.length_append, length_enc5]; omega) hc (by omega)
    · have hk : Wf5 k := by
        cases hx with
        | child _ hk => exact hk
      have h1 : ∀ k' : U5, pre ++ enc5 (.child init k') j w 0 i
          = ((pre ++ enc5 init j w 0 i) ++ [nodeRow j (i + size5 init)])
            ++ enc5 k' (i + size5 init) j 0 (i + size5 init + 1) := by
        intro k'; simp [enc5, List.append_assoc]
      rw [hM, h1 k, h1 (M5 k)]
      exact ihk.1 hk hs _ _ _
        (by simp only [List.length_append, length_enc5]; omega) hj (by omega)
  | unit init l _ ihl =>
    refine ⟨fun hx hs pre0 a u hpre hu hua => ?_, fun hx => (by cases hx),
      fun hx => (by cases hx)⟩
    have hl : WfF5 l := by
      cases hx with
      | unit _ hl => exact hl
    have h1 : ∀ l'' : U5, (pre0 ++ [nodeRow u a]) ++ enc5 (.unit init l'') a u 0 (a + 1)
        = ((pre0 ++ [nodeRow u a] ++ enc5 init a u 0 (a + 1))
            ++ [([u, a, a + 1 + size5 init, a + 1 + size5 init + 1], 1)])
          ++ enc5 l'' (a + 1 + size5 init) u a (a + 1 + size5 init + 1) := by
      intro l''; simp [enc5, List.append_assoc]
    cases l with
    | nil => exact copied_unit_nil5 hpre hu hua
    | trc l' k' => exact copied_unit_trc5 hpre hu hua
    | unit _ _ => cases hl
    | child l' d =>
      have hM : M5 (.unit init (.child l' d)) = .unit init (M5 (.child l' d)) := rfl
      rw [hM, h1 (.child l' d), h1 (M5 (.child l' d))]
      exact ihl.2.1 hl hs _ _ _ _ _
        (by simp only [List.length_append, length_enc5, List.length_singleton]; omega)
        (by omega) (by omega)
    | tr l' k =>
      by_cases hk : k = .nil
      · subst hk; exact copied_unit_tr5 hpre hu hua
      · rw [M5_unit_tr init l' hk, h1 (.tr l' k), h1 (M5 (.tr l' k))]
        exact ihl.2.1 hl (by rwa [steps5_unit_tr init l' hk] at hs) _ _ _ _ _
          (by simp only [List.length_append, length_enc5, List.length_singleton]; omega)
          (by omega) (by omega)
  | tr init k _ ihk =>
    refine ⟨fun hx => (by cases hx), fun hx hs pre c u a i hpre hc hci => ?_,
      fun hx => (by cases hx)⟩
    have hk : Kids5 k := by
      cases hx with
      | tr _ hk => exact hk
    have hM : M5 (.tr init k) = .tr init (M5 k) := rfl
    have h1 : ∀ k' : U5, pre ++ enc5 (.tr init k') c u a i
        = ((pre ++ enc5 init c u a i) ++ [([u, a, c, i + size5 init, i + size5 init + 1], 2)])
          ++ enc5 k' (i + size5 init) c 0 (i + size5 init + 1) := by
      intro k'; simp [enc5, List.append_assoc]
    rw [hM, h1 k, h1 (M5 k)]
    exact ihk.2.2 hk hs _ _ _ _
      (by simp only [List.length_append, length_enc5, List.length_singleton]; omega)
      (by omega) (by omega)

/-- **The transient rule on patterns, at the level of `Copied`.** -/
theorem copied_pat5 {x : U5} (hx : Top5 x) (hs : steps5 x ≠ 0) :
    copied (pat5 x) = some (pat5 (M5 x)) := by
  cases hx with
  | nil => exact absurd rfl hs
  | @child init k hinit hk =>
    have h1 : ∀ k' : U5, pat5 (.child init k')
        = (base ++ enc5 init 0 0 0 3 ++ [nodeRow 0 (3 + size5 init)])
          ++ enc5 k' (3 + size5 init) 0 0 (3 + size5 init + 1) := by
      intro k'; simp [pat5, enc5, List.append_assoc]
    have hM : M5 (.child init k) = .child init (M5 k) := rfl
    rw [hM, h1 k, h1 (M5 k)]
    exact (copied_enc5 k).2.2 hk hs _ _ _ _
      (by simp only [List.length_append, length_enc5, base, List.length_cons,
        List.length_nil]; omega)
      (by omega) (by omega)

/-! ### Completion does nothing -/

theorem triv_enc5 (x : U5) :
    (Ok x → ∀ (pre' rest : Pat) (a u i : ℕ), (base ++ pre').length + 1 = i → a < i →
      ∀ r ∈ enc5 x a u 0 i, suitable r.1 = true →
        Triv (base ++ pre' ++ enc5 x a u 0 i ++ rest) r) ∧
    (OkF x → ∀ (pre' rest : Pat) (c u v : ℕ), (base ++ pre').length + 1 = c → v < c →
      ∀ r ∈ enc5 x c u v (c + 1), suitable r.1 = true →
        Triv (base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc5 x c u v (c + 1) ++ rest)) r) := by
  induction x with
  | nil =>
    exact ⟨fun _ _ _ _ _ _ _ _ r hr => by simp [enc5] at hr,
      fun _ _ _ _ _ _ _ _ r hr => by simp [enc5] at hr⟩
  | child init k ihi ihk =>
    refine ⟨fun hx pre' rest a u i hpre hai r hr hsu => ?_,
      fun hx pre' rest c u v hpre hvc r hr hsu => ?_⟩
    · have hinit : Ok init := by
        cases hx with
        | child h _ => exact h
      have hk : Ok k := by
        cases hx with
        | child _ h => exact h
      simp only [enc5, List.mem_append, List.mem_cons] at hr
      rcases hr with hr | rfl | hr
      · have e : base ++ pre' ++ enc5 (.child init k) a u 0 i ++ rest
            = base ++ pre' ++ enc5 init a u 0 i
              ++ (nodeRow a (i + size5 init)
                :: enc5 k (i + size5 init) a 0 (i + size5 init + 1) ++ rest) := by
          simp [enc5, List.append_assoc]
        rw [e]
        exact ihi.1 hinit pre' _ a u i hpre hai r hr hsu
      · by_cases ha : a = 0
        · subst ha
          have e : nodeRow 0 (i + size5 init)
              = (([0, 1, 2, i + size5 init, i + size5 init + 1] : Row), 2) := rfl
          rw [e]
          exact triv_root _ (by simp only [List.append_assoc]; exact getD_one_base _) _
        · have e : nodeRow a (i + size5 init)
              = (([0, 1, 2, a, i + size5 init, i + size5 init + 1] : Row), 3) := by
            unfold nodeRow; rw [if_neg ha]
          rw [e] at hsu
          simp [suitable] at hsu
      · have e : base ++ pre' ++ enc5 (.child init k) a u 0 i ++ rest
            = base ++ (pre' ++ enc5 init a u 0 i ++ [nodeRow a (i + size5 init)])
              ++ enc5 k (i + size5 init) a 0 (i + size5 init + 1) ++ rest := by
          simp [enc5, List.append_assoc]
        rw [e]
        exact ihk.1 hk _ rest _ a _
          (by simp only [List.length_append, length_enc5, List.length_singleton] at hpre ⊢; omega)
          (by omega) r hr hsu
    · have hinit : OkF init := by
        cases hx with
        | root h _ => exact h
      have hk : Ok k := by
        cases hx with
        | root _ h => exact h
      simp only [enc5, List.mem_append, List.mem_cons] at hr
      rcases hr with hr | rfl | hr
      · have e : base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc5 (.child init k) c u v (c + 1) ++ rest)
            = base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc5 init c u v (c + 1)
              ++ (nodeRow c (c + 1 + size5 init)
                :: enc5 k (c + 1 + size5 init) c 0 (c + 1 + size5 init + 1) ++ rest)) := by
          simp [enc5, List.append_assoc]
        rw [e]
        exact ihi.2 hinit pre' _ c u v hpre hvc r hr hsu
      · have hc0 : c ≠ 0 := by omega
        have e : nodeRow c (c + 1 + size5 init)
            = (([0, 1, 2, c, c + 1 + size5 init, c + 1 + size5 init + 1] : Row), 3) := by
          unfold nodeRow; rw [if_neg hc0]
        rw [e] at hsu
        simp [suitable] at hsu
      · have e : base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc5 (.child init k) c u v (c + 1) ++ rest)
            = base ++ (pre' ++ ([u, v, c, c + 1], 1) :: (enc5 init c u v (c + 1)
                ++ [nodeRow c (c + 1 + size5 init)]))
              ++ enc5 k (c + 1 + size5 init) c 0 (c + 1 + size5 init + 1) ++ rest := by
          simp [enc5, List.append_assoc]
        rw [e]
        exact ihk.1 hk _ rest _ c _
          (by simp only [List.length_append, length_enc5, List.length_cons,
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
    simp only [enc5, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · have e : base ++ pre' ++ enc5 (.unit init l) a u 0 i ++ rest
          = base ++ pre' ++ enc5 init a u 0 i
            ++ (([u, a, i + size5 init, i + size5 init + 1], 1)
              :: enc5 l (i + size5 init) u a (i + size5 init + 1) ++ rest) := by
        simp [enc5, List.append_assoc]
      rw [e]
      exact ihi.1 hinit pre' _ a u i hpre hai r hr hsu
    · simp [suitable] at hsu
    · have e : base ++ pre' ++ enc5 (.unit init l) a u 0 i ++ rest
          = base ++ (pre' ++ enc5 init a u 0 i)
            ++ ([u, a, i + size5 init, i + size5 init + 1], 1)
              :: (enc5 l (i + size5 init) u a (i + size5 init + 1) ++ rest) := by
        simp [enc5, List.append_assoc]
      rw [e]
      exact ihl.2 hl _ rest _ u a
        (by simp only [List.length_append, length_enc5] at hpre ⊢; omega) (by omega) r hr hsu
  | tr init k ihi ihk =>
    refine ⟨fun hx => (by cases hx), fun hx pre' rest c u v hpre hvc r hr hsu => ?_⟩
    have hinit : OkF init := by
      cases hx with
      | tr h _ => exact h
    have hk : Ok k := by
      cases hx with
      | tr _ h => exact h
    simp only [enc5, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · have e : base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc5 (.tr init k) c u v (c + 1) ++ rest)
          = base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc5 init c u v (c + 1)
            ++ (([u, v, c, c + 1 + size5 init, c + 1 + size5 init + 1], 2)
              :: enc5 k (c + 1 + size5 init) c 0 (c + 1 + size5 init + 1) ++ rest)) := by
        simp [enc5, List.append_assoc]
      rw [e]
      exact ihi.2 hinit pre' _ c u v hpre hvc r hr hsu
    · exact triv_T _ hvc (getD_len _ _ _ _ (by omega))
    · have e : base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc5 (.tr init k) c u v (c + 1) ++ rest)
          = base ++ (pre' ++ ([u, v, c, c + 1], 1) :: (enc5 init c u v (c + 1)
              ++ [([u, v, c, c + 1 + size5 init, c + 1 + size5 init + 1], 2)]))
            ++ enc5 k (c + 1 + size5 init) c 0 (c + 1 + size5 init + 1) ++ rest := by
        simp [enc5, List.append_assoc]
      rw [e]
      exact ihk.1 hk _ rest _ c _
        (by simp only [List.length_append, length_enc5, List.length_cons,
          List.length_nil] at hpre ⊢; omega)
        (by omega) r hr hsu
  | trc init k ihi ihk =>
    refine ⟨fun hx => (by cases hx), fun hx pre' rest c u v hpre hvc r hr hsu => ?_⟩
    have hinit : OkF init := by
      cases hx with
      | trc h _ => exact h
    have hk : Ok k := by
      cases hx with
      | trc _ h => exact h
    simp only [enc5, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with hr | rfl | hr | rfl
    · have e : base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc5 (.trc init k) c u v (c + 1) ++ rest)
          = base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc5 init c u v (c + 1)
            ++ (([u, v, c, c + 1 + size5 init, c + 1 + size5 init + 1], 2)
              :: (enc5 k (c + 1 + size5 init) c 0 (c + 1 + size5 init + 1)
                ++ ([u, v, c, c + 1 + size5 init, c + 1 + size5 init + 1 + size5 k,
                      c + 1 + size5 init + 1 + size5 k + 1], 3) :: rest))) := by
        simp [enc5, List.append_assoc]
      rw [e]
      exact ihi.2 hinit pre' _ c u v hpre hvc r hr hsu
    · exact triv_T _ hvc (getD_len _ _ _ _ (by omega))
    · have e : base ++ pre' ++ ([u, v, c, c + 1], 1) :: (enc5 (.trc init k) c u v (c + 1) ++ rest)
          = base ++ (pre' ++ ([u, v, c, c + 1], 1) :: (enc5 init c u v (c + 1)
              ++ [([u, v, c, c + 1 + size5 init, c + 1 + size5 init + 1], 2)]))
            ++ enc5 k (c + 1 + size5 init) c 0 (c + 1 + size5 init + 1)
            ++ (([u, v, c, c + 1 + size5 init, c + 1 + size5 init + 1 + size5 k,
                  c + 1 + size5 init + 1 + size5 k + 1], 3) :: rest) := by
        simp [enc5, List.append_assoc]
      rw [e]
      exact ihk.1 hk _ _ _ c _
        (by simp only [List.length_append, length_enc5, List.length_cons,
          List.length_nil] at hpre ⊢; omega)
        (by omega) r hr hsu
    · simp [suitable] at hsu

theorem good_pat5 {y : U5} (hy : Ok y) :
    ∀ r ∈ pat5 y, suitable r.1 = true → Triv (pat5 y) r := by
  intro r hr hsu
  have e : pat5 y = base ++ [] ++ enc5 y 0 0 0 3 ++ [] := by simp [pat5]
  rw [e]
  rw [pat5, List.mem_append] at hr
  rcases hr with hr | hr
  · exfalso
    simp only [base, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> simp [suitable] at hsu
  · exact (triv_enc5 y).1 hy [] [] 0 0 3 rfl (by norm_num) r hr hsu

/-- **The transient rule on patterns**: `M` is the term rule `M5`. -/
theorem M_pat5 {x : U5} (hx : Top5 x) (hs : steps5 x ≠ 0) :
    M (pat5 x) = some (pat5 (M5 x)) :=
  M_of_triv (copied_pat5 hx hs) (good_pat5 ((ok_M5 x).1 hx.ok))

/-! ### The case of a pattern with a transient step -/

theorem enc5_last_trans (x : U5) :
    (Ok x → steps5 x ≠ 0 → ∀ (a u i : ℕ), a ≠ 0 → u ≠ 0 → 0 < i →
      ∃ (X : Pat) (s : Row) (l : ℕ), enc5 x a u 0 i = X ++ [(s, l)] ∧ s.take 3 ≠ [0, 1, 2]) ∧
    (OkF x → steps5 x ≠ 0 → ∀ (c u v i : ℕ), c ≠ 0 → 0 < i →
      ∃ (X : Pat) (s : Row) (l : ℕ), enc5 x c u v i = X ++ [(s, l)] ∧ s.take 3 ≠ [0, 1, 2]) := by
  induction x with
  | nil => exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | trc _ _ _ _ => exact ⟨fun h => (by cases h), fun _ h => absurd rfl h⟩
  | child init k _ ihk =>
    refine ⟨fun hx hs a u i ha hu hi => ?_, fun hx hs c u v i hc hi => ?_⟩
    · have hk : Ok k := by
        cases hx with
        | child _ h => exact h
      obtain ⟨X, s, l, h, hne⟩ := ihk.1 hk hs (i + size5 init) a (i + size5 init + 1)
        (by omega) ha (by omega)
      exact ⟨enc5 init a u 0 i ++ nodeRow a (i + size5 init) :: X, s, l, by
        rw [enc5, h]; simp [List.append_assoc], hne⟩
    · have hk : Ok k := by
        cases hx with
        | root _ h => exact h
      obtain ⟨X, s, l, h, hne⟩ := ihk.1 hk hs (i + size5 init) c (i + size5 init + 1)
        (by omega) hc (by omega)
      exact ⟨enc5 init c u v i ++ nodeRow c (i + size5 init) :: X, s, l, by
        rw [enc5, h]; simp [List.append_assoc], hne⟩
  | unit init l _ ihl =>
    refine ⟨fun hx hs a u i ha hu hi => ?_, fun hx => by cases hx⟩
    have hl : OkF l := by
      cases hx with
      | unit _ h => exact h
    cases l with
    | nil =>
      exact ⟨enc5 init a u 0 i, [u, a, i + size5 init, i + size5 init + 1], 1, by simp [enc5],
        by intro h; simp at h; omega⟩
    | trc l' k' =>
      exact ⟨enc5 init a u 0 i ++ ([u, a, i + size5 init, i + size5 init + 1], 1)
          :: (enc5 l' (i + size5 init) u a (i + size5 init + 1)
            ++ ([u, a, i + size5 init, i + size5 init + 1 + size5 l',
                  i + size5 init + 1 + size5 l' + 1], 2)
              :: enc5 k' (i + size5 init + 1 + size5 l') (i + size5 init) 0
                  (i + size5 init + 1 + size5 l' + 1)),
        [u, a, i + size5 init, i + size5 init + 1 + size5 l',
          i + size5 init + 1 + size5 l' + 1 + size5 k',
          i + size5 init + 1 + size5 l' + 1 + size5 k' + 1], 3,
        by simp [enc5, List.append_assoc], by intro h; simp at h; omega⟩
    | unit _ _ => cases hl
    | child l' d =>
      obtain ⟨X, s, l2, h, hne⟩ := ihl.2 hl hs (i + size5 init) u a (i + size5 init + 1)
        (by omega) (by omega)
      exact ⟨enc5 init a u 0 i ++ ([u, a, i + size5 init, i + size5 init + 1], 1) :: X, s, l2, by
        rw [enc5, h]; simp [List.append_assoc], hne⟩
    | tr l' k =>
      by_cases hk : k = .nil
      · subst hk
        exact ⟨enc5 init a u 0 i ++ ([u, a, i + size5 init, i + size5 init + 1], 1)
            :: enc5 l' (i + size5 init) u a (i + size5 init + 1),
          [u, a, i + size5 init, i + size5 init + 1 + size5 l',
            i + size5 init + 1 + size5 l' + 1], 2,
          by simp [enc5, List.append_assoc], by intro h; simp at h; omega⟩
      · obtain ⟨X, s, l2, h, hne⟩ := ihl.2 hl (by rwa [steps5_unit_tr init l' hk] at hs)
          (i + size5 init) u a (i + size5 init + 1) (by omega) (by omega)
        exact ⟨enc5 init a u 0 i ++ ([u, a, i + size5 init, i + size5 init + 1], 1) :: X, s, l2,
          by rw [enc5, h]; simp [List.append_assoc], hne⟩
  | tr init k _ ihk =>
    refine ⟨fun hx => (by cases hx), fun hx hs c u v i hc hi => ?_⟩
    have hk : Ok k := by
      cases hx with
      | tr _ h => exact h
    obtain ⟨X, s, l, h, hne⟩ := ihk.1 hk hs (i + size5 init) c (i + size5 init + 1)
      (by omega) hc (by omega)
    exact ⟨enc5 init c u v i ++ ([u, v, c, i + size5 init, i + size5 init + 1], 2) :: X, s, l, by
      rw [enc5, h]; simp [List.append_assoc], hne⟩

theorem case_pat5_trans {x : U5} (hx : Top5 x) (hs : steps5 x ≠ 0) : case (pat5 x) = .M := by
  have hcop : copied (pat5 x) ≠ none := by rw [copied_pat5 hx hs]; simp
  cases hx with
  | nil => exact absurd rfl hs
  | @child init k hinit hk =>
    cases hk with
    | nil => exact absurd rfl hs
    | @child i' k' hi' hk' =>
      obtain ⟨X, s, l, h, hne⟩ := (enc5_last_trans k').1 ((wf5_ok k').1 hk') hs
        (3 + size5 init + 1 + size5 i') (3 + size5 init) (3 + size5 init + 1 + size5 i' + 1)
        (by omega) (by omega) (by omega)
      have e : pat5 (.child init (.child i' k'))
          = (base ++ (enc5 init 0 0 0 3 ++ nodeRow 0 (3 + size5 init)
              :: (enc5 i' (3 + size5 init) 0 0 (3 + size5 init + 1)
                ++ nodeRow (3 + size5 init) (3 + size5 init + 1 + size5 i') :: X))) ++ [(s, l)] := by
        simp [pat5, enc5, h, List.append_assoc]
      have hl : (base ++ (enc5 init 0 0 0 3 ++ nodeRow 0 (3 + size5 init)
              :: (enc5 i' (3 + size5 init) 0 0 (3 + size5 init + 1)
                ++ nodeRow (3 + size5 init) (3 + size5 init + 1 + size5 i') :: X))).length ≠ 1 := by
        simp [base]
      unfold case
      rw [if_neg hcop]
      rw [e] at hcop ⊢
      rw [if_neg (by simp [base]), kind_concat hl, if_neg (fun h => hne h.1),
        if_neg (fun h => hne h.1)]

end LogicUnity.TrackA.Raw

#print axioms LogicUnity.TrackA.Raw.M_pat5
#print axioms LogicUnity.TrackA.Raw.case_pat5_trans
