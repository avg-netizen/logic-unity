import LogicUnity.TrackA.RawBLP
import LogicUnity.TrackA.TransferRange

/-!
# LogicUnity.TrackA.RawTransfer

The raw-row link for patterns with rows `N`, `C`, `T` (unit forests with transfer
markers, `U3`), first part: **the limit rule** (notes A-R27).

`enc3 x a u v i` is the list of rows of the term `x` starting at index `i`, in a context
of three row indices: read as the items of a node, `a` is the node and `u` its parent;
read as a limit forest, `a` is the continuation row and `(u, v)` its pair.

* a child (or limit row) is `N(a) = (0,1,2,a,j,j+1)/3`, its items follow in context `(j, a)`;
* a unit is `C(u, a) = (u,a,j,j+1)/1`, its limit forest follows in context `(j, u, a)`;
* a transfer marker is `T(u, v, a) = (u,v,a,j,j+1)/2`.

`pat3 x = base ++ enc3 x 0 0 0 3`.

* `E_pat3` — for a well-formed term of limit type, Qi's raw `E` on the pattern is the
  term rule: `E (pat3 x) m = some (pat3 (E3 m x))`.
* `case_pat3_lim` — and the raw case of the pattern is `limit`.

Not here: the transient rule (`M` against `M3`), the successor case; see the notes.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal U3

/-! ### Encoding -/

/-- Number of rows. -/
def size3 : U3 → ℕ
  | .nil => 0
  | .child i k => size3 i + size3 k + 1
  | .unit i l => size3 i + size3 l + 1
  | .tr i => size3 i + 1

/-- The rows of a term in the context `(a, u, v)`, the first at index `i`. -/
def enc3 : U3 → ℕ → ℕ → ℕ → ℕ → Pat
  | .nil, _, _, _, _ => []
  | .child init k, a, u, v, i =>
    enc3 init a u v i ++ nodeRow a (i + size3 init)
      :: enc3 k (i + size3 init) a 0 (i + size3 init + 1)
  | .unit init l, a, u, v, i =>
    enc3 init a u v i ++ ([u, a, i + size3 init, i + size3 init + 1], 1)
      :: enc3 l (i + size3 init) u a (i + size3 init + 1)
  | .tr init, a, u, v, i =>
    enc3 init a u v i ++ [([u, v, a, i + size3 init, i + size3 init + 1], 2)]

/-- The pattern of a term. -/
def pat3 (x : U3) : Pat := base ++ enc3 x 0 0 0 3

theorem length_enc3 : ∀ (x : U3) (a u v i : ℕ), (enc3 x a u v i).length = size3 x
  | .nil, _, _, _, _ => rfl
  | .child init k, a, u, v, i => by
    simp only [enc3, size3, List.length_append, List.length_cons, length_enc3 init,
      length_enc3 k]
    omega
  | .unit init l, a, u, v, i => by
    simp only [enc3, size3, List.length_append, List.length_cons, length_enc3 init,
      length_enc3 l]
    omega
  | .tr init, a, u, v, i => by
    simp only [enc3, size3, List.length_append, List.length_cons, length_enc3 init,
      List.length_nil]

/-- `G` followed by `H`. -/
def app3 (G : U3) : U3 → U3
  | .nil => G
  | .child i k => .child (app3 G i) k
  | .unit i l => .unit (app3 G i) l
  | .tr i => .tr (app3 G i)

theorem size3_app3 (G : U3) : ∀ H : U3, size3 (app3 G H) = size3 G + size3 H
  | .nil => rfl
  | .child i k => by simp only [app3, size3, size3_app3 G i]; omega
  | .unit i l => by simp only [app3, size3, size3_app3 G i]; omega
  | .tr i => by simp only [app3, size3, size3_app3 G i]; omega

theorem enc3_app3 (G : U3) (a u v i : ℕ) :
    ∀ H : U3, enc3 (app3 G H) a u v i = enc3 G a u v i ++ enc3 H a u v (i + size3 G)
  | .nil => by simp [app3, enc3]
  | .child i' k => by
    simp only [app3, enc3, enc3_app3 G a u v i i', size3_app3, List.append_assoc,
      ← Nat.add_assoc]
  | .unit i' l => by
    simp only [app3, enc3, enc3_app3 G a u v i i', size3_app3, List.append_assoc,
      ← Nat.add_assoc]
  | .tr i' => by
    simp only [app3, enc3, enc3_app3 G a u v i i', size3_app3, List.append_assoc,
      ← Nat.add_assoc]

theorem app3_rep3 (G c : U3) : ∀ M : ℕ, app3 G (rep3 M .nil c) = rep3 M G c
  | 0 => rfl
  | M + 1 => by
    show U3.child (app3 G (rep3 M .nil c)) c = U3.child (rep3 M G c) c
    rw [app3_rep3 G c M]

theorem app3_repUnit3 (G l : U3) : ∀ M : ℕ, app3 G (repUnit3 M .nil l) = repUnit3 M G l
  | 0 => rfl
  | M + 1 => by
    show U3.unit (app3 G (repUnit3 M .nil l)) l = U3.unit (repUnit3 M G l) l
    rw [app3_repUnit3 G l M]

theorem rep3_add (i c : U3) (N : ℕ) : ∀ M : ℕ, rep3 (N + M) i c = rep3 M (rep3 N i c) c
  | 0 => rfl
  | M + 1 => by
    show U3.child (rep3 (N + M) i c) c = U3.child (rep3 M (rep3 N i c) c) c
    rw [rep3_add i c N M]

theorem repUnit3_add (i l : U3) (N : ℕ) :
    ∀ M : ℕ, repUnit3 (N + M) i l = repUnit3 M (repUnit3 N i l) l
  | 0 => rfl
  | M + 1 => by
    show U3.unit (repUnit3 (N + M) i l) l = U3.unit (repUnit3 M (repUnit3 N i l) l) l
    rw [repUnit3_add i l N M]

/-- `m` doublings. -/
def dbl : ℕ → U3 → U3
  | 0, H => H
  | m + 1, H => dbl m (app3 H H)

theorem dbl_rep3 (c : U3) : ∀ (m N : ℕ), dbl m (rep3 N .nil c) = rep3 (N * 2 ^ m) .nil c
  | 0, N => by simp [dbl]
  | m + 1, N => by
    show dbl m (app3 (rep3 N .nil c) (rep3 N .nil c)) = _
    rw [app3_rep3, ← rep3_add, dbl_rep3 c m (N + N)]
    have e : (N + N) * 2 ^ m = N * 2 ^ (m + 1) := by ring
    rw [e]

theorem dbl_repUnit3 (l : U3) :
    ∀ (m N : ℕ), dbl m (repUnit3 N .nil l) = repUnit3 (N * 2 ^ m) .nil l
  | 0, N => by simp [dbl]
  | m + 1, N => by
    show dbl m (app3 (repUnit3 N .nil l) (repUnit3 N .nil l)) = _
    rw [app3_repUnit3, ← repUnit3_add, dbl_repUnit3 l m (N + N)]
    have e : (N + N) * 2 ^ m = N * 2 ^ (m + 1) := by ring
    rw [e]

/-! ### Maps on entries that shift the indices from `a0` on -/

/-- `ψ` fixes 0, 1, 2, shifts every index from `a0` on by `d`, and keeps non-zero entries
non-zero. -/
structure Shift (ψ : ℕ → ℕ) (a0 d : ℕ) : Prop where
  z0 : ψ 0 = 0
  z1 : ψ 1 = 1
  z2 : ψ 2 = 2
  ge : ∀ v, a0 ≤ v → ψ v = v + d
  nz : ∀ v, v ≠ 0 → ψ v ≠ 0

/-- Apply a map to the entries of a row. -/
def mapRow (ψ : ℕ → ℕ) (r : Row × ℕ) : Row × ℕ := (r.1.map ψ, r.2)

theorem mapRow_nodeRow {ψ : ℕ → ℕ} {a0 d : ℕ} (h : Shift ψ a0 d) {p j : ℕ} (hj : a0 ≤ j) :
    mapRow ψ (nodeRow p j) = nodeRow (ψ p) (j + d) := by
  have h3 := h.ge j hj
  have h4 : ψ (j + 1) = j + d + 1 := by rw [h.ge (j + 1) (by omega)]; omega
  by_cases hp : p = 0
  · subst hp
    simp [mapRow, nodeRow, h.z0, h.z1, h.z2, h3, h4]
  · simp [mapRow, nodeRow, hp, h.nz p hp, h.z0, h.z1, h.z2, h3, h4]

theorem enc3_map {ψ : ℕ → ℕ} {a0 d : ℕ} (h : Shift ψ a0 d) :
    ∀ (x : U3) (a u v i : ℕ), a0 ≤ i →
      (enc3 x a u v i).map (mapRow ψ) = enc3 x (ψ a) (ψ u) (ψ v) (i + d)
  | .nil, _, _, _, _, _ => rfl
  | .child init k, a, u, v, i, hi => by
    have h1 := enc3_map h init a u v i hi
    have h2 := enc3_map h k (i + size3 init) a 0 (i + size3 init + 1) (by omega)
    have h3 := h.ge (i + size3 init) (by omega)
    have e1 : i + d + size3 init = i + size3 init + d := by omega
    have e2 : i + size3 init + 1 + d = i + size3 init + d + 1 := by omega
    simp only [enc3, List.map_append, List.map_cons, h1, h2, h3, h.z0,
      mapRow_nodeRow h (show a0 ≤ i + size3 init by omega), e1, e2]
  | .unit init l, a, u, v, i, hi => by
    have h1 := enc3_map h init a u v i hi
    have h2 := enc3_map h l (i + size3 init) u a (i + size3 init + 1) (by omega)
    have h3 := h.ge (i + size3 init) (by omega)
    have h4 : ψ (i + size3 init + 1) = i + size3 init + d + 1 := by
      rw [h.ge _ (by omega)]; omega
    have e1 : i + d + size3 init = i + size3 init + d := by omega
    have e2 : i + size3 init + 1 + d = i + size3 init + d + 1 := by omega
    simp only [enc3, List.map_append, List.map_cons, h1, h2, h3, h4, mapRow, List.map_nil, e1,
      e2]
  | .tr init, a, u, v, i, hi => by
    have h1 := enc3_map h init a u v i hi
    have h3 := h.ge (i + size3 init) (by omega)
    have h4 : ψ (i + size3 init + 1) = i + size3 init + d + 1 := by
      rw [h.ge _ (by omega)]; omega
    have e1 : i + d + size3 init = i + size3 init + d := by omega
    simp only [enc3, List.map_append, List.map_cons, h1, h3, h4, mapRow, List.map_nil, e1]

theorem shift_sh {a0 d : ℕ} (ha : 3 ≤ a0) : Shift (sh a0 d) a0 d where
  z0 := by unfold sh; rw [if_pos (by omega)]
  z1 := by unfold sh; rw [if_pos (by omega)]
  z2 := by unfold sh; rw [if_pos (by omega)]
  ge := fun v hv => by unfold sh; rw [if_neg (by omega)]
  nz := fun v hv => by unfold sh; split_ifs <;> omega

theorem enc3_le {B : ℕ} (hB : 2 ≤ B) :
    ∀ (x : U3) (a u v i : ℕ), a ≤ B → u ≤ B → v ≤ B → i + size3 x ≤ B →
      ∀ r ∈ enc3 x a u v i, ∀ y ∈ r.1, y ≤ B
  | .nil, _, _, _, _, _, _, _, _ => by intro r hr; simp [enc3] at hr
  | .child init k, a, u, v, i, ha, hu, hv, hi => by
    simp only [size3] at hi
    intro r hr y hy
    simp only [enc3, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc3_le hB init a u v i ha hu hv (by omega) r hr y hy
    · unfold nodeRow at hy
      split_ifs at hy <;> simp at hy <;> omega
    · exact enc3_le hB k _ _ _ _ (by omega) ha (by omega) (by omega) r hr y hy
  | .unit init l, a, u, v, i, ha, hu, hv, hi => by
    simp only [size3] at hi
    intro r hr y hy
    simp only [enc3, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc3_le hB init a u v i ha hu hv (by omega) r hr y hy
    · simp at hy; omega
    · exact enc3_le hB l _ _ _ _ (by omega) hu ha (by omega) r hr y hy
  | .tr init, a, u, v, i, ha, hu, hv, hi => by
    simp only [size3] at hi
    intro r hr y hy
    simp only [enc3, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with hr | rfl
    · exact enc3_le hB init a u v i ha hu hv (by omega) r hr y hy
    · simp at hy; omega

/-! ### One round of `E` doubles a block at the end -/

theorem Estep_block3 {pre : Pat} (H : U3) {a u v a0 : ℕ} (hpre : pre.length + 1 = a0)
    (h3 : 3 ≤ a0) (ha : a < a0) (hu : u < a0) (hv : v < a0) :
    Estep a0 (pre ++ enc3 H a u v a0) = some (pre ++ enc3 (app3 H H) a u v a0) := by
  set B := enc3 H a u v a0 with hB
  have hlen : B.length = size3 H := length_enc3 _ _ _ _ _
  set d := size3 H with hd
  have hn : (pre ++ B).length = pre.length + B.length := List.length_append
  have hn1 : (pre ++ B).length + 1 = a0 + d := by omega
  have hn2 : (pre ++ B).length + 2 = a0 + d + 1 := by omega
  have hmap : optMap (fun r : Row × ℕ =>
      (ap r.1 [a0, (pre ++ B).length + 1, (pre ++ B).length + 2] 1).map (fun s => (s, r.2))) B
        = some (B.map (mapRow (sh a0 d))) := by
    rw [hn1, hn2]
    apply optMap_eq_map
    intro r hr
    rw [ap_shift (by omega) (fun y hy =>
      enc3_le (B := a0 + d) (by omega) H a u v a0 (by omega) (by omega) (by omega) (by omega)
        r hr y hy)]
    rfl
  have e1 : sh a0 d a = a := by unfold sh; rw [if_pos ha]
  have e2 : sh a0 d u = u := by unfold sh; rw [if_pos hu]
  have e3 : sh a0 d v = v := by unfold sh; rw [if_pos hv]
  unfold Estep
  rw [copied_snoc hpre hn (by omega) hmap, hB, enc3_map (shift_sh h3) H a u v a0 le_rfl, e1, e2,
    e3, enc3_app3, List.append_assoc]

theorem Eiter_block3 {pre : Pat} {a u v a0 : ℕ} (hpre : pre.length + 1 = a0) (h3 : 3 ≤ a0)
    (ha : a < a0) (hu : u < a0) (hv : v < a0) : ∀ (m : ℕ) (H : U3),
    Eiter a0 m (pre ++ enc3 H a u v a0) = some (pre ++ enc3 (dbl m H) a u v a0)
  | 0, H => rfl
  | m + 1, H => by
    show (Estep a0 (pre ++ enc3 H a u v a0)).bind (Eiter a0 m) = _
    rw [Estep_block3 H hpre h3 ha hu hv]
    exact Eiter_block3 hpre h3 ha hu hv m (app3 H H)

/-! ### The limit rule -/

theorem fromEnd_nodeRow {q j : ℕ} (hq : q ≠ 0) : fromEnd (nodeRow q j).1 3 = q := by
  unfold nodeRow
  rw [if_neg hq]; rfl

/-- **The limit rule in every context**: on the rows of a well-formed term of limit type,
Qi's `E` is the term rule `E3`. -/
theorem E_enc3 (m : ℕ) (x : U3) : (Ok x ∨ OkF x) → Lim3 x → ∀ (a u v i : ℕ) (pre : Pat),
    pre.length + 1 = i → 3 ≤ i → a < i → u < i → v < i →
    E (pre ++ enc3 x a u v i) m = some (pre ++ enc3 (E3 m x) a u v i) := by
  induction x with
  | nil => intro _ h; exact h.elim
  | tr _ _ => intro _ h; exact h.elim
  | child init k _ ihk =>
    intro hx hlim a u v i pre hpre hi ha hu hv
    have hk : Ok k := by
      rcases hx with h | h
      · cases h with
        | child _ hk => exact hk
      · cases h with
        | root _ hk => exact hk
    obtain ⟨hne, hs⟩ := hlim
    have hpre' : (pre ++ enc3 init a u v i).length + 1 = i + size3 init := by
      rw [List.length_append, length_enc3]; omega
    rcases leaf_or_lim3 hk hne hs with ⟨c', rfl⟩ | hlk
    · have hsplit : pre ++ enc3 (.child init (.child c' .nil)) a u v i
          = (pre ++ enc3 init a u v i) ++ enc3 (rep3 1 .nil c') a u v (i + size3 init)
            ++ [nodeRow (i + size3 init) (i + size3 init + 1 + size3 c')] := by
        simp [enc3, rep3, size3, List.append_assoc]
      have hnode : nodeRow (i + size3 init) (i + size3 init + 1 + size3 c')
          = ((nodeRow (i + size3 init) (i + size3 init + 1 + size3 c')).1,
             (nodeRow (i + size3 init) (i + size3 init + 1 + size3 c')).2) := rfl
      have hE : E3 m (.child init (.child c' .nil)) = rep3 (2 ^ m) init c' := rfl
      rw [hsplit, hnode, E_concat, fromEnd_nodeRow (by omega),
        Eiter_block3 hpre' (by omega) (by omega) (by omega) (by omega) m, dbl_rep3, one_mul, hE,
        ← app3_rep3 init c' (2 ^ m), enc3_app3, List.append_assoc]
    · have h1 : ∀ k' : U3, pre ++ enc3 (.child init k') a u v i
          = (pre ++ enc3 init a u v i ++ [nodeRow a (i + size3 init)])
            ++ enc3 k' (i + size3 init) a 0 (i + size3 init + 1) := by
        intro k'; simp [enc3, List.append_assoc]
      rw [E3_child_of_lim m init hlk, h1 k, h1 (E3 m k)]
      exact ihk (Or.inl hk) hlk _ _ _ _ _
        (by simp only [List.length_append, length_enc3, List.length_singleton]; omega)
        (by omega) (by omega) (by omega) (by omega)
  | unit init l _ ihl =>
    intro hx hlim a u v i pre hpre hi ha hu hv
    have hl : OkF l := by
      rcases hx with h | h
      · cases h with
        | unit _ hl => exact hl
      · cases h
    obtain ⟨hne, hs⟩ := hlim
    have hpre' : (pre ++ enc3 init a u v i).length + 1 = i + size3 init := by
      rw [List.length_append, length_enc3]; omega
    cases l with
    | nil => exact absurd rfl hne
    | unit _ _ => cases hl
    | tr _ => simp [steps3] at hs
    | child l' d =>
      by_cases hd : d = .nil
      · subst hd
        have hsplit : pre ++ enc3 (.unit init (.child l' .nil)) a u v i
            = (pre ++ enc3 init a u v i) ++ enc3 (repUnit3 1 .nil l') a u v (i + size3 init)
              ++ [nodeRow (i + size3 init) (i + size3 init + 1 + size3 l')] := by
          simp [enc3, repUnit3, size3, List.append_assoc]
        have hnode : nodeRow (i + size3 init) (i + size3 init + 1 + size3 l')
            = ((nodeRow (i + size3 init) (i + size3 init + 1 + size3 l')).1,
               (nodeRow (i + size3 init) (i + size3 init + 1 + size3 l')).2) := rfl
        have hE : E3 m (.unit init (.child l' .nil)) = repUnit3 (2 ^ m) init l' := rfl
        rw [hsplit, hnode, E_concat, fromEnd_nodeRow (by omega),
          Eiter_block3 hpre' (by omega) (by omega) (by omega) (by omega) m, dbl_repUnit3,
          one_mul, hE, ← app3_repUnit3 init l' (2 ^ m), enc3_app3, List.append_assoc]
      · have hlk : Lim3 (.child l' d) := ⟨hd, hs⟩
        have h1 : ∀ l'' : U3, pre ++ enc3 (.unit init l'') a u v i
            = (pre ++ enc3 init a u v i ++ [([u, a, i + size3 init, i + size3 init + 1], 1)])
              ++ enc3 l'' (i + size3 init) u a (i + size3 init + 1) := by
          intro l''; simp [enc3, List.append_assoc]
        rw [E3_unit_child m init l' hd, h1 (.child l' d), h1 (E3 m (.child l' d))]
        exact ihl (Or.inr hl) hlk _ _ _ _ _
          (by simp only [List.length_append, length_enc3, List.length_singleton]; omega)
          (by omega) (by omega) (by omega) (by omega)

/-- **The limit rule on patterns.** -/
theorem E_pat3 (m : ℕ) {x : U3} (hx : Ok x) (hl : Lim3 x) :
    E (pat3 x) m = some (pat3 (E3 m x)) :=
  E_enc3 m x (Or.inl hx) hl 0 0 0 3 base rfl le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- The last row of a term of limit type is a limit row. -/
theorem enc3_last_lim (x : U3) : (Ok x ∨ OkF x) → Lim3 x → ∀ (a u v i : ℕ), 0 < i →
    ∃ (X : Pat) (q j : ℕ), 0 < q ∧ enc3 x a u v i = X ++ [nodeRow q j] := by
  induction x with
  | nil => intro _ h; exact h.elim
  | tr _ _ => intro _ h; exact h.elim
  | child init k _ ihk =>
    intro hx hlim a u v i hi
    have hk : Ok k := by
      rcases hx with h | h
      · cases h with
        | child _ hk => exact hk
      · cases h with
        | root _ hk => exact hk
    obtain ⟨hne, hs⟩ := hlim
    rcases leaf_or_lim3 hk hne hs with ⟨c', rfl⟩ | hlk
    · exact ⟨enc3 init a u v i ++ nodeRow a (i + size3 init)
          :: enc3 c' (i + size3 init) a 0 (i + size3 init + 1), i + size3 init,
        i + size3 init + 1 + size3 c', by omega, by simp [enc3, List.append_assoc]⟩
    · obtain ⟨X, q, j, hq, h⟩ := ihk (Or.inl hk) hlk (i + size3 init) a 0 (i + size3 init + 1)
        (by omega)
      exact ⟨enc3 init a u v i ++ nodeRow a (i + size3 init) :: X, q, j, hq, by
        simp [enc3, h, List.append_assoc]⟩
  | unit init l _ ihl =>
    intro hx hlim a u v i hi
    have hl : OkF l := by
      rcases hx with h | h
      · cases h with
        | unit _ hl => exact hl
      · cases h
    obtain ⟨hne, hs⟩ := hlim
    cases l with
    | nil => exact absurd rfl hne
    | unit _ _ => cases hl
    | tr _ => simp [steps3] at hs
    | child l' d =>
      by_cases hd : d = .nil
      · subst hd
        exact ⟨enc3 init a u v i ++ ([u, a, i + size3 init, i + size3 init + 1], 1)
            :: enc3 l' (i + size3 init) u a (i + size3 init + 1), i + size3 init,
          i + size3 init + 1 + size3 l', by omega, by simp [enc3, List.append_assoc]⟩
      · have hlk : Lim3 (.child l' d) := ⟨hd, hs⟩
        obtain ⟨X, q, j, hq, h⟩ := ihl (Or.inr hl) hlk (i + size3 init) u a
          (i + size3 init + 1) (by omega)
        exact ⟨enc3 init a u v i ++ ([u, a, i + size3 init, i + size3 init + 1], 1) :: X, q, j,
          hq, by rw [enc3, h]; simp [List.append_assoc]⟩

/-- A well-formed term of limit type has a pattern of limit type. -/
theorem case_pat3_lim {x : U3} (hx : Ok x) (hl : Lim3 x) : case (pat3 x) = .limit := by
  obtain ⟨X, q, j, hq, h⟩ := enc3_last_lim x (Or.inl hx) hl 0 0 0 3 (by norm_num)
  have e : pat3 x = base ++ X ++ [nodeRow q j] := by simp [pat3, h, List.append_assoc]
  rw [e, case_node, if_neg (by omega)]

/-! ### The transient rule at the level of `Copied` -/

/-- Copying a block of rows that need not end the pattern. -/
theorem copied_block {pre blk mid blk' : Pat} {t : Row} {l : ℕ} (hl : l + 2 ≤ t.length)
    (hA : pre.length + 1 = fromEnd t (l + 2))
    (hB : blk.length = fromEnd t (l + 1) - fromEnd t (l + 2))
    (hne : pre.length + blk.length + mid.length ≠ 1)
    (hmap : optMap (fun r : Row × ℕ => (ap r.1 t l).map (fun s => (s, r.2))) blk = some blk') :
    copied (pre ++ blk ++ mid ++ [(t, l)]) = some (pre ++ blk ++ mid ++ blk') := by
  have hc : ¬ (t.length < l + 2 ∨ fromEnd t (l + 2) < 1) := by
    intro h
    rcases h with h | h <;> omega
  have hd : ((pre ++ blk ++ mid ++ [(t, l)]).drop (fromEnd t (l + 2) - 1)).take
      (fromEnd t (l + 1) - fromEnd t (l + 2)) = blk := by
    have h3 : fromEnd t (l + 2) - 1 = pre.length := by omega
    rw [h3, ← hB]
    simp [List.append_assoc]
  rw [copied_concat (by simp only [List.length_append]; omega)]
  unfold copiedWith
  rw [if_neg hc, hd, hmap]
  simp

theorem ap_of_entries {s t : Row} {l : ℕ} {g : ℕ → ℕ}
    (hl : ¬ (t.length < l + 2 ∨ fromEnd t (l + 2) = 0))
    (h : ∀ y ∈ s, apEntry t l y = some (g y)) : ap s t l = some (s.map g) := by
  unfold ap
  rw [if_neg hl]
  exact optMap_eq_map h

/-- The map of a copy with redirection: entries below `u` are fixed, `u` goes to `tgt`,
the others are shifted by `d`. -/
def sub (u tgt d v : ℕ) : ℕ := if v < u then v else if v = u then tgt else v + d

theorem shift_sub {u tgt d a0 : ℕ} (hu : 3 ≤ u) (ht : tgt ≠ 0) (ha : u < a0) :
    Shift (sub u tgt d) a0 d where
  z0 := by unfold sub; rw [if_pos (by omega)]
  z1 := by unfold sub; rw [if_pos (by omega)]
  z2 := by unfold sub; rw [if_pos (by omega)]
  ge := fun v hv => by unfold sub; rw [if_neg (by omega), if_neg (by omega)]
  nz := fun v hv => by unfold sub; split_ifs <;> omega

/-- `ap` along a continuation row `C(u, a)` at index `j`. -/
theorem apEntry_C {u a j v : ℕ} (hua : u < a) (haj : a < j) (hv : v ≤ j)
    (hg : v ≤ u ∨ a ≤ v) : apEntry [u, a, j, j + 1] 1 v = some (sub u a (j - a) v) := by
  have e1 : fromEnd [u, a, j, j + 1] (1 + 1) = j := rfl
  have e2 : fromEnd [u, a, j, j + 1] (1 + 2) = a := rfl
  have e4 : ([u, a, j, j + 1] : Row).headD 0 = u := rfl
  unfold apEntry
  rw [e1, e2, e4, if_neg (Nat.not_lt.2 hv)]
  rcases Nat.lt_trichotomy v u with h | h | h
  · simp [sub, h]
  · subst h; simp [sub, hua]
  · have h1 : ¬ v < u := by omega
    have h2 : ¬ v < a := by omega
    have h3 : v ≠ u := by omega
    simp [sub, h1, h2, h3]; omega

/-- `ap` along a transfer row `T(u, w, c)` at index `j`. -/
theorem apEntry_T {u w c j v : ℕ} (huw : u < w) (hwc : w < c) (hcj : c < j) (hv : v ≤ c)
    (hg : v ≤ u ∨ w ≤ v) : apEntry [u, w, c, j, j + 1] 2 v = some (sub u c (j - w) v) := by
  have e1 : fromEnd [u, w, c, j, j + 1] (2 + 1) = c := rfl
  have e2 : fromEnd [u, w, c, j, j + 1] (2 + 2) = w := rfl
  have e3 : fromEnd [u, w, c, j, j + 1] 2 = j := rfl
  have e4 : ([u, w, c, j, j + 1] : Row).headD 0 = u := rfl
  unfold apEntry
  rw [e1, e2, e3, e4, if_neg (Nat.not_lt.2 hv)]
  rcases Nat.lt_trichotomy v u with h | h | h
  · simp [sub, h]
  · subst h; simp [sub, huw]
  · have h1 : ¬ v < u := by omega
    have h2 : ¬ v < w := by omega
    have h3 : v ≠ u := by omega
    simp [sub, h1, h2, h3]; omega

/-- Where the entries of the rows of a term come from. -/
theorem enc3_mem : ∀ (x : U3) (a u v i : ℕ), ∀ r ∈ enc3 x a u v i, ∀ y ∈ r.1,
    y ≤ 2 ∨ y = a ∨ y = u ∨ y = v ∨ i ≤ y
  | .nil, _, _, _, _ => by intro r hr; simp [enc3] at hr
  | .child init k, a, u, v, i => by
    intro r hr y hy
    simp only [enc3, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc3_mem init a u v i r hr y hy
    · unfold nodeRow at hy
      split_ifs at hy <;> simp at hy <;> omega
    · have := enc3_mem k _ _ _ _ r hr y hy
      omega
  | .unit init l, a, u, v, i => by
    intro r hr y hy
    simp only [enc3, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc3_mem init a u v i r hr y hy
    · simp at hy; omega
    · have := enc3_mem l _ _ _ _ r hr y hy
      omega
  | .tr init, a, u, v, i => by
    intro r hr y hy
    simp only [enc3, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with hr | rfl
    · exact enc3_mem init a u v i r hr y hy
    · simp at hy; omega

/-- The entries of a node's row and items: at most `B`, and none strictly between the
parent `u` and the node `a`. -/
theorem block_entries {init : U3} {a u B : ℕ} (hu : 3 ≤ u) (hua : u < a)
    (hB : a + 1 + size3 init ≤ B) :
    ∀ r ∈ nodeRow u a :: enc3 init a u 0 (a + 1), ∀ y ∈ r.1, y ≤ B ∧ (y ≤ u ∨ a ≤ y) := by
  intro r hr y hy
  rw [List.mem_cons] at hr
  rcases hr with rfl | hr
  · unfold nodeRow at hy
    rw [if_neg (by omega)] at hy
    simp at hy; omega
  · have h1 := enc3_le (B := B) (by omega) init a u 0 (a + 1) (by omega) (by omega) (by omega)
      (by omega) r hr y hy
    have h2 := enc3_mem init a u 0 (a + 1) r hr y hy
    omega

/-- The image of a node's row and items under a redirection: the same items under a new
node `a + d` whose parent is `tgt`. -/
theorem block_map {init : U3} {a u tgt d : ℕ} (hu : 3 ≤ u) (hua : u < a) (ht : tgt ≠ 0) :
    (nodeRow u a :: enc3 init a u 0 (a + 1)).map (mapRow (sub u tgt d))
      = nodeRow tgt (a + d) :: enc3 init (a + d) tgt 0 (a + d + 1) := by
  have hsh : Shift (sub u tgt d) a d := shift_sub hu ht hua
  have e1 : sub u tgt d u = tgt := by unfold sub; rw [if_neg (by omega), if_pos rfl]
  have e2 : sub u tgt d a = a + d := hsh.ge a le_rfl
  have e4 : a + 1 + d = a + d + 1 := by omega
  rw [List.map_cons, mapRow_nodeRow hsh le_rfl, enc3_map hsh init a u 0 (a + 1) (by omega), e1,
    e2, hsh.z0, e4]

/-- **Rule 3 of Lemma M**: a continuation row as last row is replaced by a copy of its
node and the node's items, as a child of the node. -/
theorem copied_unit_nil {pre0 : Pat} {init : U3} {a u : ℕ} (hpre : pre0.length + 1 = a)
    (hu : 3 ≤ u) (hua : u < a) :
    copied ((pre0 ++ [nodeRow u a]) ++ enc3 (.unit init .nil) a u 0 (a + 1))
      = some ((pre0 ++ [nodeRow u a]) ++ enc3 (.child init init) a u 0 (a + 1)) := by
  obtain ⟨j, hj⟩ : ∃ j, j = a + 1 + size3 init := ⟨_, rfl⟩
  have e : (pre0 ++ [nodeRow u a]) ++ enc3 (.unit init .nil) a u 0 (a + 1)
      = pre0 ++ (nodeRow u a :: enc3 init a u 0 (a + 1)) ++ [] ++ [([u, a, j, j + 1], 1)] := by
    subst hj; simp [enc3, List.append_assoc]
  have hmap : optMap (fun r : Row × ℕ => (ap r.1 [u, a, j, j + 1] 1).map (fun s => (s, r.2)))
      (nodeRow u a :: enc3 init a u 0 (a + 1))
      = some ((nodeRow u a :: enc3 init a u 0 (a + 1)).map (mapRow (sub u a (j - a)))) := by
    apply optMap_eq_map
    intro r hr
    have hent := block_entries (B := j) hu hua (by omega) r hr
    have hc : ¬ (([u, a, j, j + 1] : Row).length < 1 + 2 ∨ fromEnd [u, a, j, j + 1] (1 + 2) = 0) := by
      intro h
      rcases h with h | h
      · simp at h
      · have : fromEnd [u, a, j, j + 1] (1 + 2) = a := rfl
        omega
    rw [ap_of_entries hc (fun y hy => apEntry_C hua (by omega) (hent y hy).1 (hent y hy).2)]
    rfl
  have hB : (nodeRow u a :: enc3 init a u 0 (a + 1)).length
      = fromEnd [u, a, j, j + 1] (1 + 1) - fromEnd [u, a, j, j + 1] (1 + 2) := by
    rw [List.length_cons, length_enc3]
    show _ = j - a
    omega
  have e3 : a + (j - a) = j := by omega
  rw [e, copied_block (by simp) hpre hB (by simp only [List.length_nil]; omega) hmap,
    block_map hu hua (by omega), e3]
  subst hj
  simp [enc3, List.append_assoc]

/-- **Lemma M′**: a transfer row as last row is replaced by a copy of the node and its
earlier items, as a limit row of the unit. -/
theorem copied_unit_tr {pre0 : Pat} {init l' : U3} {a u : ℕ} (hpre : pre0.length + 1 = a)
    (hu : 3 ≤ u) (hua : u < a) :
    copied ((pre0 ++ [nodeRow u a]) ++ enc3 (.unit init (.tr l')) a u 0 (a + 1))
      = some ((pre0 ++ [nodeRow u a]) ++ enc3 (.unit init (.child l' init)) a u 0 (a + 1)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = a + 1 + size3 init := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = c + 1 + size3 l' := ⟨_, rfl⟩
  have e : (pre0 ++ [nodeRow u a]) ++ enc3 (.unit init (.tr l')) a u 0 (a + 1)
      = pre0 ++ (nodeRow u a :: enc3 init a u 0 (a + 1))
        ++ (([u, a, c, c + 1], 1) :: enc3 l' c u a (c + 1)) ++ [([u, a, c, j, j + 1], 2)] := by
    subst hj; subst hc; simp [enc3, List.append_assoc]
  have hmap : optMap (fun r : Row × ℕ => (ap r.1 [u, a, c, j, j + 1] 2).map (fun s => (s, r.2)))
      (nodeRow u a :: enc3 init a u 0 (a + 1))
      = some ((nodeRow u a :: enc3 init a u 0 (a + 1)).map (mapRow (sub u c (j - a)))) := by
    apply optMap_eq_map
    intro r hr
    have hent := block_entries (B := c) hu hua (by omega) r hr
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
  have hB : (nodeRow u a :: enc3 init a u 0 (a + 1)).length
      = fromEnd [u, a, c, j, j + 1] (2 + 1) - fromEnd [u, a, c, j, j + 1] (2 + 2) := by
    rw [List.length_cons, length_enc3]
    show _ = c - a
    omega
  have e3 : a + (j - a) = j := by omega
  rw [e, copied_block (by simp) hpre hB (by omega) hmap, block_map hu hua (by omega), e3]
  subst hj; subst hc
  simp [enc3, List.append_assoc]

/-- **The transient rule at the level of `Copied`, in every context**: for a well-formed
term with a transient step, `Copied` of its rows is the rows of `M3`. -/
theorem copied_enc3 (x : U3) :
    (Ok x → steps3 x ≠ 0 → ∀ (pre0 : Pat) (a u : ℕ), pre0.length + 1 = a → 3 ≤ u → u < a →
      copied ((pre0 ++ [nodeRow u a]) ++ enc3 x a u 0 (a + 1))
        = some ((pre0 ++ [nodeRow u a]) ++ enc3 (M3 x) a u 0 (a + 1))) ∧
    (OkF x → steps3 x ≠ 0 → ∀ (pre : Pat) (c u a i : ℕ), pre.length + 1 = i → 3 ≤ c → c < i →
      copied (pre ++ enc3 x c u a i) = some (pre ++ enc3 (M3 x) c u a i)) := by
  induction x with
  | nil => exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | tr _ _ => exact ⟨fun h => (by cases h), fun _ h => absurd rfl h⟩
  | child init k _ ihk =>
    refine ⟨fun hx hs pre0 a u hpre hu hua => ?_, fun hx hs pre c u a i hpre hc hci => ?_⟩
    · have hk : Ok k := by
        cases hx with
        | child _ hk => exact hk
      have h1 : ∀ k' : U3, (pre0 ++ [nodeRow u a]) ++ enc3 (.child init k') a u 0 (a + 1)
          = ((pre0 ++ [nodeRow u a] ++ enc3 init a u 0 (a + 1))
              ++ [nodeRow a (a + 1 + size3 init)])
            ++ enc3 k' (a + 1 + size3 init) a 0 (a + 1 + size3 init + 1) := by
        intro k'; simp [enc3, List.append_assoc]
      have hM : M3 (.child init k) = .child init (M3 k) := rfl
      rw [hM, h1 k, h1 (M3 k)]
      exact ihk.1 hk hs _ _ _
        (by simp only [List.length_append, length_enc3, List.length_singleton]; omega)
        (by omega) (by omega)
    · have hk : Ok k := by
        cases hx with
        | root _ hk => exact hk
      have h1 : ∀ k' : U3, pre ++ enc3 (.child init k') c u a i
          = ((pre ++ enc3 init c u a i) ++ [nodeRow c (i + size3 init)])
            ++ enc3 k' (i + size3 init) c 0 (i + size3 init + 1) := by
        intro k'; simp [enc3, List.append_assoc]
      have hM : M3 (.child init k) = .child init (M3 k) := rfl
      rw [hM, h1 k, h1 (M3 k)]
      exact ihk.1 hk hs _ _ _
        (by simp only [List.length_append, length_enc3]; omega) hc (by omega)
  | unit init l _ ihl =>
    refine ⟨fun hx hs pre0 a u hpre hu hua => ?_, fun hx => by cases hx⟩
    have hl : OkF l := by
      cases hx with
      | unit _ hl => exact hl
    cases l with
    | nil => exact copied_unit_nil hpre hu hua
    | tr l' => exact copied_unit_tr hpre hu hua
    | unit _ _ => cases hl
    | child l' d =>
      have h1 : ∀ l'' : U3, (pre0 ++ [nodeRow u a]) ++ enc3 (.unit init l'') a u 0 (a + 1)
          = ((pre0 ++ [nodeRow u a] ++ enc3 init a u 0 (a + 1))
              ++ [([u, a, a + 1 + size3 init, a + 1 + size3 init + 1], 1)])
            ++ enc3 l'' (a + 1 + size3 init) u a (a + 1 + size3 init + 1) := by
        intro l''; simp [enc3, List.append_assoc]
      have hM : M3 (.unit init (.child l' d)) = .unit init (M3 (.child l' d)) := rfl
      rw [hM, h1 (.child l' d), h1 (M3 (.child l' d))]
      exact ihl.2 hl hs _ _ _ _ _
        (by simp only [List.length_append, length_enc3, List.length_singleton]; omega)
        (by omega) (by omega)

/-- **The transient rule on patterns, at the level of `Copied`.** -/
theorem copied_pat3 {x : U3} (hx : Top x) (hs : steps3 x ≠ 0) :
    copied (pat3 x) = some (pat3 (M3 x)) := by
  cases hx with
  | nil => exact absurd rfl hs
  | @child init k hinit hk =>
    cases hk with
    | nil => exact absurd rfl hs
    | @child i' k' hi' hk' =>
      have h1 : ∀ k'' : U3, pat3 (.child init (.child i' k''))
          = ((base ++ enc3 init 0 0 0 3 ++ [nodeRow 0 (3 + size3 init)]
                ++ enc3 i' (3 + size3 init) 0 0 (3 + size3 init + 1))
              ++ [nodeRow (3 + size3 init) (3 + size3 init + 1 + size3 i')])
            ++ enc3 k'' (3 + size3 init + 1 + size3 i') (3 + size3 init) 0
                (3 + size3 init + 1 + size3 i' + 1) := by
        intro k''; simp [pat3, enc3, List.append_assoc]
      have hM : M3 (.child init (.child i' k')) = .child init (.child i' (M3 k')) := rfl
      rw [hM, h1 k', h1 (M3 k')]
      exact (copied_enc3 k').1 hk' hs _ _ _
        (by simp only [List.length_append, length_enc3, base, List.length_cons,
          List.length_nil]; omega)
        (by omega) (by omega)

end LogicUnity.TrackA.Raw

#print axioms LogicUnity.TrackA.Raw.E_pat3
#print axioms LogicUnity.TrackA.Raw.case_pat3_lim
#print axioms LogicUnity.TrackA.Raw.copied_pat3
