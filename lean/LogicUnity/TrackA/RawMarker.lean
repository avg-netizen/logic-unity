import LogicUnity.TrackA.RawRank3
import LogicUnity.TrackA.GammaPattern

/-!
# LogicUnity.TrackA.RawMarker

The raw-row link for marker forests with a pending copy (`U5`), first part: the encoding
and **the limit rule** (notes A-R33).  It extends `RawTransfer.lean`.

`enc5 x a u v i` — the rows of the term `x` from index `i` on, in a context of three row
indices as in `enc3`.  New:

* a marker with children: `T(u, v, a) = (u,v,a,j,j+1)/2`, then its children as rows
  `N(j) = (0,1,2,j,·,·)/3`, each with its items;
* a marker with a pending copy as last child: the same, followed by
  `K(u, v, a, j) = (u,v,a,j,j',j'+1)/3`.

* `E_pat5` — for a well-formed term of limit type, `E (pat5 x) m = some (pat5 (E5 m x))`.
* `case_pat5_lim` — and the raw case is `limit`.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal U5

/-! ### Encoding -/

/-- Number of rows. -/
def size5 : U5 → ℕ
  | .nil => 0
  | .child i k => size5 i + size5 k + 1
  | .unit i l => size5 i + size5 l + 1
  | .tr i k => size5 i + size5 k + 1
  | .trc i k => size5 i + size5 k + 2

/-- The rows of a term in the context `(a, u, v)`, the first at index `i`. -/
def enc5 : U5 → ℕ → ℕ → ℕ → ℕ → Pat
  | .nil, _, _, _, _ => []
  | .child init k, a, u, v, i =>
    enc5 init a u v i ++ nodeRow a (i + size5 init)
      :: enc5 k (i + size5 init) a 0 (i + size5 init + 1)
  | .unit init l, a, u, v, i =>
    enc5 init a u v i ++ ([u, a, i + size5 init, i + size5 init + 1], 1)
      :: enc5 l (i + size5 init) u a (i + size5 init + 1)
  | .tr init k, a, u, v, i =>
    enc5 init a u v i ++ ([u, v, a, i + size5 init, i + size5 init + 1], 2)
      :: enc5 k (i + size5 init) a 0 (i + size5 init + 1)
  | .trc init k, a, u, v, i =>
    enc5 init a u v i ++ ([u, v, a, i + size5 init, i + size5 init + 1], 2)
      :: (enc5 k (i + size5 init) a 0 (i + size5 init + 1)
        ++ [([u, v, a, i + size5 init, i + size5 init + 1 + size5 k,
              i + size5 init + 1 + size5 k + 1], 3)])

/-- The pattern of a term. -/
def pat5 (x : U5) : Pat := base ++ enc5 x 0 0 0 3

theorem length_enc5 : ∀ (x : U5) (a u v i : ℕ), (enc5 x a u v i).length = size5 x
  | .nil, _, _, _, _ => rfl
  | .child init k, a, u, v, i => by
    simp only [enc5, size5, List.length_append, List.length_cons, length_enc5 init,
      length_enc5 k]
    omega
  | .unit init l, a, u, v, i => by
    simp only [enc5, size5, List.length_append, List.length_cons, length_enc5 init,
      length_enc5 l]
    omega
  | .tr init k, a, u, v, i => by
    simp only [enc5, size5, List.length_append, List.length_cons, length_enc5 init,
      length_enc5 k]
    omega
  | .trc init k, a, u, v, i => by
    simp only [enc5, size5, List.length_append, List.length_cons, length_enc5 init,
      length_enc5 k, List.length_nil]
    omega

/-- `G` followed by `H`. -/
def app5 (G : U5) : U5 → U5
  | .nil => G
  | .child i k => .child (app5 G i) k
  | .unit i l => .unit (app5 G i) l
  | .tr i k => .tr (app5 G i) k
  | .trc i k => .trc (app5 G i) k

theorem size5_app5 (G : U5) : ∀ H : U5, size5 (app5 G H) = size5 G + size5 H
  | .nil => rfl
  | .child i k => by simp only [app5, size5, size5_app5 G i]; omega
  | .unit i l => by simp only [app5, size5, size5_app5 G i]; omega
  | .tr i k => by simp only [app5, size5, size5_app5 G i]; omega
  | .trc i k => by simp only [app5, size5, size5_app5 G i]; omega

theorem enc5_app5 (G : U5) (a u v i : ℕ) :
    ∀ H : U5, enc5 (app5 G H) a u v i = enc5 G a u v i ++ enc5 H a u v (i + size5 G)
  | .nil => by simp [app5, enc5]
  | .child i' k => by
    simp only [app5, enc5, enc5_app5 G a u v i i', size5_app5, List.append_assoc,
      ← Nat.add_assoc]
  | .unit i' l => by
    simp only [app5, enc5, enc5_app5 G a u v i i', size5_app5, List.append_assoc,
      ← Nat.add_assoc]
  | .tr i' k => by
    simp only [app5, enc5, enc5_app5 G a u v i i', size5_app5, List.append_assoc,
      ← Nat.add_assoc]
  | .trc i' k => by
    simp only [app5, enc5, enc5_app5 G a u v i i', size5_app5, List.append_assoc,
      ← Nat.add_assoc]

theorem app5_rep5 (G c : U5) : ∀ M : ℕ, app5 G (rep5 M .nil c) = rep5 M G c
  | 0 => rfl
  | M + 1 => by
    show U5.child (app5 G (rep5 M .nil c)) c = U5.child (rep5 M G c) c
    rw [app5_rep5 G c M]

theorem app5_repUnit5 (G l : U5) : ∀ M : ℕ, app5 G (repUnit5 M .nil l) = repUnit5 M G l
  | 0 => rfl
  | M + 1 => by
    show U5.unit (app5 G (repUnit5 M .nil l)) l = U5.unit (repUnit5 M G l) l
    rw [app5_repUnit5 G l M]

theorem app5_repTr5 (G k : U5) : ∀ M : ℕ, app5 G (repTr5 M .nil k) = repTr5 M G k
  | 0 => rfl
  | M + 1 => by
    show U5.tr (app5 G (repTr5 M .nil k)) k = U5.tr (repTr5 M G k) k
    rw [app5_repTr5 G k M]

theorem rep5_add (i c : U5) (N : ℕ) : ∀ M : ℕ, rep5 (N + M) i c = rep5 M (rep5 N i c) c
  | 0 => rfl
  | M + 1 => by
    show U5.child (rep5 (N + M) i c) c = U5.child (rep5 M (rep5 N i c) c) c
    rw [rep5_add i c N M]

theorem repUnit5_add (i l : U5) (N : ℕ) :
    ∀ M : ℕ, repUnit5 (N + M) i l = repUnit5 M (repUnit5 N i l) l
  | 0 => rfl
  | M + 1 => by
    show U5.unit (repUnit5 (N + M) i l) l = U5.unit (repUnit5 M (repUnit5 N i l) l) l
    rw [repUnit5_add i l N M]

theorem repTr5_add (i k : U5) (N : ℕ) :
    ∀ M : ℕ, repTr5 (N + M) i k = repTr5 M (repTr5 N i k) k
  | 0 => rfl
  | M + 1 => by
    show U5.tr (repTr5 (N + M) i k) k = U5.tr (repTr5 M (repTr5 N i k) k) k
    rw [repTr5_add i k N M]

/-- `m` doublings. -/
def dbl5 : ℕ → U5 → U5
  | 0, H => H
  | m + 1, H => dbl5 m (app5 H H)

theorem dbl5_rep5 (c : U5) : ∀ (m N : ℕ), dbl5 m (rep5 N .nil c) = rep5 (N * 2 ^ m) .nil c
  | 0, N => by simp [dbl5]
  | m + 1, N => by
    show dbl5 m (app5 (rep5 N .nil c) (rep5 N .nil c)) = _
    rw [app5_rep5, ← rep5_add, dbl5_rep5 c m (N + N)]
    have e : (N + N) * 2 ^ m = N * 2 ^ (m + 1) := by ring
    rw [e]

theorem dbl5_repUnit5 (l : U5) :
    ∀ (m N : ℕ), dbl5 m (repUnit5 N .nil l) = repUnit5 (N * 2 ^ m) .nil l
  | 0, N => by simp [dbl5]
  | m + 1, N => by
    show dbl5 m (app5 (repUnit5 N .nil l) (repUnit5 N .nil l)) = _
    rw [app5_repUnit5, ← repUnit5_add, dbl5_repUnit5 l m (N + N)]
    have e : (N + N) * 2 ^ m = N * 2 ^ (m + 1) := by ring
    rw [e]

theorem dbl5_repTr5 (k : U5) :
    ∀ (m N : ℕ), dbl5 m (repTr5 N .nil k) = repTr5 (N * 2 ^ m) .nil k
  | 0, N => by simp [dbl5]
  | m + 1, N => by
    show dbl5 m (app5 (repTr5 N .nil k) (repTr5 N .nil k)) = _
    rw [app5_repTr5, ← repTr5_add, dbl5_repTr5 k m (N + N)]
    have e : (N + N) * 2 ^ m = N * 2 ^ (m + 1) := by ring
    rw [e]

/-! ### Shifts and entries -/

theorem enc5_map {ψ : ℕ → ℕ} {a0 d : ℕ} (h : Shift ψ a0 d) :
    ∀ (x : U5) (a u v i : ℕ), a0 ≤ i →
      (enc5 x a u v i).map (mapRow ψ) = enc5 x (ψ a) (ψ u) (ψ v) (i + d)
  | .nil, _, _, _, _, _ => rfl
  | .child init k, a, u, v, i, hi => by
    have h1 := enc5_map h init a u v i hi
    have h2 := enc5_map h k (i + size5 init) a 0 (i + size5 init + 1) (by omega)
    have h3 := h.ge (i + size5 init) (by omega)
    have e1 : i + d + size5 init = i + size5 init + d := by omega
    have e2 : i + size5 init + 1 + d = i + size5 init + d + 1 := by omega
    simp only [enc5, List.map_append, List.map_cons, h1, h2, h3, h.z0,
      mapRow_nodeRow h (show a0 ≤ i + size5 init by omega), e1, e2]
  | .unit init l, a, u, v, i, hi => by
    have h1 := enc5_map h init a u v i hi
    have h2 := enc5_map h l (i + size5 init) u a (i + size5 init + 1) (by omega)
    have h3 := h.ge (i + size5 init) (by omega)
    have h4 : ψ (i + size5 init + 1) = i + size5 init + d + 1 := by
      rw [h.ge _ (by omega)]; omega
    have e1 : i + d + size5 init = i + size5 init + d := by omega
    have e2 : i + size5 init + 1 + d = i + size5 init + d + 1 := by omega
    simp only [enc5, List.map_append, List.map_cons, h1, h2, h3, h4, mapRow, List.map_nil, e1,
      e2]
  | .tr init k, a, u, v, i, hi => by
    have h1 := enc5_map h init a u v i hi
    have h2 := enc5_map h k (i + size5 init) a 0 (i + size5 init + 1) (by omega)
    have h3 := h.ge (i + size5 init) (by omega)
    have h4 : ψ (i + size5 init + 1) = i + size5 init + d + 1 := by
      rw [h.ge _ (by omega)]; omega
    have e1 : i + d + size5 init = i + size5 init + d := by omega
    have e2 : i + size5 init + 1 + d = i + size5 init + d + 1 := by omega
    simp only [enc5, List.map_append, List.map_cons, h1, h2, h3, h4, h.z0, mapRow, List.map_nil,
      e1, e2]
  | .trc init k, a, u, v, i, hi => by
    have h1 := enc5_map h init a u v i hi
    have h2 := enc5_map h k (i + size5 init) a 0 (i + size5 init + 1) (by omega)
    have h3 := h.ge (i + size5 init) (by omega)
    have h4 : ψ (i + size5 init + 1) = i + size5 init + d + 1 := by
      rw [h.ge _ (by omega)]; omega
    have h5 : ψ (i + size5 init + 1 + size5 k) = i + size5 init + d + 1 + size5 k := by
      rw [h.ge _ (by omega)]; omega
    have h6 : ψ (i + size5 init + 1 + size5 k + 1) = i + size5 init + d + 1 + size5 k + 1 := by
      rw [h.ge _ (by omega)]; omega
    have e1 : i + d + size5 init = i + size5 init + d := by omega
    have e2 : i + size5 init + 1 + d = i + size5 init + d + 1 := by omega
    simp only [enc5, List.map_append, List.map_cons, h1, h2, h3, h4, h5, h6, h.z0, mapRow,
      List.map_nil, e1, e2]

theorem enc5_le {B : ℕ} (hB : 2 ≤ B) :
    ∀ (x : U5) (a u v i : ℕ), a ≤ B → u ≤ B → v ≤ B → i + size5 x ≤ B →
      ∀ r ∈ enc5 x a u v i, ∀ y ∈ r.1, y ≤ B
  | .nil, _, _, _, _, _, _, _, _ => by intro r hr; simp [enc5] at hr
  | .child init k, a, u, v, i, ha, hu, hv, hi => by
    simp only [size5] at hi
    intro r hr y hy
    simp only [enc5, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc5_le hB init a u v i ha hu hv (by omega) r hr y hy
    · unfold nodeRow at hy
      split_ifs at hy <;> simp at hy <;> omega
    · exact enc5_le hB k _ _ _ _ (by omega) ha (by omega) (by omega) r hr y hy
  | .unit init l, a, u, v, i, ha, hu, hv, hi => by
    simp only [size5] at hi
    intro r hr y hy
    simp only [enc5, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc5_le hB init a u v i ha hu hv (by omega) r hr y hy
    · simp at hy; omega
    · exact enc5_le hB l _ _ _ _ (by omega) hu ha (by omega) r hr y hy
  | .tr init k, a, u, v, i, ha, hu, hv, hi => by
    simp only [size5] at hi
    intro r hr y hy
    simp only [enc5, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc5_le hB init a u v i ha hu hv (by omega) r hr y hy
    · simp at hy; omega
    · exact enc5_le hB k _ _ _ _ (by omega) ha (by omega) (by omega) r hr y hy
  | .trc init k, a, u, v, i, ha, hu, hv, hi => by
    simp only [size5] at hi
    intro r hr y hy
    simp only [enc5, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with hr | rfl | hr | rfl
    · exact enc5_le hB init a u v i ha hu hv (by omega) r hr y hy
    · simp at hy; omega
    · exact enc5_le hB k _ _ _ _ (by omega) ha (by omega) (by omega) r hr y hy
    · simp at hy; omega

/-- Where the entries of the rows of a term come from. -/
theorem enc5_mem : ∀ (x : U5) (a u v i : ℕ), ∀ r ∈ enc5 x a u v i, ∀ y ∈ r.1,
    y ≤ 2 ∨ y = a ∨ y = u ∨ y = v ∨ i ≤ y
  | .nil, _, _, _, _ => by intro r hr; simp [enc5] at hr
  | .child init k, a, u, v, i => by
    intro r hr y hy
    simp only [enc5, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc5_mem init a u v i r hr y hy
    · unfold nodeRow at hy
      split_ifs at hy <;> simp at hy <;> omega
    · have := enc5_mem k _ _ _ _ r hr y hy
      omega
  | .unit init l, a, u, v, i => by
    intro r hr y hy
    simp only [enc5, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc5_mem init a u v i r hr y hy
    · simp at hy; omega
    · have := enc5_mem l _ _ _ _ r hr y hy
      omega
  | .tr init k, a, u, v, i => by
    intro r hr y hy
    simp only [enc5, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc5_mem init a u v i r hr y hy
    · simp at hy; omega
    · have := enc5_mem k _ _ _ _ r hr y hy
      omega
  | .trc init k, a, u, v, i => by
    intro r hr y hy
    simp only [enc5, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with hr | rfl | hr | rfl
    · exact enc5_mem init a u v i r hr y hy
    · simp at hy; omega
    · have := enc5_mem k _ _ _ _ r hr y hy
      omega
    · simp at hy; omega

/-! ### One round of `E` doubles a block at the end -/

theorem Estep_block5 {pre : Pat} (H : U5) {a u v a0 : ℕ} (hpre : pre.length + 1 = a0)
    (h3 : 3 ≤ a0) (ha : a < a0) (hu : u < a0) (hv : v < a0) :
    Estep a0 (pre ++ enc5 H a u v a0) = some (pre ++ enc5 (app5 H H) a u v a0) := by
  set B := enc5 H a u v a0 with hB
  have hlen : B.length = size5 H := length_enc5 _ _ _ _ _
  set d := size5 H with hd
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
      enc5_le (B := a0 + d) (by omega) H a u v a0 (by omega) (by omega) (by omega) (by omega)
        r hr y hy)]
    rfl
  have e1 : sh a0 d a = a := by unfold sh; rw [if_pos ha]
  have e2 : sh a0 d u = u := by unfold sh; rw [if_pos hu]
  have e3 : sh a0 d v = v := by unfold sh; rw [if_pos hv]
  unfold Estep
  rw [copied_snoc hpre hn (by omega) hmap, hB, enc5_map (shift_sh h3) H a u v a0 le_rfl, e1, e2,
    e3, enc5_app5, List.append_assoc]

theorem Eiter_block5 {pre : Pat} {a u v a0 : ℕ} (hpre : pre.length + 1 = a0) (h3 : 3 ≤ a0)
    (ha : a < a0) (hu : u < a0) (hv : v < a0) : ∀ (m : ℕ) (H : U5),
    Eiter a0 m (pre ++ enc5 H a u v a0) = some (pre ++ enc5 (dbl5 m H) a u v a0)
  | 0, H => rfl
  | m + 1, H => by
    show (Estep a0 (pre ++ enc5 H a u v a0)).bind (Eiter a0 m) = _
    rw [Estep_block5 H hpre h3 ha hu hv]
    exact Eiter_block5 hpre h3 ha hu hv m (app5 H H)

/-! ### The limit rule -/

/-- **The limit rule in every context**: on the rows of a well-formed term of limit type,
Qi's `E` is the term rule `E5`. -/
theorem E_enc5 (m : ℕ) (x : U5) : (Ok x ∨ OkF x) → Lim5 x → ∀ (a u v i : ℕ) (pre : Pat),
    pre.length + 1 = i → 3 ≤ i → a < i → u < i → v < i →
    E (pre ++ enc5 x a u v i) m = some (pre ++ enc5 (E5 m x) a u v i) := by
  induction x with
  | nil => intro _ h; exact h.elim
  | trc _ _ _ _ => intro _ h; exact h.elim
  | child init k _ ihk =>
    intro hx hlim a u v i pre hpre hi ha hu hv
    have hk : Ok k := by
      rcases hx with h | h
      · cases h with
        | child _ hk => exact hk
      · cases h with
        | root _ hk => exact hk
    obtain ⟨hne, hs⟩ := hlim
    have hpre' : (pre ++ enc5 init a u v i).length + 1 = i + size5 init := by
      rw [List.length_append, length_enc5]; omega
    rcases leaf_or_lim5 hk hne hs with ⟨c', rfl⟩ | hlk
    · have hsplit : pre ++ enc5 (.child init (.child c' .nil)) a u v i
          = (pre ++ enc5 init a u v i) ++ enc5 (rep5 1 .nil c') a u v (i + size5 init)
            ++ [nodeRow (i + size5 init) (i + size5 init + 1 + size5 c')] := by
        simp [enc5, rep5, size5, List.append_assoc]
      have hnode : nodeRow (i + size5 init) (i + size5 init + 1 + size5 c')
          = ((nodeRow (i + size5 init) (i + size5 init + 1 + size5 c')).1,
             (nodeRow (i + size5 init) (i + size5 init + 1 + size5 c')).2) := rfl
      have hE : E5 m (.child init (.child c' .nil)) = rep5 (2 ^ m) init c' := rfl
      rw [hsplit, hnode, E_concat, fromEnd_nodeRow (by omega),
        Eiter_block5 hpre' (by omega) (by omega) (by omega) (by omega) m, dbl5_rep5, one_mul, hE,
        ← app5_rep5 init c' (2 ^ m), enc5_app5, List.append_assoc]
    · have h1 : ∀ k' : U5, pre ++ enc5 (.child init k') a u v i
          = (pre ++ enc5 init a u v i ++ [nodeRow a (i + size5 init)])
            ++ enc5 k' (i + size5 init) a 0 (i + size5 init + 1) := by
        intro k'; simp [enc5, List.append_assoc]
      rw [E5_child_of_lim m init hlk, h1 k, h1 (E5 m k)]
      exact ihk (Or.inl hk) hlk _ _ _ _ _
        (by simp only [List.length_append, length_enc5, List.length_singleton]; omega)
        (by omega) (by omega) (by omega) (by omega)
  | unit init l _ ihl =>
    intro hx hlim a u v i pre hpre hi ha hu hv
    have hl : OkF l := by
      rcases hx with h | h
      · cases h with
        | unit _ hl => exact hl
      · cases h
    obtain ⟨hne, hs⟩ := hlim
    have hpre' : (pre ++ enc5 init a u v i).length + 1 = i + size5 init := by
      rw [List.length_append, length_enc5]; omega
    have h1 : ∀ l'' : U5, pre ++ enc5 (.unit init l'') a u v i
        = (pre ++ enc5 init a u v i ++ [([u, a, i + size5 init, i + size5 init + 1], 1)])
          ++ enc5 l'' (i + size5 init) u a (i + size5 init + 1) := by
      intro l''; simp [enc5, List.append_assoc]
    cases l with
    | nil => exact absurd rfl hne
    | unit _ _ => cases hl
    | trc _ _ => simp [steps5] at hs
    | child l' d =>
      by_cases hd : d = .nil
      · subst hd
        have hsplit : pre ++ enc5 (.unit init (.child l' .nil)) a u v i
            = (pre ++ enc5 init a u v i) ++ enc5 (repUnit5 1 .nil l') a u v (i + size5 init)
              ++ [nodeRow (i + size5 init) (i + size5 init + 1 + size5 l')] := by
          simp [enc5, repUnit5, size5, List.append_assoc]
        have hnode : nodeRow (i + size5 init) (i + size5 init + 1 + size5 l')
            = ((nodeRow (i + size5 init) (i + size5 init + 1 + size5 l')).1,
               (nodeRow (i + size5 init) (i + size5 init + 1 + size5 l')).2) := rfl
        have hE : E5 m (.unit init (.child l' .nil)) = repUnit5 (2 ^ m) init l' := rfl
        rw [hsplit, hnode, E_concat, fromEnd_nodeRow (by omega),
          Eiter_block5 hpre' (by omega) (by omega) (by omega) (by omega) m, dbl5_repUnit5,
          one_mul, hE, ← app5_repUnit5 init l' (2 ^ m), enc5_app5, List.append_assoc]
      · have hlk : Lim5 (.child l' d) := ⟨hd, hs⟩
        rw [E5_unit_child m init l' hd, h1 (.child l' d), h1 (E5 m (.child l' d))]
        exact ihl (Or.inr hl) hlk _ _ _ _ _
          (by simp only [List.length_append, length_enc5, List.length_singleton]; omega)
          (by omega) (by omega) (by omega) (by omega)
    | tr l' k =>
      by_cases hk : k = .nil
      · subst hk; simp [steps5] at hs
      · have hlk : Lim5 (.tr l' k) := ⟨hk, by rw [← steps5_unit_tr init l' hk]; exact hs⟩
        rw [E5_unit_tr m init l' hk, h1 (.tr l' k), h1 (E5 m (.tr l' k))]
        exact ihl (Or.inr hl) hlk _ _ _ _ _
          (by simp only [List.length_append, length_enc5, List.length_singleton]; omega)
          (by omega) (by omega) (by omega) (by omega)
  | tr init k _ ihk =>
    intro hx hlim a u v i pre hpre hi ha hu hv
    have hk : Ok k := by
      rcases hx with h | h
      · cases h
      · cases h with
        | tr _ hk => exact hk
    obtain ⟨hne, hs⟩ := hlim
    have hpre' : (pre ++ enc5 init a u v i).length + 1 = i + size5 init := by
      rw [List.length_append, length_enc5]; omega
    rcases leaf_or_lim5 hk hne hs with ⟨c', rfl⟩ | hlk
    · -- the last child of the marker is a leaf: the marker with its other children is repeated
      have hsplit : pre ++ enc5 (.tr init (.child c' .nil)) a u v i
          = (pre ++ enc5 init a u v i) ++ enc5 (repTr5 1 .nil c') a u v (i + size5 init)
            ++ [nodeRow (i + size5 init) (i + size5 init + 1 + size5 c')] := by
        simp [enc5, repTr5, size5, List.append_assoc]
      have hnode : nodeRow (i + size5 init) (i + size5 init + 1 + size5 c')
          = ((nodeRow (i + size5 init) (i + size5 init + 1 + size5 c')).1,
             (nodeRow (i + size5 init) (i + size5 init + 1 + size5 c')).2) := rfl
      have hE : E5 m (.tr init (.child c' .nil)) = repTr5 (2 ^ m) init c' := rfl
      rw [hsplit, hnode, E_concat, fromEnd_nodeRow (by omega),
        Eiter_block5 hpre' (by omega) (by omega) (by omega) (by omega) m, dbl5_repTr5, one_mul,
        hE, ← app5_repTr5 init c' (2 ^ m), enc5_app5, List.append_assoc]
    · have h1 : ∀ k' : U5, pre ++ enc5 (.tr init k') a u v i
          = (pre ++ enc5 init a u v i
              ++ [([u, v, a, i + size5 init, i + size5 init + 1], 2)])
            ++ enc5 k' (i + size5 init) a 0 (i + size5 init + 1) := by
        intro k'; simp [enc5, List.append_assoc]
      rw [E5_tr_of_lim m init hlk, h1 k, h1 (E5 m k)]
      exact ihk (Or.inl hk) hlk _ _ _ _ _
        (by simp only [List.length_append, length_enc5, List.length_singleton]; omega)
        (by omega) (by omega) (by omega) (by omega)

/-- **The limit rule on patterns.** -/
theorem E_pat5 (m : ℕ) {x : U5} (hx : Ok x) (hl : Lim5 x) :
    E (pat5 x) m = some (pat5 (E5 m x)) :=
  E_enc5 m x (Or.inl hx) hl 0 0 0 3 base rfl le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- The last row of a term of limit type is a limit row. -/
theorem enc5_last_lim (x : U5) : (Ok x ∨ OkF x) → Lim5 x → ∀ (a u v i : ℕ), 0 < i →
    ∃ (X : Pat) (q j : ℕ), 0 < q ∧ enc5 x a u v i = X ++ [nodeRow q j] := by
  induction x with
  | nil => intro _ h; exact h.elim
  | trc _ _ _ _ => intro _ h; exact h.elim
  | child init k _ ihk =>
    intro hx hlim a u v i hi
    have hk : Ok k := by
      rcases hx with h | h
      · cases h with
        | child _ hk => exact hk
      · cases h with
        | root _ hk => exact hk
    obtain ⟨hne, hs⟩ := hlim
    rcases leaf_or_lim5 hk hne hs with ⟨c', rfl⟩ | hlk
    · exact ⟨enc5 init a u v i ++ nodeRow a (i + size5 init)
          :: enc5 c' (i + size5 init) a 0 (i + size5 init + 1), i + size5 init,
        i + size5 init + 1 + size5 c', by omega, by simp [enc5, List.append_assoc]⟩
    · obtain ⟨X, q, j, hq, h⟩ := ihk (Or.inl hk) hlk (i + size5 init) a 0 (i + size5 init + 1)
        (by omega)
      exact ⟨enc5 init a u v i ++ nodeRow a (i + size5 init) :: X, q, j, hq, by
        rw [enc5, h]; simp [List.append_assoc]⟩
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
    | trc _ _ => simp [steps5] at hs
    | child l' d =>
      by_cases hd : d = .nil
      · subst hd
        exact ⟨enc5 init a u v i ++ ([u, a, i + size5 init, i + size5 init + 1], 1)
            :: enc5 l' (i + size5 init) u a (i + size5 init + 1), i + size5 init,
          i + size5 init + 1 + size5 l', by omega, by simp [enc5, List.append_assoc]⟩
      · obtain ⟨X, q, j, hq, h⟩ := ihl (Or.inr hl) ⟨hd, hs⟩ (i + size5 init) u a
          (i + size5 init + 1) (by omega)
        exact ⟨enc5 init a u v i ++ ([u, a, i + size5 init, i + size5 init + 1], 1) :: X, q, j,
          hq, by rw [enc5, h]; simp [List.append_assoc]⟩
    | tr l' k =>
      by_cases hk : k = .nil
      · subst hk; simp [steps5] at hs
      · obtain ⟨X, q, j, hq, h⟩ := ihl (Or.inr hl)
          ⟨hk, by rw [← steps5_unit_tr init l' hk]; exact hs⟩ (i + size5 init) u a
          (i + size5 init + 1) (by omega)
        exact ⟨enc5 init a u v i ++ ([u, a, i + size5 init, i + size5 init + 1], 1) :: X, q, j,
          hq, by rw [enc5, h]; simp [List.append_assoc]⟩
  | tr init k _ ihk =>
    intro hx hlim a u v i hi
    have hk : Ok k := by
      rcases hx with h | h
      · cases h
      · cases h with
        | tr _ hk => exact hk
    obtain ⟨hne, hs⟩ := hlim
    rcases leaf_or_lim5 hk hne hs with ⟨c', rfl⟩ | hlk
    · exact ⟨enc5 init a u v i ++ ([u, v, a, i + size5 init, i + size5 init + 1], 2)
          :: enc5 c' (i + size5 init) a 0 (i + size5 init + 1), i + size5 init,
        i + size5 init + 1 + size5 c', by omega, by simp [enc5, List.append_assoc]⟩
    · obtain ⟨X, q, j, hq, h⟩ := ihk (Or.inl hk) hlk (i + size5 init) a 0 (i + size5 init + 1)
        (by omega)
      exact ⟨enc5 init a u v i ++ ([u, v, a, i + size5 init, i + size5 init + 1], 2) :: X, q, j,
        hq, by rw [enc5, h]; simp [List.append_assoc]⟩

/-- A well-formed term of limit type has a pattern of limit type. -/
theorem case_pat5_lim {x : U5} (hx : Ok x) (hl : Lim5 x) : case (pat5 x) = .limit := by
  obtain ⟨X, q, j, hq, h⟩ := enc5_last_lim x (Or.inl hx) hl 0 0 0 3 (by norm_num)
  have e : pat5 x = base ++ X ++ [nodeRow q j] := by simp [pat5, h, List.append_assoc]
  rw [e, case_node, if_neg (by omega)]

end LogicUnity.TrackA.Raw

#print axioms LogicUnity.TrackA.Raw.E_pat5
#print axioms LogicUnity.TrackA.Raw.case_pat5_lim
