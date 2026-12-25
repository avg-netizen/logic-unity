import LogicUnity.CrossRepo.MatrixValue

/-! Expansions with growing indices are controlled by Qi's f.

`enc s = sigma (s ++ [0]) ++ [0]`. **`enc_lt`**: if `s'` is the expansion of `s` with index `i` and `i + k' ≤ 2 ^ k`, `2 ≤ k`, then
f(enc s', k') < f(enc s, k). A *block* is a non-empty path of expansions with indices at most `K`, during which a clock goes from
`k` to `k'`, `4 ≤ k ≤ k'`, `K + k' ≤ 2 ^ k`. **`walk_le`**: a path of `L` blocks from `(s, n)` has `L ≤ f(enc s, n)`.

The blocks are those of hzyhhzy's `first-row-unprovability` (repository laver-table-results); there their number is bounded by the length of
a descent of a matrix with three columns. The bound by f and its proof are our own. -/
namespace LogicUnity.CrossRepo.MatrixTape

open LogicUnity.CrossRepo.ParentMatrix LogicUnity.CrossRepo.RoadMatrixCovers Relation

def enc (s : Mat) : Mat := sigma (s ++ [[]]) ++ [[]]

theorem good_enc {s : Mat} (g : Good s) : Good (enc s) := good_zero (good_sigma (good_zero g))

theorem Value.of_call {A X : Mat} {L : Col} {m v : ℕ} (l2 : 2 ≤ L.length) (h : Call X (A ++ [L])) (hv : Value (A ++ [L]) m v) :
    Value X m v := by
  generalize e : A ++ [L] = P at h hv
  cases h with
  | zero => have := (snoc_inj e).2; subst this; simp at l2
  | one => have := (snoc_inj e).2; subst this; simp at l2
  | high S L' c l2' ec => exact hv.of_high l2' ec

theorem stack_snoc (S : Mat) (L : Col) (k : ℕ) :
    stack S L k = (sigma S ++ List.replicate k (S.length :: L.map (· + 1))) ++ [S.length :: L.map (· + 1)] := by
  rw [stack, List.replicate_succ', List.append_assoc]

/-- `n` rounds on a stack do not raise the value. -/
theorem stack_le {S : Mat} {l : Col} {c : ℕ} (g : Good (S ++ [l ++ [c]])) {m : ℕ} (hm : 0 < m) : ∀ n k {v u : ℕ},
    Value (stack S (l ++ [c]) (k + n)) m v →
    Value (stack (expandAt S (l ++ [c]) c n) ((l ++ [c]).map (sh c (n * (S.length - c)))) k) m u → u ≤ v := by
  have cS := control_lt g
  intro n
  induction n with
  | zero =>
    intro k v u hv hu
    have : (l ++ [c]).map (sh c (0 * (S.length - c))) = l ++ [c] := by
      conv_rhs => rw [← List.map_id (l ++ [c])]
      exact List.map_congr_left fun p _ => by unfold sh; split_ifs <;> simp
    rw [this] at hu
    have e : expandAt S (l ++ [c]) c 0 = S := by simp [expandAt]
    rw [e] at hu
    exact hu.le_prefix (good_stack g _) (List.prefix_refl _) le_rfl hv
  | succ n ih =>
    intro k v u hv hu
    obtain ⟨e1, e2, e3⟩ := round_eq (l := l) cS n
    have gn := (rounds_step g n).1
    rw [rounds, e2] at gn
    have len := expandAt_length (L := l ++ [c]) cS n
    obtain ⟨X, f2, hX, D2⟩ := stack_call gn (by rw [len]; omega) k
    rw [← e1, ← e2, ← e3] at D2
    rw [← e2] at hX gn
    have gY := good_stack gn (k + 1)
    obtain ⟨y, hy⟩ := Value.total gY hm
    have yv := ih (k + 1) (by rwa [show k + 1 + n = k + (n + 1) by omega]) hy
    have gn1 := (rounds_step g (n + 1)).1
    rw [stack_snoc] at hX hy gY
    have hxy := hy.of_call (by simp) hX
    exact (Value.le_cover (call_good gY hX) (good_stack (by rw [rounds] at gn1; exact gn1) k) D2 le_rfl hu hxy).trans yv

/-- What the limit step gives on `sigma (s ++ [0])`: a stack. -/
theorem expandAt_stack (S : Mat) (L : Col) (N : ℕ) :
    expandAt (sigma (S ++ [L])) [(S ++ [L]).length] (S ++ [L]).length N = stack S L N := by
  have se : sigma (S ++ [L]) = sigma S ++ [S.length :: L.map (· + 1)] := by simp [sigma_append, lift]
  induction N with
  | zero => simp [expandAt, stack, se]
  | succ N ih =>
    rw [expandAt_succ, ih, stack, stack, List.replicate_succ' (n := N + 1), ← List.append_assoc]
    congr 1
    have sl := sigma_length S
    have : (sigma (S ++ [L])).getD (S.length + 1) [] = S.length :: L.map (· + 1) := by
      rw [se, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), sl]; simp
    simp only [copyBlock, List.length_append, List.length_singleton, List.length_cons, List.length_nil, this,
      List.dropLast_singleton, List.map_nil, List.nil_append]
    simp

theorem cover_enc (P : Mat) (g : Good P) (y : Col) (z : Col) : Cover id (enc P) ((sigma P ++ [P.length :: y]) ++ [z]) := by
  have e : enc P = (sigma P ++ [[P.length]]) ++ [[]] := by rw [enc, sigma_zero]
  rw [e]
  refine ⟨fun _ _ h _ => h, by simp, by simp, fun k j p h => ?_⟩
  have hj := lt_of_par h
  have low : j < (sigma P ++ [[P.length]]).length := by
    by_contra no
    obtain rfl : j = (sigma P ++ [[P.length]]).length + 0 := by
      rw [List.length_append] at hj; simp only [List.length_singleton] at hj; omega
    rw [par_right] at h; simp [par] at h
  refine .single ?_
  rw [par_left _ low] at h
  rw [par_left _ (by simpa using low)]
  change par _ k j = some p
  rcases Nat.lt_or_ge j (sigma P).length with hj | hj'
  · rw [par_left _ hj] at h ⊢; exact h
  · obtain rfl : j = (sigma P).length + 0 := by simp at low hj' ⊢; omega
    rw [par_right] at h ⊢
    cases k with
    | zero => simpa [par] using h
    | succ k => simp [par] at h

/-- **One expansion lowers the value**, if the clock rises to at most `2 ^ k` minus the index. -/
theorem enc_lt {s : Mat} (gs : Good s) (ne : s ≠ []) {i k k' v v' : ℕ} (hk : 2 ≤ k) (hk' : 0 < k') (h : i + k' ≤ 2 ^ k)
    (hv' : Value (enc (expand s i)) k' v') (hv : Value (enc s) k v) : v' < v := by
  obtain ⟨g, g0, hg, rfl⟩ := hv.of_zero
  have p4 : 4 ≤ 2 ^ k := by calc 4 = 2 ^ 2 := rfl
                              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have gz := good_sigma (good_zero gs)
  have h0 := hg 0 (by omega)
  have h1 := hg 1 (by omega)
  have h2 := hg 2 (by omega)
  have big : i + k' ≤ g 1 := h.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (g0 ▸ h0).big)
  have up : g 3 ≤ g (2 ^ k) := iter_le (R := fun x v => Value (sigma (s ++ [[]])) x v) (R' := fun x v => Value (sigma (s ++ [[]])) x v)
    (n := 3) (fun h x y => x.le_prefix gz (List.prefix_refl _) h y) (fun h => h.lt) (by omega) le_rfl (fun i hi => hg i (by omega)) hg
  suffices h : v' ≤ g 2 from (h.trans_lt h2.lt).trans_le up
  generalize g 1 = M at big h1
  generalize g 2 = w at h1
  obtain ⟨S, L, rfl⟩ : ∃ S L, s = S ++ [L] := ⟨_, _, (List.dropLast_append_getLast ne).symm⟩
  rcases List.eq_nil_or_concat L with rfl | ⟨l, c, rfl⟩
  · rw [expand_zero] at hv'
    have gS := good_left gs
    refine Value.le_cover gz (good_enc gS) (f := id) ?_ (show k' ≤ M by omega) hv' h1
    rw [sigma_zero (S ++ [[]])]
    exact cover_zero_last (L := []) (good_enc gS).left (Cover.refl _)
  · rw [List.concat_eq_append] at *
    rw [expand_append (c := c) (by simp)] at hv'
    rw [sigma_zero] at h1
    have h1 := h1.of_one
    rw [expandAt_stack] at h1
    have M2 : M < 2 ^ M := Nat.lt_two_pow_self
    obtain ⟨d, hd⟩ : ∃ d, 2 ^ M - 1 = (d + 1) + i := ⟨2 ^ M - 1 - i - 1, by omega⟩
    rw [hd] at h1
    have cS := control_lt gs
    have gn := (rounds_step gs i).1
    rw [rounds] at gn
    have gE := good_expandAt gs i
    set E := expandAt S (l ++ [c]) c i
    have gT := good_stack gn (d + 1)
    set Y := (l ++ [c]).map (sh c (i * (S.length - c)))
    obtain ⟨u, hu⟩ := Value.total gT (show 0 < M by omega)
    refine le_trans ?_ (stack_le gs (by omega) i (d + 1) h1 hu)
    have pre : (sigma E ++ [E.length :: Y.map (· + 1)]) ++ [E.length :: Y.map (· + 1)] <+: stack E Y (d + 1) := by
      rw [stack, List.replicate_succ, List.replicate_succ]
      exact ⟨List.replicate d (E.length :: Y.map (· + 1)), by simp⟩
    obtain ⟨u', hu'⟩ := Value.total (good_prefix pre gT) (show 0 < M by omega)
    exact (Value.le_cover (good_prefix pre gT) (good_enc gE) (cover_enc E gE _ _) (by omega) hv' hu').trans
      (hu'.le_prefix gT pre le_rfl hu)

/-- One or more expansions with indices at most `K`, each at a non-empty matrix. -/
def Block (K : ℕ) : Mat → Mat → Prop := TransGen fun P Q => P ≠ [] ∧ ∃ i ≤ K, Q = expand P i

/-- `L` blocks with a clock, from `(s, n)` to `(b, y)`. -/
inductive Walk (s : Mat) (n : ℕ) : Mat → ℕ → ℕ → Prop
  | start : Walk s n s n 0
  | extend {a b x y K L} : Walk s n a x L → Block K a b → 4 ≤ x → x ≤ y → K + y ≤ 2 ^ x → Walk s n b y (L + 1)

theorem block_lt {K x y : ℕ} (hx : 4 ≤ x) (xy : x ≤ y) (h : K + y ≤ 2 ^ x) {a b : Mat} (B : Block K a b) (ga : Good a) :
    Good b ∧ ∀ {u v : ℕ}, Value (enc b) y u → Value (enc a) x v → u < v := by
  induction B with
  | single B =>
    obtain ⟨ne, i, iK, rfl⟩ := B
    exact ⟨good_expand ga i, fun hu hv => enc_lt ga ne (by omega) (by omega) (by omega) hu hv⟩
  | tail _ B ih =>
    obtain ⟨gb, ih⟩ := ih
    obtain ⟨ne, i, iK, rfl⟩ := B
    refine ⟨good_expand gb i, fun hu hv => ?_⟩
    obtain ⟨w, hw⟩ := Value.total (good_enc gb) (show 0 < y by omega)
    have : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) xy
    exact (enc_lt gb ne (by omega) (by omega) (by omega) hu hw).trans (ih hw hv)

/-- **The control lemma.** The number of blocks is bounded by a value of f. -/
theorem walk_le {s b : Mat} {n y L v : ℕ} (gs : Good s) (W : Walk s n b y L) (hv : Value (enc s) n v) : L ≤ v := by
  have key : Good b ∧ ∀ u, Value (enc b) y u → L + u ≤ v := by
    induction W with
    | start => exact ⟨gs, fun u hu => by rw [Nat.zero_add]; exact hu.le_prefix (good_enc gs) (List.prefix_refl _) le_rfl hv⟩
    | @extend a b x y K L _ B hx xy h ih =>
      obtain ⟨ga, ih⟩ := ih
      obtain ⟨gb, low⟩ := block_lt hx xy h B ga
      refine ⟨gb, fun u hu => ?_⟩
      obtain ⟨w, hw⟩ := Value.total (good_enc ga) (show 0 < x by omega)
      have := low hu hw; have := ih w hw; omega
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · -- only the empty walk ends at clock 0
    cases W with
    | start => exact Nat.zero_le _
    | extend _ _ hx xy _ => omega
  · obtain ⟨u, hu⟩ := Value.total (good_enc key.1) hy
    have := key.2 u hu; omega

end LogicUnity.CrossRepo.MatrixTape

