import LogicUnity.CrossRepo.RoadMatrixTapeTypes
import LogicUnity.CrossRepo.MatrixTapeTotal

/-! Qi's f on matrices (`MatrixTape.Value`) is monotone: in the argument, under prefixes, and under covers.

* **`callsEnd`**: no good matrix has an infinite path of calls. No hypothesis: a good matrix is covered by a matrix
  (0^N)(1^N)…(k^N), and those have only finite paths of expansions (`RoadMatrixTapeTypes.acc_form`).
* `Value.total`: so f has a value on every good matrix, for every positive argument.
* **`Value.le_prefix`**, **`Value.le_cover`**: a prefix of `t`, and a good matrix covered by `t`, have at most the value of `t`,
  also for a smaller argument. -/
namespace LogicUnity.CrossRepo.MatrixTape

open LogicUnity.CrossRepo.ParentMatrix LogicUnity.CrossRepo.RoadMatrixCovers LogicUnity.CrossRepo.RoadMatrixBridge Relation

/-- The matrix with `k + 1` columns and `N` rows in which each column has the one before it as parent in all rows. -/
theorem cover_chain {P : Mat} (g : Good P) (ne : P ≠ []) :
    ∃ N k, Cover id P (form (PatMat.chain N k)) := by
  have pos : 0 < P.length := List.length_pos_iff.2 ne
  obtain ⟨N, hN⟩ : ∃ N, ∀ L ∈ P, L.length ≤ N :=
    ⟨(P.map List.length).sum, fun L hL => List.single_le_sum (by simp) _ (List.mem_map_of_mem hL)⟩
  refine ⟨N, P.length - 1, ⟨fun _ _ h _ => h, fun i hi => ?_, fun i hi => ?_, fun k j p e => ?_⟩⟩
  · simp only [form_length, PatMat.chain, List.length_map, List.length_range, id]; omega
  · simp only [form_length, PatMat.chain, List.length_map, List.length_range, id]; omega
  · have hj := lt_of_par e
    have pj := g.left _ _ _ e
    have kN : k < N := by
      simp only [par, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at e
      exact (List.getElem?_eq_some_iff.1 e).1.trans_le (hN _ (List.getElem_mem hj))
    have key : ∀ d j, d < j → j < P.length → ParentMatrix.Anc (form (PatMat.chain N (P.length - 1))) k d j := by
      intro d j dj
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj
        have s : par (form (PatMat.chain N (P.length - 1))) k (j + 1) = some j := by
          rw [par_form_chain (by omega)]; simp [kN]
        rcases Nat.lt_or_ge d j with h | h
        · exact .tail (ih h (by omega)) s
        · obtain rfl : d = j := by omega
          exact .single s
    exact key p j pj hj

/-- **No good matrix has an infinite path of calls.** -/
theorem callsEnd : CallsEnd := fun P g => by
  by_cases ne : P = []
  · subst ne
    refine ⟨_, fun Q h => ?_⟩
    exact absurd rfl h.expands.1
  · obtain ⟨N, k, C⟩ := cover_chain g ne
    exact acc_of_cover (acc_call_of_expands (RoadMatrixTapeTypes.acc_form _)).transGen (good_form _) P id g C

/-- f grows: `m * 2 ^ m ≤ f(P, m)`. -/
theorem Value.big {P : Mat} {m v : ℕ} (h : Value P m v) : m * 2 ^ m ≤ v := by
  induction h with
  | nil h => exact le_rfl
  | @zero S m v g e h f ih =>
    have up : ∀ i, i < 2 ^ m → g 0 ≤ g i ∧ g 0 * 2 ^ g 0 ≤ g (i + 1) := by
      intro i
      induction i with
      | zero => exact fun hi => ⟨le_rfl, ih 0 hi⟩
      | succ i ihi =>
        intro hi
        have h0 : g 0 ≤ g (i + 1) := (Nat.le_mul_of_pos_right _ (by positivity)).trans (ihi (by omega)).2
        exact ⟨h0, (Nat.mul_le_mul h0 (Nat.pow_le_pow_right (by norm_num) h0)).trans (ih (i + 1) hi)⟩
    have p : 0 < 2 ^ m := by positivity
    have := (up (2 ^ m - 1) (by omega)).2
    rwa [Nat.sub_add_cancel p, f, e] at this
  | one _ ih => exact ih
  | high _ _ _ ih => exact ih

theorem Value.lt {P : Mat} {m v : ℕ} (h : Value P m v) : m < v := by
  refine lt_of_lt_of_le ?_ h.big
  have := h.pos
  calc m < m * 2 := by omega
    _ ≤ m * 2 ^ m := Nat.mul_le_mul_left _ (by calc 2 = 2 ^ 1 := rfl
                                                  _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) this)

theorem snoc_inj {S S' : Mat} {L L' : Col} (e : S ++ [L] = S' ++ [L']) : S = S' ∧ L = L' := by
  obtain ⟨a, b⟩ := List.append_inj' e rfl
  exact ⟨a, (List.cons.inj b).1⟩

theorem Value.of_nil {m v : ℕ} (h : Value [] m v) : v = m * 2 ^ m := by
  generalize e : ([] : Mat) = P at h
  cases h with
  | nil _ => rfl
  | _ => simp at e

theorem Value.of_zero {S : Mat} {m v : ℕ} (h : Value (S ++ [[]]) m v) :
    ∃ g : ℕ → ℕ, g 0 = m ∧ (∀ i < 2 ^ m, Value S (g i) (g (i + 1))) ∧ g (2 ^ m) = v := by
  generalize e : S ++ [[]] = P at h
  cases h with
  | nil => simp at e
  | zero g a b c => obtain ⟨rfl, _⟩ := snoc_inj e; exact ⟨g, a, b, c⟩
  | one => have := (snoc_inj e).2; simp at this
  | high l2 => have := (snoc_inj e).2; subst this; simp at l2

theorem Value.of_one {S : Mat} {c m v : ℕ} (h : Value (S ++ [[c]]) m v) : Value (expandAt S [c] c (2 ^ m - 1)) m v := by
  generalize e : S ++ [[c]] = P at h
  cases h with
  | nil => simp at e
  | zero => have := (snoc_inj e).2; simp at this
  | one h =>
    obtain ⟨rfl, e'⟩ := snoc_inj e
    obtain rfl : c = _ := by simpa using e'
    exact h
  | high l2 => have := (snoc_inj e).2; subst this; simp at l2

theorem Value.of_high {S : Mat} {L : Col} {c m v : ℕ} (l2 : 2 ≤ L.length) (ec : L.getLast? = some c) (h : Value (S ++ [L]) m v) :
    Value (expandAt S L c 1) m v := by
  generalize e : S ++ [L] = P at h
  cases h with
  | nil => simp at e
  | zero => have := (snoc_inj e).2; subst this; simp at l2
  | one => have := (snoc_inj e).2; subst this; simp at l2
  | high _ ec' h => obtain ⟨rfl, rfl⟩ := snoc_inj e; rw [ec] at ec'; cases ec'; exact h

/-- f has a value on a good matrix, for every positive argument. -/
theorem Value.total {P : Mat} (g : Good P) {m : ℕ} (hm : 0 < m) : ∃ v, Value P m v := by
  have a := callsEnd P g
  induction a generalizing m with
  | intro P _ ih =>
    rcases List.eq_nil_or_concat P with rfl | ⟨S, L, rfl⟩
    · exact ⟨_, .nil hm⟩
    rw [List.concat_eq_append] at *
    rcases List.eq_nil_or_concat L with rfl | ⟨l, c, rfl⟩
    · have tot : ∀ x : {x : ℕ // 0 < x}, ∃ v : {x : ℕ // 0 < x}, Value S x v := fun x => by
        obtain ⟨v, h⟩ := ih S (.zero S) (good_left g) x.2
        exact ⟨⟨v, h.pos.trans h.lt⟩, h⟩
      choose F hF using tot
      refine ⟨_, .zero (fun i => (F^[i] ⟨m, hm⟩ : {x : ℕ // 0 < x}).1) rfl (fun i _ => ?_) rfl⟩
      simp only [Function.iterate_succ_apply']
      exact hF _
    · rw [List.concat_eq_append] at *
      rcases Nat.eq_zero_or_pos l.length with h0 | h0
      · obtain rfl := List.length_eq_zero_iff.1 h0
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        obtain ⟨v, h⟩ := ih _ (.one S c k) (good_expandAt g _) hm
        exact ⟨v, .one h⟩
      · have l2 : 2 ≤ (l ++ [c]).length := by simp; omega
        obtain ⟨v, h⟩ := ih _ (.high S _ c l2 (by simp)) (good_expandAt g _) hm
        exact ⟨v, .high l2 (by simp) h⟩

/-- An increasing step function, iterated. -/
theorem iter_le {R R' : ℕ → ℕ → Prop} (mono : ∀ {x y v w}, x ≤ y → R x v → R' y w → v ≤ w) (up : ∀ {y w}, R' y w → y < w)
    {g g' : ℕ → ℕ} {n n' : ℕ} (nn : n ≤ n') (h0 : g 0 ≤ g' 0) (hg : ∀ i < n, R (g i) (g (i + 1))) (hg' : ∀ i < n', R' (g' i) (g' (i + 1))) :
    g n ≤ g' n' := by
  have a : ∀ i ≤ n, g i ≤ g' i := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih => exact fun hi => mono (ih (by omega)) (hg i (by omega)) (hg' i (by omega))
  have b : ∀ d, n + d ≤ n' → g' n ≤ g' (n + d) := by
    intro d
    induction d with
    | zero => exact fun _ => le_rfl
    | succ d ih => exact fun hd => (ih (by omega)).trans (up (hg' (n + d) (by omega))).le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le nn
  exact (a n le_rfl).trans (b d le_rfl)

/-- **Prefixes and the argument.** -/
theorem Value.le_prefix {t : Mat} (g : Good t) : ∀ {Q : Mat}, Q <+: t → ∀ {m m' v w : ℕ}, m ≤ m' → Value Q m v → Value t m' w → v ≤ w := by
  have a := callsEnd t g
  induction a with
  | intro t _ ih =>
    intro Q pre m m' v w mm hv hw
    rcases List.eq_nil_or_concat t with rfl | ⟨S, L, rfl⟩
    · rw [List.prefix_nil.1 pre] at hv
      rw [hv.of_nil, hw.of_nil]
      exact Nat.mul_le_mul mm (Nat.pow_le_pow_right (by norm_num) mm)
    rw [List.concat_eq_append] at *
    have low : Q = S ++ [L] ∨ Q <+: S := List.prefix_concat_iff.1 (by simpa using pre)
    have mpos := hv.pos
    rcases List.eq_nil_or_concat L with rfl | ⟨l, c, rfl⟩
    · obtain ⟨g', a, b, rfl⟩ := hw.of_zero
      have IH := @ih S (.zero S) (good_left g)
      rcases low with rfl | low
      · obtain ⟨g1, a1, b1, rfl⟩ := hv.of_zero
        exact iter_le (R := fun x v => Value S x v) (R' := fun x v => Value S x v) (fun h x y => IH (List.prefix_refl S) h x y)
          (fun h => h.lt) (Nat.pow_le_pow_right (by norm_num) mm) (by omega) b1 b
      · have p : 0 < 2 ^ m' := by positivity
        refine (IH low (a.symm ▸ mm) hv (b 0 p)).trans ?_
        exact iter_le (R := fun x v => Value S x v) (R' := fun x v => Value S x v) (n := 1) (g := g') (fun h x y => IH (List.prefix_refl S) h x y)
          (fun h => h.lt) p le_rfl (fun i hi => b i (by omega)) b
    · rw [List.concat_eq_append] at *
      rcases Nat.eq_zero_or_pos l.length with h0 | h0
      · obtain rfl := List.length_eq_zero_iff.1 h0
        obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
        have IH := @ih _ (.one S c k) (good_expandAt g _)
        rcases low with rfl | low
        · exact IH (expandAt_prefix (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) mm) 1)) mm hv.of_one hw.of_one
        · exact IH (low.trans (List.prefix_append _ _)) mm hv hw.of_one
      · have l2 : 2 ≤ (l ++ [c]).length := by simp; omega
        have ec : (l ++ [c]).getLast? = some c := by simp
        have IH := @ih _ (.high S _ c l2 ec) (good_expandAt g _)
        rcases low with rfl | low
        · exact IH (List.prefix_refl _) mm (hv.of_high l2 ec) (hw.of_high l2 ec)
        · exact IH (low.trans (List.prefix_append _ _)) mm hv (hw.of_high l2 ec)

/-- If the last column of the covered matrix is zero, the last column of the covering one does not matter. -/
theorem cover_zero_last {S U : Mat} {L y : Col} {f : ℕ → ℕ} (g : Leftward (U ++ [L])) (C : Cover f (S ++ [[]]) (U ++ [L])) :
    Cover f (S ++ [[]]) (U ++ [y]) := by
  refine ⟨C.mono, fun i hi => by simpa using C.lt i hi, fun i hi => by simpa using C.last i hi, fun k j p e => ?_⟩
  have hj := lt_of_par e
  have jS : j < S.length := by
    by_contra no
    obtain rfl : j = S.length := by simp at hj; omega
    have := par_right S [[]] k 0
    rw [Nat.add_zero, e] at this; simp [par] at this
  have fj : f j < U.length := by
    have h1 := C.mono j S.length jS (by simp)
    have h2 := C.lt S.length (by simp)
    simp at h2; omega
  exact anc_agree g (C.edge k j p e) fun i hi => by rw [par_left _ (by omega), par_left _ (by omega)]

/-- What a call with argument `m` puts in place of `U ++ [l ++ [b]]`: the index. -/
def callIndex (l : Col) (m : ℕ) : ℕ := if l.length = 0 then 2 ^ m - 1 else 1

theorem callIndex_pos (l : Col) {m : ℕ} (hm : 0 < m) : 1 ≤ callIndex l m := by
  unfold callIndex; split_ifs
  · have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  · exact le_rfl

theorem callIndex_mono (l : Col) {m m' : ℕ} (h : m ≤ m') : callIndex l m ≤ callIndex l m' := by
  unfold callIndex; split_ifs
  · exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) h) 1
  · exact le_rfl

theorem value_call {U : Mat} {l : Col} {b m v : ℕ} (hm : 0 < m) : Value (U ++ [l ++ [b]]) m v →
    Value (expandAt U (l ++ [b]) b (callIndex l m)) m v ∧ Call (expandAt U (l ++ [b]) b (callIndex l m)) (U ++ [l ++ [b]]) := by
  intro h
  unfold callIndex
  split_ifs with h0
  · obtain rfl := List.length_eq_zero_iff.1 h0
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact ⟨h.of_one, .one U b k⟩
  · have l2 : 2 ≤ (l ++ [b]).length := by simp; omega
    exact ⟨h.of_high l2 (by simp), .high _ _ _ l2 (by simp)⟩

/-- **Covers.** A good matrix covered by `t` has at most the value of `t`. -/
theorem Value.le_cover {t : Mat} (gt : Good t) : ∀ {s : Mat} {f : ℕ → ℕ}, Good s → Cover f s t → ∀ {m m' v w : ℕ}, m ≤ m' →
    Value s m v → Value t m' w → v ≤ w := by
  have a := (callsEnd t gt).transGen
  induction a with
  | intro t acc ih =>
    intro s f gs C m m' v w mm hv hw
    have at' : Acc Call t := callsEnd t gt
    have mpos := hv.pos
    rcases List.eq_nil_or_concat s with rfl | ⟨S, x, rfl⟩
    · exact hv.le_prefix gt (List.nil_prefix) mm hw
    rw [List.concat_eq_append] at *
    rcases List.eq_nil_or_concat t with rfl | ⟨U, L, rfl⟩
    · have := C.lt 0 (by simp); simp at this
    rw [List.concat_eq_append] at *
    -- prefixes of what the call gives are below, and have at most the value `w`
    have below : ∀ (l' : Col) (b : ℕ) (Q : Mat), L = l' ++ [b] → Q <+: expandAt U (l' ++ [b]) b (callIndex l' m') →
        TransGen Call Q (U ++ [L]) ∧ ∃ u ≤ w, Value Q m' u := by
      rintro l' b Q rfl pre
      obtain ⟨hw', cl⟩ := value_call (mpos.trans_le mm) hw
      have gt' := good_expandAt gt (callIndex l' m')
      obtain ⟨u, hu⟩ := Value.total (good_prefix pre gt') (mpos.trans_le mm)
      refine ⟨?_, u, hu.le_prefix gt' pre le_rfl hw', hu⟩
      by_cases e : Q = expandAt U (l' ++ [b]) b (callIndex l' m')
      · exact e ▸ .single cl
      · exact .tail (prefix_below (callsEnd _ gt') Q pre e) cl
    have goodQ : ∀ {l' : Col} {b : ℕ} {Q : Mat}, L = l' ++ [b] → Q <+: expandAt U (l' ++ [b]) b (callIndex l' m') → Good Q := by
      rintro l' b Q rfl pre
      exact good_prefix pre (good_expandAt gt _)
    have firstCopy : ∀ {l' : Col} {b : ℕ}, L = l' ++ [b] →
        (expandAt U (l' ++ [b]) b 1).take (U.length + 1) <+: expandAt U (l' ++ [b]) b (callIndex l' m') := fun _ =>
      (List.take_prefix _ _).trans (expandAt_prefix (callIndex_pos _ (mpos.trans_le mm)))
    rcases List.eq_nil_or_concat x with rfl | ⟨l, c, rfl⟩
    · rcases List.eq_nil_or_concat L with rfl | ⟨l', b, rfl⟩
      · obtain ⟨Q, pre, D⟩ := C.dropLast gt.left
        have gU := good_left gt
        have low : TransGen Call Q (U ++ [[]]) := by
          by_cases e : Q = U
          · rw [e]; exact .single (.zero U)
          · exact .tail (prefix_below (callsEnd _ gU) Q pre e) (.zero U)
        obtain ⟨g, a, b, rfl⟩ := hv.of_zero
        obtain ⟨g', a', b', rfl⟩ := hw.of_zero
        refine iter_le (R := fun x v => Value S x v) (R' := fun x v => Value U x v) (fun {x y v w} h hx hy => ?_)
          (fun h => h.lt) (Nat.pow_le_pow_right (by norm_num) mm) (by omega) b b'
        obtain ⟨u, hu⟩ := Value.total (good_prefix pre gU) hy.pos
        exact (ih Q low (good_prefix pre gU) (good_left gs) D h hx hu).trans (hu.le_prefix gU pre le_rfl hy)
      · rw [List.concat_eq_append] at *
        have pre := firstCopy rfl
        obtain ⟨low, u, uw, hu⟩ := below _ _ _ rfl pre
        have gQ := goodQ rfl pre
        refine (ih _ low gQ gs (f := f) ?_ mm hv hu).trans uw
        have bU := control_lt gt
        obtain ⟨y, hy⟩ : ∃ y, (expandAt U (l' ++ [b]) b 1).take (U.length + 1) = U ++ [y] := by
          have len := expandAt_length (L := l' ++ [b]) bU 1
          obtain ⟨X, hX⟩ : ∃ X, expandAt U (l' ++ [b]) b 1 = U ++ X := ⟨_, rfl⟩
          rw [hX] at len ⊢
          rcases X with _ | ⟨z, Z⟩
          · simp at len; omega
          · exact ⟨z, by simp [List.take_append]⟩
        rw [hy]
        exact cover_zero_last gt.left C
    · rw [List.concat_eq_append] at *
      obtain ⟨fU, ll⟩ := last_high_cover C
      rcases List.eq_nil_or_concat L with rfl | ⟨l', b, rfl⟩
      · simp at ll
      rw [List.concat_eq_append] at *
      have ll : l.length ≤ l'.length := by simp at ll; omega
      by_cases al : l.length = l'.length ∧ b = f c
      · obtain ⟨le, rfl⟩ := al
        have il : callIndex l m = callIndex l' m := by simp only [callIndex, le]
        obtain ⟨f2, C2, _⟩ := C.rounds gs gt le (callIndex l m)
        obtain ⟨Q, pre, C3⟩ := C2.dropLast (rounds_step gt _).1.left
        have pre := pre.trans (expandAt_prefix (il ▸ callIndex_mono l' mm))
        obtain ⟨low, u, uw, hu⟩ := below _ _ _ rfl pre
        exact (ih _ low (goodQ rfl pre) (good_expandAt gs _) C3 mm (value_call mpos hv).1 hu).trans uw
      · have pre := firstCopy rfl
        obtain ⟨low, u, uw, hu⟩ := below _ _ _ rfl pre
        exact (ih _ low (goodQ rfl pre) gs (align_one gt C fU ll al) mm hv hu).trans uw

end LogicUnity.CrossRepo.MatrixTape

