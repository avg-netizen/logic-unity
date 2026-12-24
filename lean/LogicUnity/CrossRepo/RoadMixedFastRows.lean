import LogicUnity.CrossRepo.RoadMixedCostParse

/-!
# MIXED, FAST 1: where a payload ends

A row is *anchored at `t`* if its labels begin with 0, 1, 2, `t`.

* `rows_clean`: in the rows of a Mixed source only row 0 can be anchored at 3, if the base step has no such row.
* `read_cut`: hence the length of a payload can be read off the rows: it is the longest piece whose rows are images of the renaming and which has no row anchored at the image of 3 after its first row (`cut`). All other lengths tried by `Placement.read` fail.
-/

namespace LogicUnity.CrossRepo.RoadMixedFast

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.RoadMixedCost
open BOPath.Above BOPath.Above.Product
open Diagram (baseStep)
open BOGainMultiplication (stub)

variable {T L : ℕ → Pat} {R : Reader} {j k o : ℕ} {α : Type}

/-- The labels of the row begin with 0, 1, 2, `t`. -/
def anch (t : ℕ) (r : Row × ℕ) : Bool := r.1.take 4 == [0, 1, 2, t]

def Clean (P : Pat) : Prop := ∀ r ∈ P, anch 3 r = false

/-- A base step for the fast parser: a segment without a row anchored at 3. -/
structure Base (T : ℕ → Pat) : Prop where
  segm : Product.Segment T
  clean : ∀ j, 4 < j → Clean (T j)

theorem Clean.append {P Q : Pat} (h : Clean P) (k : Clean Q) : Clean (P ++ Q) := by
  intro r m
  rcases List.mem_append.mp m with m | m
  · exact h r m
  · exact k r m

theorem anch_node {t p j : ℕ} (hp : p ≠ 0) : anch t (nodeRow p j) = (p == t) := by
  simp [anch, nodeRow, hp]

theorem anch_map {f : ℕ → ℕ} (hf : ∀ x i, i ≤ 3 → f x = i → x = i) {r : Row × ℕ} (h : anch 3 r = false) : anch 3 (mapRow f r) = false := by
  by_contra c
  rw [Bool.not_eq_false] at c
  have c : (r.1.map f).take 4 = [0, 1, 2, 3] := by simpa [anch, mapRow] using c
  rw [← List.map_take] at c
  have e : r.1.take 4 = [0, 1, 2, 3] := by
    obtain ⟨a, l, e, h0, c⟩ := List.map_eq_cons_iff.mp c
    obtain ⟨b, l, rfl, h1, c⟩ := List.map_eq_cons_iff.mp c
    obtain ⟨c', l, rfl, h2, c⟩ := List.map_eq_cons_iff.mp c
    obtain ⟨d, l, rfl, h3, c⟩ := List.map_eq_cons_iff.mp c
    rw [e, hf a 0 (by omega) h0, hf b 1 (by omega) h1, hf c' 2 (by omega) h2, hf d 3 le_rfl h3, List.map_eq_nil_iff.mp c]
  simp [anch, e] at h

theorem anch_miss {f : ℕ → ℕ} (hf : ∀ x, f x ≠ 3) (r : Row × ℕ) : anch 3 (mapRow f r) = false := by
  by_contra c
  rw [Bool.not_eq_false] at c
  have c : (r.1.map f).take 4 = [0, 1, 2, 3] := by simpa [anch, mapRow] using c
  have : (3 : ℕ) ∈ r.1.map f := List.mem_of_mem_take (c ▸ (by simp : (3 : ℕ) ∈ [0, 1, 2, 3]))
  obtain ⟨x, _, e⟩ := List.mem_map.mp this
  exact hf x e

theorem Clean.lift {P : Pat} (h : Clean P) {s : ℕ} (hs : 4 ≤ s) (d : ℕ) : Clean (liftAt s d P) := by
  intro r' m
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp m
  exact anch_map (fun x i hi e => by unfold sh at e; split_ifs at e <;> omega) (h r hr)

theorem jump_miss {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (x : ℕ) : jump p d x ≠ 3 := by
  unfold jump sh; split_ifs <;> omega

theorem clean_rel {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (P : Pat) : Clean (relabel p d P) := by
  intro r m
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp m
  exact anch_miss (jump_miss hp hd) r

theorem clean_block (P : Pat) (h : 4 < j) (hk : j < k) : Clean (atBlock P j k) := by
  have p : Clean (pairAt j k) := by
    intro r m
    simp only [pairAt, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · simp [anch, back]
    · rw [anch_node (by omega)]; simp; omega
  have q : ∀ i, Clean (arityPair j k i) := by
    intro i r m
    simp only [arityPair, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · simp [anch, readAt]
    · rw [anch_node (by omega)]; simp; omega
  refine p.append ((q _).append (clean_rel ?_ ?_ P))
  · omega
  · simp only [arityPair, List.length_cons]; omega

theorem clean_step (g : Base T) (P Q : Pat) (h : 4 < j) : Clean (baseStep T P Q j) := by
  obtain ⟨R, e⟩ := g.segm.head j h
  have l : 0 < (T j).length := by rw [e]; simp
  refine (g.clean j h).append ((clean_block P h (by omega)).append (clean_rel ?_ ?_ Q))
  · omega
  · simp only [atBlock, extendBy, pairAt, List.length_append, List.length_cons]; omega

theorem clean_large (g : Base T) : Base (largeRows T) := by
  refine ⟨g.segm.movePosition.cap, fun j h => ?_⟩
  obtain ⟨R, e⟩ := g.segm.head j h
  have l : 0 < (T j).length := by rw [e]; simp
  have one : ∀ {r : Row × ℕ}, anch 3 r = false → Clean [r] := by
    intro r hr x m; rw [List.mem_singleton] at m; rw [m]; exact hr
  refine Clean.append (Clean.append (Clean.append (g.clean j h) (clean_block [] h (by omega))) (one ?_)) (one ?_)
  · simp [anch, readAt]
  · rw [anch_node (by omega)]; simp; omega

theorem step_head (g : Base T) (P Q : Pat) (h : 4 < j) : ∃ V, baseStep T P Q j = stub j :: V := by
  obtain ⟨R, e⟩ := g.segm.head j h
  exact ⟨R ++ _, by rw [baseStep, inscribe, Product.attach, e]; rfl⟩

/-- **Only row 0 of a Mixed source can be anchored at 3.** -/
theorem rows_clean (p : Mixed) : ∀ {T : ℕ → Pat}, Base T → Clean (p.rows T).tail := by
  induction p with
  | seed => intro T _; rw [Mixed.rows]; intro r m; revert r; decide
  | raise p ih => intro T g; exact ih (clean_large g)
  | move p q d kids w a b c =>
    intro T g
    have lp := rows_bound T p
    have lq := rows_bound T q
    rw [following_eq]
    unfold Mixed.Parse.assemble
    dsimp only
    set P := p.rows T with hP
    set Q := q.rows T
    have hj : 4 < slot P := slot_gt (by omega)
    have ho : 4 < slot (firstRows T P Q) := slot_gt (by rw [start_len]; omega)
    have hs : ∀ (s : Events) (xs : List ℕ), Clean (stream T (baseStep T P Q) (slot (firstRows T P Q)) xs s) := by
      intro s
      induction s with
      | nil => intro xs r m; exact absurd m List.not_mem_nil
      | cons e s ih =>
        intro xs
        refine Clean.append ?_ (ih _)
        cases e with
        | link i =>
          intro r m
          have m : r = _ := List.mem_singleton.mp m
          rw [m, anch_node (by omega)]; simp; omega
        | kid t =>
          have := base_pos T P Q (slot (firstRows T P Q))
          exact ((clean_step g P Q ho).append (clean_rel (by omega) (by omega) _)).lift (by omega) _
    have hne : P ≠ [] := by intro e; rw [e] at lp; simp at lp
    rw [firstRows, List.append_assoc, List.tail_append_of_ne_nil hne]
    exact (a g).append ((clean_step g P Q hj).append (hs _ _))

/-! ## The cut -/

/-- The row is an image of the renaming `s` with left inverse `b`. -/
def fits (s b : ℕ → ℕ) (r : Row × ℕ) : Bool := mapRow s (mapRow b r) == r

/-- Length of the payload at the head of the rows. -/
def cut (ok : Row × ℕ → Bool) (t : ℕ) : Pat → ℕ
  | [] => 0
  | r :: W => if ok r then 1 + (W.takeWhile fun r => ok r && !anch t r).length else 0

variable {ok : Row × ℕ → Bool} {t : ℕ} {W : Pat}

theorem while_ok {β : Type} (f : β → Bool) : ∀ (l : List β) (i : ℕ) (h : i < l.length), i < (l.takeWhile f).length → f l[i] = true
  | [], _, h, _ => absurd h (by simp)
  | a :: l, i, h, k => by
    rw [List.takeWhile_cons] at k
    split at k
    · next e =>
      cases i with
      | zero => exact e
      | succ i => exact while_ok f l i (by simpa using h) (by simpa using k)
    · simp at k

theorem while_stop {β : Type} (f : β → Bool) : ∀ (l : List β) (h : (l.takeWhile f).length < l.length), f (l[(l.takeWhile f).length]'h) = false
  | [], h => absurd h (by simp)
  | a :: l, h => by
    by_cases e : f a = true
    · have k : ((a :: l).takeWhile f).length = (l.takeWhile f).length + 1 := by rw [List.takeWhile_cons, if_pos e, List.length_cons]
      have h' : (l.takeWhile f).length < l.length := by rw [k] at h; simpa using h
      have := while_stop f l h'
      simp only [k, List.getElem_cons_succ]; exact this
    · have k : ((a :: l).takeWhile f).length = 0 := by rw [List.takeWhile_cons, if_neg e]; rfl
      simp only [k, List.getElem_cons_zero]; simpa using e

theorem cut_cons (r : Row × ℕ) : cut ok t (r :: W) = if ok r then 1 + (W.takeWhile fun r => ok r && !anch t r).length else 0 := rfl

theorem cut_le : cut ok t W ≤ W.length := by
  cases W with
  | nil => exact le_rfl
  | cons r W =>
    have := (List.takeWhile_sublist (fun r => ok r && !anch t r) (l := W)).length_le
    rw [cut_cons, List.length_cons]; split <;> omega

theorem cut_ok {i : ℕ} (h : i < W.length) (k : i < cut ok t W) : ok W[i] = true ∧ (0 < i → anch t W[i] = false) := by
  cases W with
  | nil => simp at h
  | cons r W =>
    rw [cut_cons] at k; split at k
    · next e =>
      cases i with
      | zero => exact ⟨e, fun c => absurd c (lt_irrefl 0)⟩
      | succ i =>
        have := while_ok (fun r => ok r && !anch t r) W i (by simpa using h) (by omega)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        simpa using this
    · omega

theorem cut_stop (h : cut ok t W < W.length) : ok W[cut ok t W] = false ∨ 0 < cut ok t W ∧ anch t W[cut ok t W] = true := by
  cases W with
  | nil => simp at h
  | cons r W =>
    by_cases e : ok r = true
    · have k : cut ok t (r :: W) = (W.takeWhile fun r => ok r && !anch t r).length + 1 := by rw [cut_cons, if_pos e]; omega
      have h' : (W.takeWhile fun r => ok r && !anch t r).length < W.length := by rw [k] at h; simpa using h
      have := while_stop _ W h'
      simp only [k, List.getElem_cons_succ]
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false'] at this
      rcases this with this | this
      · exact .inl this
      · exact .inr ⟨by omega, this⟩
    · have k : cut ok t (r :: W) = 0 := by rw [cut_cons, if_neg e]
      simp only [k, List.getElem_cons_zero]; exact .inl (by simpa using e)

theorem some_at {f : ℕ → Option α} {n N : ℕ} (hN : N < n) (h : ∀ i, i < n → i ≠ N → f i = none) : (List.range n).findSome? f = f N := by
  cases e : f N with
  | none =>
    rw [List.findSome?_eq_none_iff]
    intro i m
    by_cases c : i = N
    · rw [c, e]
    · exact h i (List.mem_range.mp m) c
  | some x =>
    cases r : (List.range n).findSome? f with
    | none => rw [List.findSome?_eq_none_iff] at r; rw [r N (List.mem_range.mpr hN)] at e; exact e
    | some y =>
      obtain ⟨i, hi, q⟩ := found r
      by_cases c : i = N
      · rw [← q, c, e]
      · rw [h i hi c] at q; cases q

theorem fit_all {s b : ℕ → ℕ} (V : Pat) : rename s (rename b V) = V ↔ ∀ r ∈ V, fits s b r = true := by
  simp only [rename, List.map_map]
  constructor
  · intro h r m
    have := (List.map_eq_map_iff (g := id)).mp (h.trans (List.map_id V).symm) r m
    simpa [fits] using this
  · intro h
    refine (List.map_eq_map_iff.mpr fun r m => ?_).trans (List.map_id V)
    simpa [fits] using h r m

theorem sound_nil (u : Sound T R) : R [] = none := by
  cases e : R [] with
  | none => rfl
  | some p => obtain ⟨_, h⟩ := u e; have := rows_bound T p; rw [h] at this; simp at this

/-- **The length of a payload can be read off the rows.** -/
theorem read_cut (g : Base T) (u : Sound T R) (a : Placement) (s b : ℕ → ℕ) (hs : ∀ P, a.send P = rename s P) (hb : ∀ P, a.back P = rename b P)
    (low : ∀ i, i < 3 → b i = i) (h3 : b (s 3) = 3) (U : Pat) (cont : Mixed → Pat → Option α)
    (dead : ∀ n, 0 < n → n < cut (fits s b) (s 3) (U.drop a.fixed.length) → ∀ p, cont p ((U.drop a.fixed.length).drop n) = none) :
    a.read R U cont = if U.take a.fixed.length = a.fixed then
      (R (rename b ((U.drop a.fixed.length).take (cut (fits s b) (s 3) (U.drop a.fixed.length))))).bind fun p => cont p ((U.drop a.fixed.length).drop (cut (fits s b) (s 3) (U.drop a.fixed.length)))
    else none := by
  unfold Placement.read
  split
  swap; · rfl
  dsimp only
  set W := U.drop a.fixed.length
  set N := cut (fits s b) (s 3) W with hN
  have nl : N ≤ W.length := cut_le
  rw [some_at (N := N) (by omega)]
  · rw [hs, hb, if_pos]
    rw [fit_all]
    intro r m
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp m
    rw [List.length_take] at hi
    rw [List.getElem_take]
    exact (cut_ok (by omega) (by omega : i < cut (fits s b) (s 3) W)).1
  · intro n hn ne
    rw [hs, hb]
    split
    swap; · rfl
    next fit =>
    rcases Nat.lt_or_ge n N with h | h
    · rcases Nat.eq_zero_or_pos n with z | z
      · rw [z, List.take_zero]
        change (R []).bind _ = none
        rw [sound_nil u]; rfl
      · cases R (rename b (W.take n)) with
        | none => rfl
        | some p => exact dead n z h p
    · have lt : N < W.length := by omega
      cases e : R (rename b (W.take n)) with
      | none => rfl
      | some p =>
        exfalso
        have inn : W[N] ∈ W.take n := List.mem_iff_getElem.mpr ⟨N, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
        rcases cut_stop lt with c | ⟨pos, c⟩
        · rw [(fit_all _).mp fit _ inn] at c; cases c
        · obtain ⟨_, er⟩ := u e
          have cl := rows_clean p g
          rw [er] at cl
          have tl : mapRow b W[N] ∈ (rename b (W.take n)).tail := by
            refine List.mem_iff_getElem.mpr ⟨N - 1, by simp [rename]; omega, ?_⟩
            simp only [rename, List.getElem_tail, List.getElem_map, List.getElem_take]
            congr 2; omega
          have := cl _ tl
          have c : W[N].1.take 4 = [0, 1, 2, s 3] := by simpa [anch] using c
          simp [anch, mapRow, ← List.map_take, c, low, h3] at this

end LogicUnity.CrossRepo.RoadMixedFast
