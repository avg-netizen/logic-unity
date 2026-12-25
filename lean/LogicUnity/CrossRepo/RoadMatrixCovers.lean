import LogicUnity.CrossRepo.ParentMatrix
import Mathlib.Tactic

/-! Covers of matrices in parent form, and calls. The idea (covers, alignment of the controls, the copied cover) is that of
hzyhhzy's `laver-table-results`; definitions and proofs here are our own.
* `Step`: one round of an expansion, `T = S ++ [L]` to `T' = S ++ copy ++ [L moved]`; it keeps `Good` and moves chains of ancestors.
* `Cover f s t`: `f` is strictly increasing, last column to last column, and sends parents to ancestors in the same row.
* `sim`: if `t` covers `s` and `s` calls `s'`, then `t` comes by at least one call to some `t'` that covers `s'`.
* `sigma`: a new zero column in front and a new bottom row in which the parent of each column is the column before it.
* `stack_call`, `follow`: an expansion of `s`, with any index, is followed by calls below `sigma (s ++ [0])`. The copies are
  made one after the other from a stack of equal last columns, which the limit step at the start provides.
* `expansionsEnd_of_callsEnd`, `infinite_calls`, `standard_acc`: if no good matrix has an infinite path of calls, then none has
  an infinite path of expansions, in particular no standard one. No hypothesis on the existence of ranks is left. -/
namespace LogicUnity.CrossRepo.RoadMatrixCovers
open ParentMatrix Relation

theorem par_left {P : Mat} (Q : Mat) {r j : ℕ} (h : j < P.length) : par (P ++ Q) r j = par P r j := by
  simp [par, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem par_right (P Q : Mat) (r j : ℕ) : par (P ++ Q) r (P.length + j) = par Q r j := by
  simp [par, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem lt_of_par {P : Mat} {r j p : ℕ} (h : par P r j = some p) : j < P.length := by
  by_contra no
  simp [par, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 no)] at h

theorem anc_lt {P : Mat} (hP : Leftward P) {r p j : ℕ} (h : Anc P r p j) : p < j := by
  induction h with
  | single h => exact hP _ _ _ h
  | tail _ h ih => exact ih.trans (hP _ _ _ h)

/-- Chains depend only on the columns up to their end. -/
theorem anc_agree {P P' : Mat} (hP : Leftward P) {r p j : ℕ} (h : Anc P r p j) (e : ∀ i ≤ j, par P' r i = par P r i) :
    Anc P' r p j := by
  induction h with
  | single h => exact .single ((e _ le_rfl).trans h)
  | tail _ h ih => exact (ih fun i hi => e i (hi.trans (hP _ _ _ h).le)).tail ((e _ le_rfl).trans h)

theorem par_down {P : Mat} (hP : Good P) {r k j p : ℕ} (kr : k ≤ r) (h : par P r j = some p) : Anc P k p j := by
  induction r generalizing j p with
  | zero => obtain rfl : k = 0 := by omega
            exact .single h
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le kr with rfl | l
    · exact .single h
    · have := hP.nest _ _ _ h
      clear h
      induction this with
      | single h => exact ih (by omega) h
      | tail _ h ih' => exact ih'.trans (ih (by omega) h)

theorem anc_down {P : Mat} (hP : Good P) {r k j p : ℕ} (kr : k ≤ r) (h : Anc P r p j) : Anc P k p j := by
  induction h with
  | single h => exact par_down hP kr h
  | tail _ h ih => exact ih.trans (par_down hP kr h)

theorem good_left {P Q : Mat} (h : Good (P ++ Q)) : Good P := by
  have l : Leftward P := fun r j p e => h.left r j p ((par_left Q (lt_of_par e)).trans e)
  refine ⟨l, fun r j p e => ?_⟩
  have j1 := lt_of_par e
  exact anc_agree h.left (h.nest r j p ((par_left Q j1).trans e)) fun i hi => (par_left Q (hi.trans_lt j1)).symm

theorem good_prefix {P Q : Mat} (h : Q <+: P) (g : Good P) : Good Q := by obtain ⟨X, rfl⟩ := h; exact good_left g

/-! ### One round -/

structure Step (T T' : Mat) (N c r d : ℕ) : Prop where
  len : T.length = N + 1
  len' : T'.length = N + d + 1
  cN : c + d = N
  d0 : 0 < d
  ctrl : par T r N = some c
  old : ∀ k j, j < N → par T' k j = par T k j
  move : ∀ k j, c < j → j ≤ N → par T' k (j + d) = (par T k j).map (sh c d)
  low : ∀ k < r, par T' k N = par T k N
  high : ∀ k, r ≤ k → par T' k N = par T k c

theorem sh_lt {c d p : ℕ} (h : p < c) : sh c d p = p := if_pos h
theorem sh_ge {c d p : ℕ} (h : c ≤ p) : sh c d p = p + d := if_neg (by omega)
theorem sh_mono {c d p q : ℕ} (h : p < q) : sh c d p < sh c d q := by unfold sh; split_ifs <;> omega

namespace Step
variable {T T' : Mat} {N c r d : ℕ}

theorem anc_old (H : Step T T' N c r d) (g : Leftward T) {k p j : ℕ} (h : Anc T k p j) (hj : j < N) : Anc T' k p j :=
  anc_agree g h fun i hi => H.old k i (by omega)

theorem anc_low (H : Step T T' N c r d) (g : Leftward T) {k p : ℕ} (kr : k < r) (h : Anc T k p N) : Anc T' k p N := by
  cases h with
  | single h => exact .single ((H.low k kr).trans h)
  | tail h e => exact (H.anc_old g h (g _ _ _ e)).tail ((H.low k kr).trans e)

theorem anc_high (H : Step T T' N c r d) (g : Leftward T) {k p : ℕ} (kr : r ≤ k) (h : Anc T k p c) : Anc T' k p N := by
  have := H.d0; have := H.cN
  cases h with
  | single h => exact .single ((H.high k kr).trans h)
  | tail h e => exact (H.anc_old g h (by have := g _ _ _ e; omega)).tail ((H.high k kr).trans e)

theorem anc_ctrl (H : Step T T' N c r d) (g : Good T) {k p : ℕ} (h : Anc T k p c) : Anc T' k p N := by
  rcases lt_or_ge k r with kr | kr
  · exact H.anc_low g.left kr (h.trans (par_down g kr.le H.ctrl))
  · exact H.anc_high g.left kr h

theorem anc_move (H : Step T T' N c r d) (g : Good T) {k p j : ℕ} (h : Anc T k p j) :
    Anc T' k (sh c d p) (sh c d j) := by
  have hc := H.cN; have hd := H.d0
  have edge : ∀ {p j}, par T k j = some p → j ≠ c → par T' k (sh c d j) = some (sh c d p) := by
    intro p j e jc
    have pj := g.left _ _ _ e
    have jN : j ≤ N := by have := lt_of_par e; rw [H.len] at this; omega
    rcases lt_or_ge j c with l | l
    · rw [sh_lt l, sh_lt (pj.trans l), H.old k j (by omega), e]
    · rw [sh_ge l, H.move k j (by omega) jN, e]; rfl
  have atc : ∀ {p}, Anc T k p c → Anc T' k (sh c d p) (sh c d c) := by
    intro p h
    rw [sh_lt (anc_lt g.left h), sh_ge le_rfl, hc]; exact H.anc_ctrl g h
  induction h with
  | @single j e =>
    by_cases jc : j = c
    · subst jc; exact atc (.single e)
    · exact .single (edge e jc)
  | @tail i j h e ih =>
    by_cases jc : j = c
    · subst jc; exact atc (h.tail e)
    · exact ih.tail (edge e jc)

theorem cases_col (H : Step T T' N c r d) {j : ℕ} (hj : j < T'.length) :
    j < N ∨ j = N ∨ ∃ i, c < i ∧ i ≤ N ∧ j = i + d := by
  rw [H.len'] at hj; have := H.cN
  rcases lt_trichotomy j N with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨j - d, by omega, by omega, by omega⟩)

theorem good (H : Step T T' N c r d) (g : Good T) : Good T' := by
  have hc := H.cN; have hd := H.d0
  constructor
  · intro k j p e
    rcases H.cases_col (lt_of_par e) with h | rfl | ⟨i, ci, iN, rfl⟩
    · rw [H.old k j h] at e; exact g.left _ _ _ e
    · rcases lt_or_ge k r with kr | kr
      · rw [H.low k kr] at e; exact g.left _ _ _ e
      · rw [H.high k kr] at e; have := g.left _ _ _ e; omega
    · rw [H.move k i ci iN] at e
      obtain ⟨q, e1, rfl⟩ := Option.map_eq_some_iff.1 e
      have := sh_mono (c := c) (d := d) (g.left _ _ _ e1)
      rwa [sh_ge ci.le] at this
  · intro k j p e
    rcases H.cases_col (lt_of_par e) with h | rfl | ⟨i, ci, iN, rfl⟩
    · rw [H.old _ j h] at e; exact H.anc_old g.left (g.nest _ _ _ e) h
    · rcases lt_or_ge (k + 1) r with kr | kr
      · rw [H.low _ kr] at e; exact H.anc_low g.left (by omega) (g.nest _ _ _ e)
      · rw [H.high _ kr] at e; exact H.anc_ctrl g (g.nest _ _ _ e)
    · rw [H.move _ i ci iN] at e
      obtain ⟨q, e1, rfl⟩ := Option.map_eq_some_iff.1 e
      have := H.anc_move g (g.nest _ _ _ e1)
      rwa [sh_ge ci.le] at this

end Step

/-! ### Covers -/

structure Cover (f : ℕ → ℕ) (s t : Mat) : Prop where
  mono : ∀ i j, i < j → j < s.length → f i < f j
  lt : ∀ i < s.length, f i < t.length
  last : ∀ i, i + 1 = s.length → f i + 1 = t.length
  edge : ∀ k j p, par s k j = some p → Anc t k (f p) (f j)

theorem Cover.refl (s : Mat) : Cover id s s := ⟨fun _ _ h _ => h, fun _ h => h, fun _ h => h, fun _ _ _ e => .single e⟩

theorem Cover.anc {f : ℕ → ℕ} {s t : Mat} (C : Cover f s t) {k p j : ℕ} (h : Anc s k p j) : Anc t k (f p) (f j) := by
  induction h with
  | single e => exact C.edge _ _ _ e
  | tail _ e ih => exact ih.trans (C.edge _ _ _ e)

theorem Cover.trans {f g : ℕ → ℕ} {s t u : Mat} (C : Cover f s t) (D : Cover g t u) : Cover (g ∘ f) s u :=
  ⟨fun i j ij js => D.mono _ _ (C.mono i j ij js) (C.lt j js), fun i h => D.lt _ (C.lt i h),
    fun i h => D.last _ (C.last i h), fun k j p e => D.anc (C.edge k j p e)⟩

/-- Without the last column, `s` is covered by a prefix that lacks at least the last column. -/
theorem Cover.dropLast {f : ℕ → ℕ} {S S' : Mat} {x y : Col} (gt : Leftward (S' ++ [y])) (C : Cover f (S ++ [x]) (S' ++ [y])) :
    ∃ Q, Q <+: S' ∧ Cover f S Q := by
  rcases Nat.eq_zero_or_pos S.length with h0 | h0
  · refine ⟨[], List.nil_prefix, ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 h0
    exact ⟨by simp, by simp, by simp, fun k j p e => absurd (lt_of_par e) (by simp)⟩
  have sl : (S ++ [x]).length = S.length + 1 := by simp
  have tl : (S' ++ [y]).length = S'.length + 1 := by simp
  have top := C.last S.length sl.symm
  have m := C.mono (S.length - 1) S.length (by omega) (by omega)
  have ql : (S'.take (f (S.length - 1) + 1)).length = f (S.length - 1) + 1 := by rw [List.length_take]; omega
  have le : ∀ i < S.length, f i ≤ f (S.length - 1) := fun i hi => by
    rcases Nat.eq_or_lt_of_le (show i ≤ S.length - 1 by omega) with rfl | l
    · exact le_rfl
    · exact (C.mono i _ l (by omega)).le
  refine ⟨S'.take (f (S.length - 1) + 1), List.take_prefix _ _, fun i j ij js => C.mono i j ij (by omega),
    fun i hi => by have := le i hi; omega, fun i hi => by rw [ql, show i = S.length - 1 by omega], fun k j p e => ?_⟩
  have hj := lt_of_par e
  refine anc_agree gt (C.edge k j p ((par_left [x] hj).trans e)) fun i hi => ?_
  have hi' : i < (S'.take (f (S.length - 1) + 1)).length := by have := le j hj; omega
  rw [← par_left (S'.drop (f (S.length - 1) + 1)) hi', List.take_append_drop, par_left _ (by omega)]

/-- **The copied cover.** Two rounds with the same control row and corresponding controls. -/
theorem Cover.step {f : ℕ → ℕ} {T T' U U' : Mat} {N c r d M b e : ℕ} (C : Cover f T U) (H : Step T T' N c r d)
    (K : Step U U' M b r e) (gT : Leftward T) (gU : Good U) (fc : f c = b) :
    ∃ f', Cover f' T' U' ∧ f' N = M := by
  have hc := H.cN; have hd := H.d0; have kc := K.cN; have kd := K.d0
  have lT := H.len; have lU := K.len
  have fN : f N = M := by have := C.last N H.len.symm; omega
  have small : ∀ i < N, f i < M := fun i hi => fN ▸ C.mono i N hi (by omega)
  have big : ∀ i, c ≤ i → i ≤ N → b ≤ f i := fun i ci iN => by
    rcases Nat.eq_or_lt_of_le ci with rfl | l
    · exact fc.ge
    · exact fc ▸ (C.mono c i l (by omega)).le
  let f' : ℕ → ℕ := fun j => if j < N then f j else f (j - d) + e
  have f1 : ∀ j < N, f' j = f j := fun j h => if_pos h
  have f2 : ∀ i, c ≤ i → f' (i + d) = f i + e := fun i h => by
    show (if _ then _ else _) = _; rw [if_neg (by omega), Nat.add_sub_cancel]
  have fNN : f' N = M := by have := f2 c le_rfl; rw [hc, fc, kc] at this; exact this
  have fs : ∀ p < N + 1, f' (sh c d p) = sh b e (f p) := fun p hp => by
    rcases lt_or_ge p c with l | l
    · rw [sh_lt l, f1 p (by omega), sh_lt (fc ▸ C.mono p c l (by omega))]
    · rw [sh_ge l, f2 p l, sh_ge (big p l (by omega))]
  refine ⟨f', ⟨fun i j ij hj => ?_, fun i hi => ?_, fun i hi => ?_, fun k j p e' => ?_⟩, fNN⟩
  · rw [H.len'] at hj
    rcases lt_or_ge j N with l | l
    · rw [f1 i (by omega), f1 j l]; exact C.mono i j ij (by omega)
    · obtain ⟨j, rfl⟩ : ∃ q, j = q + d := ⟨j - d, by omega⟩
      have bj := big j (by omega) (by omega)
      rw [f2 j (by omega)]
      rcases lt_or_ge i N with l' | l'
      · rw [f1 i l']; have := small i l'; omega
      · obtain ⟨i, rfl⟩ : ∃ q, i = q + d := ⟨i - d, by omega⟩
        rw [f2 i (by omega)]; have := C.mono i j (by omega) (by omega); omega
  · rw [H.len'] at hi; rw [K.len']
    rcases lt_or_ge i N with l | l
    · rw [f1 i l]; have := small i l; omega
    · obtain ⟨i, rfl⟩ : ∃ q, i = q + d := ⟨i - d, by omega⟩
      rw [f2 i (by omega)]; have := C.lt i (by omega); omega
  · rw [H.len'] at hi; rw [K.len']
    obtain rfl : i = N + d := by omega
    rw [f2 N (by omega), fN]
  · rcases H.cases_col (lt_of_par e') with h | rfl | ⟨i, ci, iN, rfl⟩
    · rw [H.old k j h] at e'
      have pj := gT _ _ _ e'
      rw [f1 j h, f1 p (by omega)]
      exact K.anc_old gU.left (C.edge _ _ _ e') (small j h)
    · rw [fNN]
      rcases lt_or_ge k r with kr | kr
      · rw [H.low k kr] at e'
        rw [f1 p (gT _ _ _ e')]
        exact K.anc_low gU.left kr (fN ▸ C.edge _ _ _ e')
      · rw [H.high k kr] at e'
        have := gT _ _ _ e'
        rw [f1 p (by omega)]
        exact K.anc_high gU.left kr (fc ▸ C.edge _ _ _ e')
    · rw [H.move k i ci iN] at e'
      obtain ⟨q, e1, rfl⟩ := Option.map_eq_some_iff.1 e'
      have := gT _ _ _ e1
      rw [fs q (by omega), ← sh_ge (d := d) ci.le, fs i (by omega)]
      exact K.anc_move gU (C.edge _ _ _ e1)

/-! ### Rounds of an expansion -/

/-- One copy, taken with the last column `l ++ [c]` over `S`. -/
def block (S : Mat) (l : Col) (c : ℕ) : Mat :=
  (l ++ (S.getD c []).drop l.length) :: (S.drop (c + 1)).map (List.map (sh c (S.length - c)))

theorem block_step {S : Mat} {l : Col} {c : ℕ} (cS : c < S.length) :
    Step (S ++ [l ++ [c]]) ((S ++ block S l c) ++ [(l ++ [c]).map (sh c (S.length - c))]) S.length c l.length (S.length - c) := by
  have bl : (block S l c).length = S.length - c := by simp [block]; omega
  have last : ∀ k, par (S ++ [l ++ [c]]) k S.length = (l ++ [c])[k]? := fun k => by
    have := par_right S [l ++ [c]] k 0; simpa [par] using this
  have first : ∀ k, par ((S ++ block S l c) ++ [(l ++ [c]).map (sh c (S.length - c))]) k S.length =
      (l ++ (S.getD c []).drop l.length)[k]? := fun k => by
    rw [List.append_assoc]
    have := par_right S (block S l c ++ [(l ++ [c]).map (sh c (S.length - c))]) k 0
    simpa [par, block] using this
  refine ⟨by simp, by simp [bl]; omega, by omega, by omega, by rw [last]; simp, fun k j h => ?_, fun k j cj jN => ?_, fun k kr => ?_, fun k kr => ?_⟩
  · rw [List.append_assoc, par_left _ h, par_left _ h]
  · rcases Nat.eq_or_lt_of_le jN with rfl | l'
    · rw [last]
      have := par_right (S ++ block S l c) [(l ++ [c]).map (sh c (S.length - c))] k 0
      rw [List.length_append, bl, Nat.add_zero] at this
      rw [this]; simp only [par, List.getD_cons_zero, List.getElem?_map]
    · rw [par_left _ l', List.append_assoc, show j + (S.length - c) = S.length + (j - c) by omega, par_right,
        par_left _ (by omega)]
      obtain ⟨i, rfl⟩ : ∃ i, j = c + 1 + i := ⟨j - (c + 1), by omega⟩
      have : c + 1 + i - c = i + 1 := by omega
      simp only [par, block, this, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_drop,
        List.getElem?_eq_getElem l', Option.map_some, Option.getD_some]
  · rw [first, last, List.getElem?_append_left kr, List.getElem?_append_left kr]
  · rw [first, par_left _ cS, List.getElem?_append_right kr, List.getElem?_drop, show l.length + (k - l.length) = k by omega]; rfl

/-- The matrix after `n` rounds, with the moved last column. -/
def rounds (S : Mat) (l : Col) (c n : ℕ) : Mat :=
  expandAt S (l ++ [c]) c n ++ [(l ++ [c]).map (sh c (n * (S.length - c)))]

theorem expandAt_succ (S : Mat) (L : Col) (c n : ℕ) : expandAt S L c (n + 1) = expandAt S L c n ++ copyBlock S L c n := by
  simp [expandAt, List.range_succ]

theorem copy_length {S : Mat} {L : Col} {c : ℕ} (cS : c < S.length) (i : ℕ) : (copyBlock S L c i).length = S.length - c := by
  simp [copyBlock]; omega

theorem expandAt_length {S : Mat} {L : Col} {c : ℕ} (cS : c < S.length) (n : ℕ) :
    (expandAt S L c n).length = S.length + n * (S.length - c) := by
  induction n with
  | zero => simp [expandAt]
  | succ n ih => rw [expandAt_succ, List.length_append, ih, copy_length cS]; ring

theorem sh_sh (c d a p : ℕ) : sh (c + a) d (sh c a p) = sh c (a + d) p := by
  unfold sh; split_ifs <;> omega

/-- Every copy is the first copy of the round before. -/
theorem copy_eq_block {S : Mat} {l : Col} {c : ℕ} (cS : c < S.length) (n : ℕ) :
    copyBlock S (l ++ [c]) c n =
      block (expandAt S (l ++ [c]) c n) (l.map (sh c (n * (S.length - c)))) (c + n * (S.length - c)) := by
  have len := expandAt_length (L := l ++ [c]) cS n
  have dd : (expandAt S (l ++ [c]) c n).length - (c + n * (S.length - c)) = S.length - c := by rw [len]; omega
  unfold block
  rw [dd]
  cases n with
  | zero => simp [copyBlock, expandAt]
  | succ n =>
    have len' := expandAt_length (L := l ++ [c]) cS n
    have e : c + (n + 1) * (S.length - c) = (expandAt S (l ++ [c]) c n).length := by
      rw [len', Nat.succ_mul]; omega
    have h1 : (expandAt S (l ++ [c]) c (n + 1)).getD (c + (n + 1) * (S.length - c)) [] = (copyBlock S (l ++ [c]) c n).getD 0 [] := by
      rw [e, expandAt_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self, List.getD_eq_getElem?_getD]
    have h2 : (expandAt S (l ++ [c]) c (n + 1)).drop (c + (n + 1) * (S.length - c) + 1) = (copyBlock S (l ++ [c]) c n).drop 1 := by
      rw [e, expandAt_succ, ← List.drop_drop, List.drop_left]
    rw [h1, h2]
    simp only [copyBlock, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.map_map, List.length_map]
    congr 1
    · simp
    · refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp, sh_sh]
      congr 1; ring

theorem rounds_step {S : Mat} {l : Col} {c : ℕ} (g : Good (S ++ [l ++ [c]])) (n : ℕ) :
    Good (rounds S l c n) ∧ Step (rounds S l c n) (rounds S l c (n + 1)) (S.length + n * (S.length - c))
      (c + n * (S.length - c)) l.length (S.length - c) := by
  have ent : ∀ p ∈ l ++ [c], p < S.length := fun p hp => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hp
    exact g.left k S.length p (by have := par_right S [l ++ [c]] k 0; rw [Nat.add_zero] at this; rw [this]; simpa [par] using hk)
  have cS : c < S.length := ent c (by simp)
  have main : ∀ n, Good (rounds S l c n) → Step (rounds S l c n) (rounds S l c (n + 1)) (S.length + n * (S.length - c))
      (c + n * (S.length - c)) l.length (S.length - c) := by
    intro n gn
    have len := expandAt_length (L := l ++ [c]) cS n
    have key := block_step (S := expandAt S (l ++ [c]) c n) (l := l.map (sh c (n * (S.length - c)))) (c := c + n * (S.length - c))
      (by rw [len]; omega)
    rw [← copy_eq_block cS, ← expandAt_succ, len, show S.length + n * (S.length - c) - (c + n * (S.length - c)) = S.length - c by omega,
      List.length_map] at key
    have e1 : l.map (sh c (n * (S.length - c))) ++ [c + n * (S.length - c)] = (l ++ [c]).map (sh c (n * (S.length - c))) := by
      simp [sh]
    have e2 : ((l ++ [c]).map (sh c (n * (S.length - c)))).map (sh (c + n * (S.length - c)) (S.length - c)) =
        (l ++ [c]).map (sh c ((n + 1) * (S.length - c))) := by
      rw [List.map_map]; refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp, sh_sh]; congr 1; ring
    rw [e1, e2] at key
    exact key
  have gd : ∀ n, Good (rounds S l c n) := by
    intro n
    induction n with
    | zero =>
      have : (l ++ [c]).map (sh c 0) = l ++ [c] := by
        conv_rhs => rw [← List.map_id (l ++ [c])]
        exact List.map_congr_left fun p _ => by unfold sh; split_ifs <;> simp
      simpa [rounds, expandAt, this] using g
    | succ n ih => exact (main n ih).good ih
  exact ⟨gd n, main n (gd n)⟩

theorem rounds_zero (S : Mat) (l : Col) (c : ℕ) : rounds S l c 0 = S ++ [l ++ [c]] := by
  have : (l ++ [c]).map (sh c 0) = l ++ [c] := by
    conv_rhs => rw [← List.map_id (l ++ [c])]
    exact List.map_congr_left fun p _ => by unfold sh; split_ifs <;> simp
  simp [rounds, expandAt, this]

theorem good_expandAt {S : Mat} {l : Col} {c : ℕ} (g : Good (S ++ [l ++ [c]])) (n : ℕ) : Good (expandAt S (l ++ [c]) c n) :=
  good_left (rounds_step g n).1

/-- Aligned covers go over to the expansions with the same index. -/
theorem Cover.rounds {f : ℕ → ℕ} {S S' : Mat} {l l' : Col} {c : ℕ} (g : Good (S ++ [l ++ [c]])) (g' : Good (S' ++ [l' ++ [f c]]))
    (ll : l.length = l'.length) (C : Cover f (S ++ [l ++ [c]]) (S' ++ [l' ++ [f c]])) (n : ℕ) :
    ∃ h, Cover h (rounds S l c n) (RoadMatrixCovers.rounds S' l' (f c) n) ∧ h (c + n * (S.length - c)) = f c + n * (S'.length - f c) := by
  induction n with
  | zero => rw [rounds_zero, rounds_zero]; exact ⟨f, C, by simp⟩
  | succ n ih =>
    obtain ⟨h, D, e⟩ := ih
    obtain ⟨gn, H⟩ := rounds_step g n
    obtain ⟨gn', K⟩ := rounds_step g' n
    rw [← ll] at K
    obtain ⟨h', D', e'⟩ := D.step H K gn.left gn' e
    refine ⟨h', D', ?_⟩
    have a := H.cN; have b := K.cN
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc, a, b]; exact e'

/-- One round more, in terms of the state after `n` rounds. -/
theorem round_eq {S : Mat} {l : Col} {c : ℕ} (cS : c < S.length) (n : ℕ) :
    expandAt S (l ++ [c]) c (n + 1) = expandAt S (l ++ [c]) c n ++
        block (expandAt S (l ++ [c]) c n) (l.map (sh c (n * (S.length - c)))) (c + n * (S.length - c)) ∧
      (l ++ [c]).map (sh c (n * (S.length - c))) = l.map (sh c (n * (S.length - c))) ++ [c + n * (S.length - c)] ∧
      (l ++ [c]).map (sh c ((n + 1) * (S.length - c))) = ((l ++ [c]).map (sh c (n * (S.length - c)))).map
        (sh (c + n * (S.length - c)) ((expandAt S (l ++ [c]) c n).length - (c + n * (S.length - c)))) := by
  refine ⟨by rw [expandAt_succ, copy_eq_block cS], by simp [sh], ?_⟩
  have e := expandAt_length (L := l ++ [c]) cS n
  rw [e, show S.length + n * (S.length - c) - (c + n * (S.length - c)) = S.length - c by omega, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp, sh_sh]; congr 1; ring

/-! ### Calls -/

/-- A proper prefix is reached by calls. -/
theorem prefix_below {P : Mat} (h : Acc Call P) : ∀ Q, Q <+: P → Q ≠ P → TransGen Call Q P := by
  induction h with
  | intro P _ ih =>
    intro Q pre ne
    rcases List.eq_nil_or_concat P with rfl | ⟨S, L, rfl⟩
    · exact absurd (List.prefix_nil.1 pre) ne
    rw [List.concat_eq_append] at *
    have QS : Q <+: S := (List.prefix_concat_iff.1 (by simpa using pre)).resolve_left (by simpa using ne)
    have go : ∀ X, Call X (S ++ [L]) → S <+: X → TransGen Call Q (S ++ [L]) := by
      intro X hX SX
      by_cases e : Q = X
      · exact .single (e ▸ hX)
      · exact .tail (ih X hX Q (QS.trans SX) e) hX
    rcases List.eq_nil_or_concat L with rfl | ⟨l, c, rfl⟩
    · exact go S (.zero S) (List.prefix_refl S)
    · rw [List.concat_eq_append] at *
      rcases Nat.eq_zero_or_pos l.length with h0 | h0
      · obtain rfl := List.length_eq_zero_iff.1 h0
        exact go _ (.one S c 0) (List.prefix_append _ _)
      · exact go _ (.high S _ c (by simp; omega) (by simp)) (List.prefix_append _ _)

/-- **Alignment.** By calls the covering matrix gets a last column of the same height with the corresponding control. -/
theorem align {S : Mat} {l : Col} {c : ℕ} {t : Mat} (h : Acc (TransGen Call) t) : Good t → ∀ f, Cover f (S ++ [l ++ [c]]) t →
    ∃ S' l' f', ReflTransGen Call (S' ++ [l' ++ [f' c]]) t ∧ Good (S' ++ [l' ++ [f' c]]) ∧ l.length = l'.length ∧
      Cover f' (S ++ [l ++ [c]]) (S' ++ [l' ++ [f' c]]) := by
  induction h with
  | intro t acc ih =>
    intro g f C
    have sl : (S ++ [l ++ [c]]).length = S.length + 1 := by simp
    have top := C.last S.length sl.symm
    rcases List.eq_nil_or_concat t with rfl | ⟨U, L, rfl⟩
    · simp at top
    rw [List.concat_eq_append] at *
    have fU : f S.length = U.length := by simp at top; exact top
    have lastS : ∀ k, par (S ++ [l ++ [c]]) k S.length = (l ++ [c])[k]? := fun k => by
      have := par_right S [l ++ [c]] k 0; simpa [par] using this
    have lastU : ∀ k, par (U ++ [L]) k U.length = L[k]? := fun k => by
      have := par_right U [L] k 0; simpa [par] using this
    -- the last column of `t` is at least as high
    have anc : Anc (U ++ [L]) l.length (f c) U.length := fU ▸ C.edge l.length S.length c (by rw [lastS]; simp)
    have high : l.length < L.length := by
      obtain ⟨q, _, e⟩ : ∃ q, True ∧ L[l.length]? = some q := by
        cases anc with
        | single e => exact ⟨_, trivial, (lastU _).symm.trans e⟩
        | tail _ e => exact ⟨_, trivial, (lastU _).symm.trans e⟩
      exact (List.getElem?_eq_some_iff.1 e).1
    rcases List.eq_nil_or_concat L with rfl | ⟨l', b, rfl⟩
    · simp at high
    rw [List.concat_eq_append] at *
    have ll : l.length ≤ l'.length := by simp at high; omega
    by_cases al : l.length = l'.length ∧ b = f c
    · obtain ⟨al, rfl⟩ := al
      exact ⟨U, l', f, .refl, g, al, C⟩
    -- one call, then the prefix that ends with the first new column
    have call : Call (expandAt U (l' ++ [b]) b 1) (U ++ [l' ++ [b]]) := by
      rcases Nat.eq_zero_or_pos l'.length with h0 | h0
      · obtain rfl := List.length_eq_zero_iff.1 h0
        exact .one U b 0
      · exact .high U _ b (by simp; omega) (by simp)
    obtain ⟨_, K⟩ := rounds_step g 0
    have g1 := (rounds_step g 1).1
    have ge := good_expandAt g 1
    rw [rounds_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at K
    set W := expandAt U (l' ++ [b]) b 1 with hW
    have Wl : W.length = U.length + (U.length - b) := by
      rw [hW, expandAt_length (by have := K.cN; have := K.d0; omega)]; omega
    have Ql : (W.take (U.length + 1)).length = U.length + 1 := by rw [List.length_take]; have := K.d0; omega
    have parQ : ∀ k i, i ≤ U.length → par (W.take (U.length + 1)) k i = par (RoadMatrixCovers.rounds U l' b 1) k i := fun k i hi => by
      rw [RoadMatrixCovers.rounds, ← hW, par_left _ (by rw [Wl]; have := K.d0; omega)]
      conv_rhs => rw [← List.take_append_drop (U.length + 1) W]
      rw [par_left _ (by omega)]
    have below : TransGen Call (W.take (U.length + 1)) (U ++ [l' ++ [b]]) := by
      by_cases e : W.take (U.length + 1) = W
      · rw [e]; exact .single call
      · exact .tail (prefix_below (acc_transGen_iff.1 (acc _ (.single call))) _ (List.take_prefix _ _) e) call
    have C' : Cover f (S ++ [l ++ [c]]) (W.take (U.length + 1)) := by
      refine ⟨C.mono, fun i hi => ?_, fun i hi => ?_, fun k j p e => ?_⟩
      · have := C.lt i hi; rw [Ql]; simpa using this
      · have := C.last i hi; rw [Ql]; simpa using this
      · have a := C.edge k j p e
        have hj := lt_of_par e
        have hjU : f j ≤ U.length := by have := C.lt j hj; simp at this; omega
        suffices h : Anc (RoadMatrixCovers.rounds U l' b 1) k (f p) (f j) from
          anc_agree g1.left h fun i hi => parQ k i (hi.trans hjU)
        rcases Nat.eq_or_lt_of_le (show j ≤ S.length by omega) with rfl | hj'
        · rw [fU] at a ⊢
          rcases lt_or_ge k l'.length with kr | kr
          · exact K.anc_low g.left kr a
          · rw [lastS] at e
            have hk := (List.getElem?_eq_some_iff.1 e).1
            have hk : k ≤ l.length := by simp at hk; omega
            obtain rfl : k = l.length := by omega
            have pc : p = c := by simpa using e.symm
            subst pc
            have same : l.length = l'.length := by omega
            refine K.anc_high g.left kr ?_
            have cb : par (U ++ [l' ++ [b]]) l.length U.length = some b := by rw [lastU, same]; simp
            cases a with
            | single e => rw [cb] at e; exact absurd ⟨same, Option.some.inj e⟩ al
            | tail a e => rw [cb] at e; exact Option.some.inj e ▸ a
        · refine K.anc_old g.left a ?_
          have := C.mono j S.length hj' (by omega); omega
    obtain ⟨S', l'', f', r, rest⟩ := ih _ below (good_prefix (List.take_prefix _ _) ge) f C'
    exact ⟨S', l'', f', r.trans below.to_reflTransGen, rest⟩

/-- **Simulation.** A covering matrix follows every call by at least one call. -/
theorem sim {s s' t : Mat} {f : ℕ → ℕ} (at' : Acc Call t) (gs : Good s) (gt : Good t) (C : Cover f s t) (h : Call s' s) :
    ∃ t' f', TransGen Call t' t ∧ Good t' ∧ Cover f' s' t' := by
  have nz : ∀ (S : Mat) (l : Col) (c n : ℕ), Good (S ++ [l ++ [c]]) → Cover f (S ++ [l ++ [c]]) t →
      (∀ (S' : Mat) (l' : Col) (b : ℕ), l.length = l'.length → Call (expandAt S' (l' ++ [b]) b n) (S' ++ [l' ++ [b]])) →
      ∃ t' f', TransGen Call t' t ∧ Good t' ∧ Cover f' (expandAt S (l ++ [c]) c n) t' := by
    intro S l c n gs C hc
    obtain ⟨S', l', f1, r, g', ll, C1⟩ := align at'.transGen gt f C
    obtain ⟨f2, C2, _⟩ := C1.rounds gs g' ll n
    obtain ⟨Q, pre, C3⟩ := C2.dropLast (rounds_step g' n).1.left
    have call := hc S' l' (f1 c) ll
    have low : TransGen Call Q t := by
      have one : TransGen Call (expandAt S' (l' ++ [f1 c]) (f1 c) n) t := TransGen.head' call r
      by_cases e : Q = expandAt S' (l' ++ [f1 c]) (f1 c) n
      · rw [e]; exact one
      · exact (prefix_below (acc_transGen_iff.1 (at'.transGen.inv one)) Q pre e).trans one
    exact ⟨Q, f2, low, good_prefix pre (good_expandAt g' n), C3⟩
  cases h with
  | zero =>
    have top := C.last s'.length (by simp)
    rcases List.eq_nil_or_concat t with rfl | ⟨U, L, rfl⟩
    · simp at top
    rw [List.concat_eq_append] at *
    obtain ⟨Q, pre, D⟩ := C.dropLast gt.left
    refine ⟨Q, f, prefix_below at' Q (pre.trans (List.prefix_append _ _)) fun e => ?_, good_prefix pre (good_left gt), D⟩
    have := pre.length_le; rw [e] at this; simp at this
  | one S c m =>
    refine nz S [] c _ gs C fun S' l' b h => ?_
    obtain rfl := List.length_eq_zero_iff.1 h.symm
    exact .one S' b m
  | high S L c h2 e =>
    obtain ⟨l, rfl⟩ : ∃ l, L = l ++ [c] := ⟨L.dropLast, (List.dropLast_append_getLast? c e).symm⟩
    exact nz S l c 1 gs C fun S' l' b h => .high S' _ b (by simp at h2 ⊢; omega) (by simp)

theorem call_good {s s' : Mat} (gs : Good s) (h : Call s' s) : Good s' := by
  cases h with
  | zero => exact good_left gs
  | one S c m => exact good_expandAt (l := []) gs _
  | high S L c h2 e =>
    obtain ⟨l, rfl⟩ : ∃ l, L = l ++ [c] := ⟨L.dropLast, (List.dropLast_append_getLast? c e).symm⟩
    exact good_expandAt gs 1

/-- The same for a path of calls. -/
theorem sims {s s' t : Mat} {f : ℕ → ℕ} (a : Acc Call t) (gs : Good s) (gt : Good t) (C : Cover f s t)
    (h : TransGen Call s' s) : Good s' ∧ ∃ t' f', TransGen Call t' t ∧ Good t' ∧ Cover f' s' t' := by
  induction h using TransGen.head_induction_on with
  | single h => exact ⟨call_good gs h, sim a gs gt C h⟩
  | head h _ ih =>
    obtain ⟨g, t1, f1, l, g1, D⟩ := ih
    obtain ⟨t2, f2, l2, g2, D2⟩ := sim (acc_transGen_iff.1 (a.transGen.inv l)) g g1 D h
    exact ⟨call_good g h, t2, f2, l2.trans l, g2, D2⟩

/-- A covered matrix has no infinite path of calls if the covering one has none. -/
theorem acc_of_cover {t : Mat} (h : Acc (TransGen Call) t) : Good t → ∀ s f, Good s → Cover f s t → Acc Call s := by
  induction h with
  | intro t acc ih =>
    intro gt s f gs C
    refine ⟨s, fun s' hs => ?_⟩
    obtain ⟨t', f', l, g, D⟩ := sim (acc_transGen_iff.1 ⟨t, acc⟩) gs gt C hs
    exact ih t' l g s' f' (call_good gs hs) D

/-! ### The matrix `sigma P` -/

/-- A new zero column in front, and a new bottom row in which the parent of each column is the column before it. -/
def lift (n : ℕ) : Mat → Mat
  | [] => []
  | L :: P => (n :: L.map (· + 1)) :: lift (n + 1) P
def sigma (P : Mat) : Mat := [] :: lift 0 P

@[simp] theorem lift_length (n : ℕ) (P : Mat) : (lift n P).length = P.length := by
  induction P generalizing n with
  | nil => rfl
  | cons L P ih => simp [lift, ih]
@[simp] theorem sigma_length (P : Mat) : (sigma P).length = P.length + 1 := by simp [sigma]
theorem lift_append (n : ℕ) (P Q : Mat) : lift n (P ++ Q) = lift n P ++ lift (n + P.length) Q := by
  induction P generalizing n with
  | nil => simp [lift]
  | cons L P ih => simp [lift, ih, Nat.add_assoc, Nat.add_comm 1]
theorem sigma_append (P Q : Mat) : sigma (P ++ Q) = sigma P ++ lift P.length Q := by simp [sigma, lift_append]
theorem lift_get (n : ℕ) (P : Mat) (j : ℕ) : (lift n P)[j]? = (P[j]?).map fun L => (n + j) :: L.map (· + 1) := by
  induction P generalizing n j with
  | nil => simp [lift]
  | cons L P ih => cases j with
    | zero => simp [lift]
    | succ j => simp [lift, ih, Nat.add_assoc, Nat.add_comm 1]

theorem par_sigma_zero (P : Mat) {j : ℕ} (h : j < P.length) : par (sigma P) 0 (j + 1) = some j := by
  simp [par, sigma, List.getD_eq_getElem?_getD, lift_get, List.getElem?_eq_getElem h]
theorem par_sigma_succ (P : Mat) (r j : ℕ) : par (sigma P) (r + 1) (j + 1) = (par P r j).map (· + 1) := by
  rcases lt_or_ge j P.length with h | h
  · simp [par, sigma, List.getD_eq_getElem?_getD, lift_get, List.getElem?_eq_getElem h]
  · simp [par, sigma, List.getD_eq_getElem?_getD, lift_get, List.getElem?_eq_none h]
theorem par_sigma_col (P : Mat) (r : ℕ) : par (sigma P) r 0 = none := by simp [par, sigma]

theorem good_sigma {P : Mat} (g : Good P) : Good (sigma P) := by
  have low : ∀ j, j < P.length + 1 → ∀ p < j, Anc (sigma P) 0 p j := by
    intro j
    induction j with
    | zero => intro _ p h; omega
    | succ j ih =>
      intro hj p h
      have e := par_sigma_zero P (show j < P.length by omega)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | l
      · exact .single e
      · exact (ih (by omega) p l).tail e
  have up : ∀ r p j, Anc P r p j → Anc (sigma P) (r + 1) (p + 1) (j + 1) := by
    intro r p j h
    induction h with
    | single e => exact .single (by rw [par_sigma_succ, e]; rfl)
    | tail _ e ih => exact ih.tail (by rw [par_sigma_succ, e]; rfl)
  have left : Leftward (sigma P) := by
    intro r j p e
    cases j with
    | zero => simp [par_sigma_col] at e
    | succ j =>
      cases r with
      | zero =>
        have hj := lt_of_par e
        rw [par_sigma_zero P (by simpa using hj)] at e; simp at e; omega
      | succ r =>
        rw [par_sigma_succ] at e
        obtain ⟨q, e1, rfl⟩ := Option.map_eq_some_iff.1 e
        have := g.left _ _ _ e1; omega
  refine ⟨left, fun r j p e => ?_⟩
  cases r with
  | zero => exact low j (by have := lt_of_par e; simpa using this) p (left _ _ _ e)
  | succ r =>
    cases j with
    | zero => simp [par_sigma_col] at e
    | succ j =>
      rw [par_sigma_succ] at e
      obtain ⟨q, e1, rfl⟩ := Option.map_eq_some_iff.1 e
      exact up _ _ _ (g.nest _ _ _ e1)

/-! ### Expansions of `s` against calls from `sigma (s ++ [0])` -/

/-- New columns `D` between `A` and `Z`: a cover without change of the parents. -/
theorem cover_insert (A D Z : Mat) (hZ : Z ≠ []) (hA : Leftward (A ++ Z)) :
    Cover (sh A.length D.length) (A ++ Z) ((A ++ D) ++ Z.map (List.map (sh A.length D.length))) := by
  have zl : 0 < Z.length := List.length_pos_iff.2 hZ
  refine ⟨fun i j ij _ => sh_mono ij, fun i hi => ?_, fun i hi => ?_, fun k j p e => .single ?_⟩
  · simp at hi ⊢; unfold sh; split_ifs <;> omega
  · simp at hi ⊢; rw [sh_ge (by omega)]; omega
  · rcases lt_or_ge j A.length with h | h
    · have := hA _ _ _ e
      rw [sh_lt h, sh_lt (this.trans h), List.append_assoc, par_left _ h, ← par_left Z h, e]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [par_right] at e
      rw [sh_ge h, show A.length + i + D.length = (A ++ D).length + i by simp; omega, par_right]
      have hi := lt_of_par e
      simp only [par, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        Option.getD_some] at e ⊢
      rw [e]; rfl

/-- `sigma` of `S ++ [L]` with its last column repeated: `k + 1` times in all. -/
def stack (S : Mat) (L : Col) (k : ℕ) : Mat := sigma S ++ List.replicate (k + 1) (S.length :: L.map (· + 1))

theorem par_stack_last (S : Mat) (L : Col) {k i : ℕ} (hi : i ≤ k) (r : ℕ) :
    par (stack S L k) r (S.length + 1 + i) = (S.length :: L.map (· + 1))[r]? := by
  rw [stack, ← sigma_length S, par_right]
  simp [par, List.getD_eq_getElem?_getD, List.getElem?_replicate, show i < k + 1 by omega]

theorem good_stack {S : Mat} {L : Col} (g : Good (S ++ [L])) (k : ℕ) : Good (stack S L k) := by
  have g0 : Good (stack S L 0) := by
    have := good_sigma g; rw [sigma_append] at this; simpa [stack, lift] using this
  have eqlow : ∀ r j, j < S.length + 1 → par (stack S L k) r j = par (stack S L 0) r j := fun r j h => by
    rw [stack, stack, par_left _ (by simpa using h), par_left _ (by simpa using h)]
  have split : ∀ j, j < (stack S L k).length → j < S.length + 1 ∨ ∃ i ≤ k, j = S.length + 1 + i := fun j h => by
    simp [stack] at h
    rcases lt_or_ge j (S.length + 1) with l | l
    · exact .inl l
    · exact .inr ⟨j - (S.length + 1), by omega, by omega⟩
  have eqtop : ∀ r, ∀ i ≤ k, par (stack S L k) r (S.length + 1 + i) = par (stack S L 0) r (S.length + 1) := fun r i hi => by
    rw [par_stack_last S L hi, ← par_stack_last S L le_rfl (k := 0)]
  constructor
  · intro r j p e
    rcases split j (lt_of_par e) with h | ⟨i, hi, rfl⟩
    · rw [eqlow r j h] at e; exact g0.left _ _ _ e
    · rw [eqtop r i hi] at e; have := g0.left _ _ _ e; omega
  · intro r j p e
    have old : ∀ {p j}, Anc (stack S L 0) r p j → j < S.length + 1 → Anc (stack S L k) r p j := fun h hj =>
      anc_agree g0.left h fun i hi => eqlow r i (by omega)
    rcases split j (lt_of_par e) with h | ⟨i, hi, rfl⟩
    · rw [eqlow _ j h] at e; exact old (g0.nest _ _ _ e) h
    · rw [eqtop _ i hi] at e
      cases g0.nest _ _ _ e with
      | single e => exact .single ((eqtop r i hi).trans e)
      | tail a e => exact (old a (g0.left _ _ _ e)).tail ((eqtop r i hi).trans e)

theorem lift_drop (n m : ℕ) (P : Mat) : (lift n P).drop m = lift (n + m) (P.drop m) := by
  induction m generalizing n P with
  | zero => simp
  | succ m ih => cases P with
    | nil => simp [lift]
    | cons L P => simp [lift, ih, Nat.add_assoc, Nat.add_comm 1]

/-- **One call on a stack.** The matrix called covers the stack of the next round, with one column less on it. -/
theorem stack_call {S : Mat} {l : Col} {c : ℕ} (g : Good (S ++ [l ++ [c]])) (cS : c < S.length) (k : ℕ) :
    ∃ X f, Call X (stack S (l ++ [c]) (k + 1)) ∧
      Cover f (stack (S ++ block S l c) ((l ++ [c]).map (sh c (S.length - c))) k) X := by
  set d := S.length - c with hd
  have ent : ∀ r j p, par S r j = some p → p < j := fun r j p e =>
    g.left r j p ((par_left _ (lt_of_par e)).trans e)
  have entl : ∀ p ∈ l, p < S.length := fun p hp => by
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 (List.mem_append_left [c] hp)
    exact g.left r S.length p (by have := par_right S [l ++ [c]] r 0; rw [Nat.add_zero] at this; rw [this]; simpa [par] using hr)
  let That : Col := S.length :: (l ++ [c]).map (· + 1)
  have Tl : That = (S.length :: l.map (· + 1)) ++ [c + 1] := by simp [That]
  let A := sigma S
  let D : Mat := List.replicate (k + 1) That
  let Z : Mat := lift S.length (block S l c) ++
    List.replicate (k + 1) ((S ++ block S l c).length :: ((l ++ [c]).map (sh c d)).map (· + 1))
  have next : stack (S ++ block S l c) ((l ++ [c]).map (sh c d)) k = A ++ Z := by
    simp only [stack, sigma_append, A, Z, List.append_assoc]
  have here : stack S (l ++ [c]) (k + 1) = (A ++ D) ++ [That] := by
    simp only [stack, A, D, That, List.append_assoc]; rw [List.replicate_succ' (n := k + 1)]
  have gn : Good (stack (S ++ block S l c) ((l ++ [c]).map (sh c d)) k) := by
    refine good_stack ?_ k
    exact (block_step cS).good g
  refine ⟨expandAt (A ++ D) That (c + 1) 1, sh A.length D.length, ?_, ?_⟩
  · rw [here]; exact .high _ _ _ (by simp [That]) (by rw [Tl]; exact List.getLast?_concat)
  have Al : A.length = S.length + 1 := by simp [A]
  have Dl : D.length = k + 1 := by simp [D]
  have key : ∀ p, sh (c + 1) (d + (k + 1)) (p + 1) = sh (S.length + 1) (k + 1) (sh c d p + 1) := fun p => by
    unfold sh; split_ifs <;> omega
  have copy : copyBlock (A ++ D) That (c + 1) 0 = Z.map (List.map (sh A.length D.length)) := by
    have dl : (A ++ D).length - (c + 1) = d + (k + 1) := by rw [List.length_append, Al, Dl]; omega
    have getc : (A ++ D).getD (c + 1) [] = c :: (S.getD c []).map (· + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simp [A, sigma, lift_get, List.getElem?_eq_getElem cS, List.getD_eq_getElem?_getD]
    have dropc : (A ++ D).drop (c + 1 + 1) = lift (c + 1) (S.drop (c + 1)) ++ D := by
      rw [List.drop_append_of_le_length (by omega)]
      congr 1
      show (([] : Col) :: lift 0 S).drop (c + 1 + 1) = _
      rw [List.drop_succ_cons, lift_drop, Nat.zero_add]
    have fst : ((S.length :: l.map (· + 1)).map (sh (c + 1) (0 * (d + (k + 1)))) ++ (c :: (S.getD c []).map (· + 1)).drop (l.length + 1)) =
        (S.length :: (l ++ (S.getD c []).drop l.length).map (· + 1)).map (sh A.length D.length) := by
      have z : ∀ L : Col, L.map (sh (c + 1) (0 * (d + (k + 1)))) = L := fun L => by
        conv_rhs => rw [← List.map_id L]
        exact List.map_congr_left fun p _ => by unfold sh; split_ifs <;> simp
      have fix : ∀ L : Col, (∀ p ∈ L, p < S.length + 1) → L.map (sh A.length D.length) = L := fun L hL => by
        conv_rhs => rw [← List.map_id L]
        exact List.map_congr_left fun p hp => sh_lt (Al ▸ hL p hp)
      rw [z, fix]
      · simp [List.map_drop]
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · omega
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          rcases List.mem_append.1 hq with hq | hq
          · have := entl q hq; omega
          · obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_drop hq)
            have := ent r c q hr; omega
    have mid : ∀ (Q : Mat) n, (lift (c + 1 + n) Q).map (List.map (sh (c + 1) (d + (k + 1)))) =
        (lift (S.length + 1 + n) (Q.map (List.map (sh c d)))).map (List.map (sh A.length D.length)) := by
      intro Q
      induction Q with
      | nil => intro n; rfl
      | cons L Q ih =>
        intro n
        simp only [lift, List.map_cons, List.cons.injEq, List.map_map]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [Al, Dl, sh_ge (by omega), sh_ge (by omega)]; omega
        · refine List.map_congr_left fun p _ => ?_
          rw [Al, Dl]; exact key p
        · exact ih (n + 1)
    have top : That.map (sh (c + 1) (d + (k + 1))) =
        ((S ++ block S l c).length :: ((l ++ [c]).map (sh c d)).map (· + 1)).map (sh A.length D.length) := by
      have bl : (S ++ block S l c).length = S.length + d := by simp [block]; omega
      rw [bl, Al, Dl]
      simp only [That, List.map_cons, List.cons.injEq, List.map_map]
      refine ⟨?_, List.map_congr_left fun p _ => key p⟩
      rw [sh_ge (by omega), sh_ge (by omega)]; omega
    have e0 : That.dropLast = S.length :: l.map (· + 1) := by rw [Tl]; exact List.dropLast_concat
    have e1 : That.length - 1 = l.length + 1 := by simp [That]
    unfold copyBlock
    rw [dl, getc, dropc, e0, e1, fst, Nat.zero_add, Nat.one_mul, List.map_append]
    simp only [Z, block, lift, List.map_append, List.map_cons, List.cons_append, List.cons.injEq, D, List.map_replicate]
    refine ⟨trivial, ?_⟩
    rw [top]
    congr 1
    · simpa [Dl, hd] using mid (S.drop (c + 1)) 0
    · simp [D, block, hd]
  rw [expandAt_succ, copy, next]
  have : expandAt (A ++ D) That (c + 1) 0 = A ++ D := by simp [expandAt]
  rw [this]
  refine cover_insert A D Z (by simp [Z]) ?_
  rw [← next]; exact gn.left

/-- `n` rounds on stacks, followed by a covering matrix. -/
theorem stack_rounds {S : Mat} {l : Col} {c : ℕ} (g : Good (S ++ [l ++ [c]])) (cS : c < S.length) {t : Mat} (a : Acc Call t)
    (gt : Good t) {f : ℕ → ℕ} : ∀ n k, Cover f (stack S (l ++ [c]) (k + n)) t →
      ∃ t' f', ReflTransGen Call t' t ∧ Good t' ∧
        Cover f' (stack (expandAt S (l ++ [c]) c n) ((l ++ [c]).map (sh c (n * (S.length - c)))) k) t' := by
  intro n
  induction n with
  | zero =>
    intro k C
    have h0 := rounds_zero S l c
    have : (l ++ [c]).map (sh c (0 * (S.length - c))) = l ++ [c] := by
      conv_rhs => rw [← List.map_id (l ++ [c])]
      exact List.map_congr_left fun p _ => by unfold sh; split_ifs <;> simp
    exact ⟨t, f, .refl, gt, by rw [this]; simpa [expandAt] using C⟩
  | succ n ih =>
    intro k C
    obtain ⟨t1, f1, r, g1, D⟩ := ih (k + 1) (by rwa [show k + 1 + n = k + (n + 1) by omega])
    obtain ⟨e1, e2, e3⟩ := round_eq (l := l) cS n
    have gn := (rounds_step g n).1
    rw [rounds, e2] at gn
    have len := expandAt_length (L := l ++ [c]) cS n
    obtain ⟨X, f2, hX, D2⟩ := stack_call gn (by rw [len]; omega) k
    rw [← e1, ← e2, ← e3] at D2
    rw [← e2] at hX gn
    have a1 : Acc Call t1 := by
      rcases reflTransGen_iff_eq_or_transGen.1 r with rfl | r
      · exact a
      · exact acc_transGen_iff.1 (a.transGen.inv r)
    obtain ⟨t2, f3, r2, g2, D3⟩ := sim a1 (good_stack gn _) g1 D hX
    exact ⟨t2, _, r2.to_reflTransGen.trans r, g2, D2.trans D3⟩

theorem good_zero {P : Mat} (g : Good P) : Good (P ++ [[]]) := by
  have key : ∀ {r j p}, par (P ++ [[]]) r j = some p → j < P.length := fun {r j p} e => by
    have h := lt_of_par e
    by_contra no
    obtain rfl : j = P.length := by simp at h; omega
    have := par_right P [[]] r 0
    rw [Nat.add_zero, e] at this; simp [par] at this
  refine ⟨fun r j p e => g.left r j p ((par_left _ (key e)).symm.trans e), fun r j p e => ?_⟩
  have hj := key e
  exact anc_agree g.left (g.nest r j p ((par_left _ hj).symm.trans e)) fun i hi => par_left _ (by omega)

theorem sigma_zero (P : Mat) : sigma (P ++ [[]]) = sigma P ++ [[P.length]] := by simp [sigma_append, lift]

/-- The column `[|S|]` over `sigma S` is covered by the stack. -/
theorem cover_stack (S : Mat) (L : Col) (k : ℕ) (g : Good S) : ∃ f, Cover f (sigma (S ++ [[]])) (stack S L k) := by
  rw [sigma_zero]
  have sl := sigma_length S
  refine ⟨sh (S.length + 1) k, fun i j ij _ => sh_mono ij, fun i hi => ?_, fun i hi => ?_, fun r j p e => ?_⟩
  · simp [stack] at hi ⊢; unfold sh; split_ifs <;> omega
  · simp [stack] at hi ⊢; rw [sh_ge (by omega)]; omega
  · have h := lt_of_par e
    refine .single ?_
    rcases lt_or_ge j (S.length + 1) with l | l
    · rw [par_left _ (by omega)] at e
      have := (good_sigma g).left _ _ _ e
      rw [sh_lt l, sh_lt (by omega), stack, par_left _ (by omega), e]
    · obtain rfl : j = S.length + 1 := by simp at h; omega
      have e2 := par_right (sigma S) [[S.length]] r 0
      rw [Nat.add_zero, sl, e] at e2
      rw [sh_ge le_rfl, par_stack_last S L le_rfl]
      cases r with
      | zero => simp [par] at e2; subst e2; rw [sh_lt (Nat.lt_succ_self _)]; rfl
      | succ r => simp [par] at e2

theorem good_expand {P : Mat} (g : Good P) (n : ℕ) : Good (expand P n) := by
  rcases List.eq_nil_or_concat P with rfl | ⟨S, L, rfl⟩
  · simpa using g
  rw [List.concat_eq_append] at *
  rcases List.eq_nil_or_concat L with rfl | ⟨l, c, rfl⟩
  · rw [expand_zero]; exact good_left g
  · rw [List.concat_eq_append] at *
    rw [expand_append (c := c) List.getLast?_concat]; exact good_expandAt g n

/-- **Every expansion of `s` is followed by calls below `sigma (s ++ [0])`.** -/
theorem follow {s s' t : Mat} {f : ℕ → ℕ} (gs : Good s) (a : Acc Call t) (gt : Good t) (C : Cover f (sigma (s ++ [[]])) t)
    (h : Expands s' s) : ∃ t' f', TransGen Call t' t ∧ Good t' ∧ Cover f' (sigma (s' ++ [[]])) t' := by
  obtain ⟨ne, n, rfl⟩ := h
  have gz := good_sigma (good_zero gs)
  have az := acc_of_cover a.transGen gt _ f gz C
  rcases List.eq_nil_or_concat s with rfl | ⟨S, L, rfl⟩
  · exact absurd rfl ne
  rw [List.concat_eq_append] at *
  rcases List.eq_nil_or_concat L with rfl | ⟨l, c, rfl⟩
  · rw [expand_zero]
    have pre : sigma (S ++ [[]]) <+: sigma (S ++ [[]] ++ [[]]) := by rw [sigma_zero (S ++ [[]])]; exact List.prefix_append _ _
    exact (sims a gz gt C (prefix_below az _ pre fun e => by have := congrArg List.length e; simp at this)).2
  · rw [List.concat_eq_append] at *
    rw [expand_append (c := c) List.getLast?_concat]
    have cS : c < S.length := gs.left l.length S.length c (by
      have := par_right S [l ++ [c]] l.length 0; rw [Nat.add_zero] at this; rw [this]; simp [par])
    -- the limit step
    have first : Call (stack S (l ++ [c]) (2 ^ (n + 1) - 1)) (sigma (S ++ [l ++ [c]] ++ [[]])) := by
      rw [sigma_zero]
      have := Call.one (sigma (S ++ [l ++ [c]])) (S ++ [l ++ [c]]).length n
      have e : ∀ N, expandAt (sigma (S ++ [l ++ [c]])) [(S ++ [l ++ [c]]).length] (S ++ [l ++ [c]]).length N = stack S (l ++ [c]) N := by
        intro N
        have se : sigma (S ++ [l ++ [c]]) = sigma S ++ [S.length :: (l ++ [c]).map (· + 1)] := by simp [sigma_append, lift]
        induction N with
        | zero => simp [expandAt, stack, se]
        | succ N ih =>
          rw [expandAt_succ, ih, stack, stack, List.replicate_succ' (n := N + 1), ← List.append_assoc]
          congr 1
          have sl := sigma_length S
          have : (sigma (S ++ [l ++ [c]])).getD (S.length + 1) [] = S.length :: (l ++ [c]).map (· + 1) := by
            rw [se, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), sl]; simp
          simp only [copyBlock, List.length_append, List.length_singleton, List.length_cons, List.length_nil, this,
            List.dropLast_singleton, List.map_nil, List.nil_append]
          simp
      rwa [e] at this
    obtain ⟨t1, f1, r1, g1, C1⟩ := sim a gz gt C first
    have big : n ≤ 2 ^ (n + 1) - 1 := by
      have := Nat.lt_two_pow_self (n := n); rw [pow_succ]; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' big
    rw [hk] at C1
    obtain ⟨t2, f2, r2, g2, C2⟩ := stack_rounds gs cS (acc_transGen_iff.1 (a.transGen.inv r1)) g1 n k C1
    obtain ⟨f3, C3⟩ := cover_stack (expandAt S (l ++ [c]) c n) ((l ++ [c]).map (sh c (n * (S.length - c)))) k (good_expandAt gs n)
    exact ⟨t2, _, TransGen.trans_right r2 r1, g2, C3.trans C2⟩

theorem expands_acc {t : Mat} (h : Acc (TransGen Call) t) : Good t → ∀ s f, Good s → Cover f (sigma (s ++ [[]])) t →
    Acc Expands s := by
  induction h with
  | intro t acc ih =>
    intro gt s f gs C
    refine ⟨s, fun s' hs => ?_⟩
    obtain ⟨t', f', l, g, D⟩ := follow gs (acc_transGen_iff.1 ⟨t, acc⟩) gt C hs
    obtain ⟨_, n, rfl⟩ := hs
    exact ih t' l g _ f' (good_expand gs n) D

/-- **If no good matrix has an infinite path of calls, then none has an infinite path of expansions.** -/
theorem expansionsEnd_of_callsEnd (h : CallsEnd) : ExpansionsEnd := fun s gs =>
  expands_acc (h _ (good_sigma (good_zero gs))).transGen (good_sigma (good_zero gs)) s id gs (Cover.refl _)

/-- The same for one matrix: an infinite path of expansions from `s` gives one of calls from `sigma (s ++ [0])`. -/
theorem infinite_calls {s : ℕ → Mat} (g : Good (s 0)) (h : ∀ i, Expands (s (i + 1)) (s i)) :
    ∃ t : ℕ → Mat, t 0 = sigma (s 0 ++ [[]]) ∧ ∀ i, Call (t (i + 1)) (t i) := by
  have no : ¬ Acc Call (sigma (s 0 ++ [[]])) := fun a => by
    exact not_acc_iff_exists_descending_chain.2 ⟨s, rfl, h⟩
      (expands_acc a.transGen (good_sigma (good_zero g)) (s 0) id g (Cover.refl _))
  exact not_acc_iff_exists_descending_chain.1 no

/-! ### Standard matrices -/

theorem good_seed (K : ℕ) : Good (seed K) := by
  have key : ∀ {r j p}, par (seed K) r j = some p → j = 1 ∧ p = 0 ∧ r < K := fun {r j p} e => by
    match j with
    | 0 => simp [par, seed] at e
    | 1 => simp [par, seed, List.getElem?_replicate] at e; exact ⟨rfl, e.2.symm, e.1⟩
    | j + 2 => simp [par, seed] at e
  refine ⟨fun r j p e => by obtain ⟨rfl, rfl, _⟩ := key e; omega, fun r j p e => ?_⟩
  obtain ⟨rfl, rfl, h⟩ := key e
  exact .single (by simp [par, seed, List.getElem?_replicate]; omega)

theorem good_standard {P : Mat} (h : Standard P) : Good P := by
  obtain ⟨K, h⟩ := h
  induction h with
  | refl => exact good_seed K
  | tail _ h ih => obtain ⟨_, n, rfl⟩ := h; exact good_expand ih n

theorem standard_acc (h : CallsEnd) {P : Mat} (hP : Standard P) : Acc Expands P :=
  expansionsEnd_of_callsEnd h P (good_standard hP)

#print axioms expansionsEnd_of_callsEnd
#print axioms infinite_calls
#print axioms standard_acc
end LogicUnity.CrossRepo.RoadMatrixCovers
