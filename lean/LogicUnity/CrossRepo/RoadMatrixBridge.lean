import LogicUnity.CrossRepo.RoadMatrixCovers
import LogicUnity.CrossRepo.RoadPatMatVal
import LogicUnity.CrossRepo.MatrixTapeRank

/-! # Bashicu matrices: number form and parent form

* Number form: `PatMat.Mx N`, `PatMat.expand`, `PatMat.Std` (BM4 as in Hunter, arXiv 2307.04606v3, Def. 1.1).
* Parent form: `ParentMatrix.Mat`, `ParentMatrix.expand`, `ParentMatrix.Standard`.

`form A` lists for each column its parents in the rows 0, 1, … as long as there are any.

* **`form_expand`**: `form (A[n]) = (form A)[n]`, for every matrix `A` with any number of rows, standard or not.
* `good_form`: `form A` is good. `form_seed`, `form_chain`: the seeds. **`standard_iff`**: the standard matrices in parent form
  are exactly the parent forms of standard matrices. `form_inj`: on standard matrices with `N` rows `form` is injective.
  **`lt_iff_form`**: there, the order `PatMat.Lt` is reachability by expansions in parent form.
* **`stdLt_wf_of_ranked`**: if every valid tape has a rank, the standard matrices with `N` rows are well-founded. The conclusion
  alone is known here without hypothesis (`PatMat.stdLt_wo`, by the values of the patterns); the way through the tapes is new.

`form_inj` and `lt_iff_form` use the values of the patterns; the other theorems named above do not. The ranks of the tapes and
the order types are compared in `RoadMatrixTapeTypes`.
-/

namespace LogicUnity.CrossRepo.RoadMatrixBridge
open ParentMatrix RoadMatrixCovers
open PatMat (Mx ent Par Ex ps root)

/-- The parent of column `j` in row `m`. -/
def up (a : ℕ → ℕ → ℕ) (j m : ℕ) : Option ℕ := (List.range j).find? fun i => decide (Par a m i j)
/-- The parents of column `j` in the first `N` rows. -/
def colForm (a : ℕ → ℕ → ℕ) (N j : ℕ) : Col := (List.range N).filterMap (up a j)
def form {N : ℕ} (A : Mx N) : Mat := (List.range A.length).map (colForm (ent A) N)

variable {a : ℕ → ℕ → ℕ} {N : ℕ}

theorem par_unique {m p q j : ℕ} (h : Par a m p j) (h' : Par a m q j) : p = q := by
  rcases lt_trichotomy p q with c | c | c
  · have := h.2.2 q h'.1.lt c h'.1; have := h'.2.1; omega
  · exact c
  · have := h'.2.2 p h.1.lt c h.1; have := h.2.1; omega

theorem up_some {j m p : ℕ} : up a j m = some p ↔ Par a m p j := by
  constructor
  · intro h; simpa using List.find?_some h
  · intro h
    cases e : up a j m with
    | none => exact absurd h (by simpa using List.find?_eq_none.1 e p (List.mem_range.2 h.1.lt))
    | some q => rw [par_unique h (by simpa using List.find?_some e)]

theorem up_none {j m : ℕ} : up a j m = none ↔ ∀ x, ¬ PatMat.Anc a (m + 1) x j := by
  constructor
  · intro h x hx
    obtain ⟨p, hp, _⟩ := hx.exists_par
    rw [up_some.2 hp] at h; cases h
  · intro h
    cases e : up a j m with
    | none => rfl
    | some p => exact absurd (up_some.1 e).anc (h p)

/-- The parent is the last ancestor. -/
theorem par_of_last {j m p : ℕ} (h : PatMat.Anc a (m + 1) p j) (l : ∀ x, PatMat.Anc a (m + 1) x j → x ≤ p) : Par a m p j := by
  obtain ⟨q, hq, pq⟩ := h.exists_par
  rwa [le_antisymm pq (l q hq.anc)]
theorem par_last {j m p x : ℕ} (h : Par a m p j) (hx : PatMat.Anc a (m + 1) x j) : x ≤ p := by
  obtain ⟨q, hq, pq⟩ := hx.exists_par
  rwa [par_unique h hq]

theorem up_down {j m : ℕ} (h : up a j m = none) : up a j (m + 1) = none := up_none.2 fun x hx => up_none.1 h x hx.pred

theorem filterMap_get {f : ℕ → Option ℕ} (hf : ∀ m, f m = none → f (m + 1) = none) (N m : ℕ) :
    ((List.range N).filterMap f)[m]? = if m < N then f m else none := by
  have down : ∀ d m, f m = none → f (m + d) = none := fun d m h => by
    induction d with
    | zero => exact h
    | succ d ih => exact hf _ ih
  induction N generalizing m with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filterMap_append]
    cases e : f N with
    | none =>
      simp only [List.filterMap_cons, e, List.filterMap_nil, List.append_nil, ih]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · rw [show m = N by omega, e]
      · rfl
    | some p =>
      have all : ∀ m < N, ∃ q, f m = some q := fun m hm => by
        cases e' : f m with
        | some q => exact ⟨q, rfl⟩
        | none => have := down (N - m) m e'; rw [show m + (N - m) = N by omega, e] at this; cases this
      have len : ((List.range N).filterMap f).length = N := by
        apply le_antisymm
        · exact (List.length_filterMap_le _ _).trans (by simp)
        · by_contra! h
          obtain ⟨q, hq⟩ := all _ h
          have := ih ((List.range N).filterMap f).length
          rw [List.getElem?_eq_none le_rfl, if_pos h, hq] at this; cases this
      simp only [List.filterMap_cons, e, List.filterMap_nil]
      rcases lt_trichotomy m N with h | rfl | h
      · rw [List.getElem?_append_left (by omega), ih, if_pos h, if_pos (by omega)]
      · rw [List.getElem?_append_right (by omega), len, if_pos (by omega), e]; simp
      · rw [List.getElem?_eq_none (by simp; omega), if_neg (by omega)]

theorem colForm_get (a : ℕ → ℕ → ℕ) (N j m : ℕ) : (colForm a N j)[m]? = if m < N then up a j m else none :=
  filterMap_get (f := up a j) (fun _ h => up_down h) N m

theorem form_length (A : Mx N) : (form A).length = A.length := by simp [form]

theorem par_form (A : Mx N) {j : ℕ} (hj : j < A.length) (m : ℕ) : par (form A) m j = if m < N then up (ent A) j m else none := by
  rw [← colForm_get]; simp [par, form, List.getD_eq_getElem?_getD, hj]

theorem mat_ext {P Q : Mat} (l : P.length = Q.length) (h : ∀ j < P.length, ∀ m, par P m j = par Q m j) : P = Q := by
  refine List.ext_getElem l fun j h1 h2 => List.ext_getElem? fun m => ?_
  have := h j h1 m
  simpa [par, List.getD_eq_getElem?_getD, h1, h2] using this

/-- Rows and columns that agree up to column `j` give the same parents. -/
theorem up_congr {b : ℕ → ℕ → ℕ} {j m : ℕ} (h : ∀ p ≤ j, ∀ k < m + 1, a p k = b p k) : up a j m = up b j m := by
  have e : ∀ x, PatMat.Anc a (m + 1) x j ↔ PatMat.Anc b (m + 1) x j := fun x => PatMat.anc_congr h
  cases c : up b j m with
  | none => exact up_none.2 fun x hx => up_none.1 c x ((e x).1 hx)
  | some p =>
    have := up_some.1 c
    exact up_some.2 (par_of_last ((e p).2 this.anc) fun x hx => par_last this ((e x).1 hx))

/-! ### Parents after an expansion -/

section
variable {r L m₀ : ℕ} (hr : r < L) (hA : PatMat.Anc a (m₀ + 1) r L)
include hr

omit hr in
theorem up_old {j : ℕ} (hj : j < L) (m : ℕ) : up (Ex a r L m₀) j m = up a j m :=
  up_congr fun _ h _ _ => PatMat.ex_old (by omega) _

include hA

/-- A column inside a copy. -/
theorem up_inside {t j : ℕ} (j0 : 0 < j) (hj : j < L - r) (m : ℕ) :
    up (Ex a r L m₀) (ps r L t j) m = (up a (r + j) m).map (sh r (t * (L - r))) := by
  have from_ : ∀ x, PatMat.Anc (Ex a r L m₀) (m + 1) x (ps r L t j) →
      (x < r ∧ PatMat.Anc a (m + 1) x (r + j)) ∨ (∃ i, i < j ∧ x = ps r L t i ∧ PatMat.Anc a (m + 1) (r + i) (r + j)) ∨
        (PatMat.Anc a (m + 1) r (r + j) ∧ x < ps r L t 0) := by
    intro x hx
    rcases PatMat.ps_cases hr x with c | ⟨t', i, hi, rfl⟩
    · exact .inl ⟨c, (PatMat.copy_left hr hA t c hj).1 hx⟩
    · rcases lt_trichotomy t' t with c | rfl | c
      · exact .inr (.inr ⟨(PatMat.copy_cross hr hA c hi hj hx).2.2.resolve_left (by omega), PatMat.ps_lt c hi⟩)
      · exact .inr (.inl ⟨i, PatMat.ps_lt_same.1 hx.lt, rfl, (PatMat.copy_within hr hA t' hi hj).1 hx⟩)
      · exact absurd hx.lt (not_lt.2 (PatMat.ps_lt c hj).le)
  cases e : up a (r + j) m with
  | none =>
    have no := up_none.1 e
    refine up_none.2 fun x hx => ?_
    rcases from_ x hx with ⟨_, h⟩ | ⟨i, _, _, h⟩ | ⟨h, _⟩ <;> exact no _ h
  | some p =>
    have hp := up_some.1 e
    refine up_some.2 ?_
    have pj := hp.1.lt
    rcases lt_or_ge p r with c | c
    · rw [sh_lt c]
      refine par_of_last ((PatMat.copy_left hr hA t c hj).2 hp.anc) fun x hx => ?_
      rcases from_ x hx with ⟨_, h⟩ | ⟨i, _, _, h⟩ | ⟨h, _⟩
      · exact par_last hp h
      · have := par_last hp h; omega
      · have := par_last hp h; omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le c
      rw [sh_ge c, show r + i + t * (L - r) = ps r L t i by unfold ps; ring]
      refine par_of_last ((PatMat.copy_within hr hA t (by omega) hj).2 hp.anc) fun x hx => ?_
      rcases from_ x hx with ⟨h, _⟩ | ⟨i', _, rfl, h⟩ | ⟨_, h⟩
      · unfold ps; omega
      · have := par_last hp h; unfold ps; omega
      · unfold ps at h ⊢; omega

/-- The first column of a later copy, in the rows below the control. -/
theorem up_first_low (t : ℕ) {m : ℕ} (hm : m < m₀) :
    up (Ex a r L m₀) (ps r L (t + 1) 0) m = (up a L m).map (sh r (t * (L - r))) := by
  have hrL : PatMat.Anc a (m + 1) r L := hA.mono (by omega)
  cases e : up a L m with
  | none => exact absurd hrL (up_none.1 e r)
  | some p =>
    have hp := up_some.1 e
    have rp := par_last hp hrL
    have pL := hp.1.lt
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le rp
    refine up_some.2 ?_
    rw [sh_ge rp, show r + i + t * (L - r) = ps r L t i by unfold ps; ring]
    refine par_of_last ((PatMat.copy_root hr hA (by omega) t (by omega)).2 hp.anc) fun x hx => ?_
    rcases PatMat.ps_cases hr x with c | ⟨t', i', hi, rfl⟩
    · unfold ps; omega
    · rcases lt_trichotomy t' t with c | rfl | c
      · exact (PatMat.ps_lt c hi).le
      · have := par_last hp ((PatMat.copy_root hr hA (by omega) t' hi).1 hx); unfold ps; omega
      · have := hx.lt
        rcases Nat.eq_or_lt_of_le (show t + 1 ≤ t' by omega) with rfl | c'
        · unfold ps at this; omega
        · exact absurd this (not_lt.2 (PatMat.ps_lt c' (by omega)).le)

/-- The first column of a later copy, from the control row on. -/
theorem up_first_high (t : ℕ) {m : ℕ} (hm : m₀ ≤ m) : up (Ex a r L m₀) (ps r L t 0) m = up a r m := by
  have d0 : 0 < L - r := by omega
  have from_ : ∀ x, PatMat.Anc (Ex a r L m₀) (m + 1) x (ps r L t 0) → x < r ∧ PatMat.Anc a (m + 1) x r := by
    intro x hx
    rcases PatMat.ps_cases hr x with c | ⟨t', i, hi, rfl⟩
    · exact ⟨c, (PatMat.copy_left hr hA t c d0).1 hx⟩
    · rcases lt_trichotomy t' t with c | rfl | c
      · have := (PatMat.copy_cross hr hA c hi d0 hx).1; omega
      · have := PatMat.ps_lt_same.1 hx.lt; omega
      · exact absurd hx.lt (not_lt.2 (PatMat.ps_lt c d0).le)
  cases e : up a r m with
  | none => exact up_none.2 fun x hx => up_none.1 e x (from_ x hx).2
  | some p =>
    have hp := up_some.1 e
    exact up_some.2 (par_of_last ((PatMat.copy_left hr hA t hp.1.lt d0).2 hp.anc) fun x hx => par_last hp (from_ x hx).2)

end

/-! ### Parents after an expansion in parent form -/

theorem par_copy {S : Mat} {C : Col} {c : ℕ} (cS : c < S.length) {n t j : ℕ} (ht : t < n) (hj : j < S.length - c) (k : ℕ) :
    par (expandAt S C c n) k (S.length + t * (S.length - c) + j) = par (copyBlock S C c t) k j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have len := expandAt_length (L := C) cS n
    rw [expandAt_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | l
    · rw [← len, par_right]
    · rw [par_left, ih l]
      have : (t + 1) * (S.length - c) ≤ n * (S.length - c) := Nat.mul_le_mul_right _ l
      rw [Nat.succ_mul] at this; omega

theorem par_expandAt_old {S : Mat} {C : Col} {c n j : ℕ} (hj : j < S.length) (k : ℕ) : par (expandAt S C c n) k j = par S k j := by
  unfold expandAt; exact par_left _ hj

theorem par_copy_inside {S : Mat} {C : Col} {c t j : ℕ} (j0 : 0 < j) (hj : j < S.length - c) (k : ℕ) :
    par (copyBlock S C c t) k j = (par S k (c + j)).map (sh c ((t + 1) * (S.length - c))) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h : c + 1 + j < S.length := by omega
  simp only [par, copyBlock, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_drop,
    show c + (j + 1) = c + 1 + j by omega, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]

/-- **Expansion in number form is expansion in parent form.** -/
theorem form_expand (A : Mx N) (n : ℕ) : form (PatMat.expand A n) = expand (form A) n := by
  by_cases hA : A = []
  · subst hA; rw [PatMat.expand_nil]; rfl
  have l0 : 0 < A.length := List.length_pos_iff.2 hA
  obtain ⟨L, hL⟩ : ∃ L, A.length = L + 1 := ⟨A.length - 1, by omega⟩
  have hL1 : A.length - 1 = L := by omega
  let S : Mat := (List.range L).map (colForm (ent A) N)
  have Sl : S.length = L := by simp [S]
  have split : form A = S ++ [colForm (ent A) N L] := by simp [form, hL, List.range_succ, S]
  have parS : ∀ k j, j < L → par S k j = if k < N then up (ent A) j k else none := fun k j hj => by
    rw [← par_form A (by omega), split, par_left _ (by omega)]
  rcases h : root (ent A) (A.length - 1) N with _ | ⟨m₀, r⟩
  · -- no root
    have no := PatMat.root_none h
    have empty : colForm (ent A) N L = [] := by
      refine List.ext_getElem? fun m => ?_
      rw [colForm_get]
      split_ifs with hm
      · rw [up_none.2 fun x hx => ?_]; · rfl
        obtain ⟨p, hp, _⟩ := hx.exists_par
        exact no m hm p (by rwa [hL1])
      · rfl
    rw [PatMat.expand_none h, split, empty, expand_zero]
    refine mat_ext (by rw [form_length, Sl, List.length_dropLast]; omega) fun j hj k => ?_
    rw [form_length, List.length_dropLast] at hj
    rw [par_form _ (by rw [List.length_dropLast]; exact hj), parS k j (by omega)]
    split_ifs with hk
    · refine up_congr fun p hp m hm => ?_
      have h1 : p < A.dropLast.length := by rw [List.length_dropLast]; omega
      have hm' : m < N := by omega
      rw [PatMat.ent_eq h1 ⟨m, hm'⟩, PatMat.ent_eq (by omega : p < A.length) ⟨m, hm'⟩, List.getElem_dropLast]
    · rfl
  -- a root
  obtain ⟨m0N, rL, hP, top⟩ := PatMat.root_some h
  simp only [hL1] at rL hP top
  have anc := hP.anc
  have clen : ∀ m, (colForm (ent A) N L)[m]? = if m < N then up (ent A) L m else none := colForm_get _ _ _
  have len : (colForm (ent A) N L).length = m₀ + 1 := by
    apply le_antisymm
    · by_contra! c
      have e := clen (m₀ + 1)
      rw [List.getElem?_eq_getElem c] at e
      split_ifs at e with hm
      · exact top (m₀ + 1) (by omega) hm _ (up_some.1 e.symm)
    · by_contra! c
      have e := clen m₀
      rw [List.getElem?_eq_none (by omega), if_pos m0N, up_some.2 hP] at e; cases e
  have last : (colForm (ent A) N L).getLast? = some r := by
    rw [List.getLast?_eq_getElem?, len, Nat.add_sub_cancel, clen, if_pos m0N, up_some.2 hP]
  have rS : r < S.length := by omega
  rw [split, expand_append last]
  set E := PatMat.expand A n with hE
  have El : E.length = r + (n + 1) * (L - r) := by
    rw [hE, PatMat.expand_some h]; simp [hL1]
  have entE : ∀ p < E.length, ∀ m < N, ent E p m = Ex (ent A) r L m₀ p m := by
    intro p hp m hm
    rw [PatMat.ent_eq hp ⟨m, hm⟩]
    have e : E[p] = fun m : Fin N => Ex (ent A) r (A.length - 1) m₀ p m := by
      have : E = _ := hE.trans (PatMat.expand_some h n)
      rw [List.getElem_of_eq this, List.getElem_map, List.getElem_range]
    rw [e, hL1]
  have upE : ∀ j < E.length, ∀ m < N, up (ent E) j m = up (Ex (ent A) r L m₀) j m := fun j hj m hm =>
    up_congr fun p hp k hk => entE p (by omega) k (by omega)
  refine mat_ext (by rw [form_length, El, expandAt_length rS, Sl, Nat.succ_mul]; omega) fun j hj k => ?_
  rw [form_length] at hj
  rw [par_form _ hj]
  rcases lt_or_ge j L with hjL | hjL
  · rw [par_expandAt_old (by omega), parS k j hjL]
    split_ifs with hk
    · rw [upE j hj k hk, up_old hjL]
    · rfl
  · obtain ⟨t, i, hi, rfl⟩ : ∃ t i, i < L - r ∧ j = ps r L (t + 1) i := by
      rcases PatMat.ps_cases rL j with c | ⟨t, i, hi, rfl⟩
      · omega
      · cases t with
        | zero => unfold ps at hjL; omega
        | succ t => exact ⟨t, i, hi, rfl⟩
    have tn : t < n := by
      by_contra! c
      rw [El] at hj; unfold ps at hj
      have : (n + 1) * (L - r) ≤ (t + 1) * (L - r) := Nat.mul_le_mul_right _ (by omega)
      omega
    have pos : ps r L (t + 1) i = S.length + t * (S.length - r) + i := by rw [Sl]; unfold ps; rw [Nat.succ_mul]; omega
    have rhs : par (expandAt S (colForm (ent A) N L) r n) k (ps r L (t + 1) i) = par (copyBlock S (colForm (ent A) N L) r t) k i := by
      rw [pos]; exact par_copy rS tn (by omega) k
    rw [rhs]
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · -- first column
      have e : par (copyBlock S (colForm (ent A) N L) r t) k 0 =
          ((colForm (ent A) N L).dropLast.map (sh r (t * (L - r))) ++ (S.getD r []).drop m₀)[k]? := by
        simp only [par, copyBlock, List.getD_cons_zero, Sl, len, Nat.add_sub_cancel]
      have dl : ((colForm (ent A) N L).dropLast.map (sh r (t * (L - r)))).length = m₀ := by simp [len]
      rw [e]
      rcases lt_or_ge k m₀ with hk | hk
      · rw [List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_dropLast, len, if_pos (by omega), clen,
          if_pos (by omega), if_pos (by omega), upE _ hj k (by omega), up_first_low rL anc t hk]
      · rw [List.getElem?_append_right (by omega), dl, List.getElem?_drop, show m₀ + (k - m₀) = k by omega]
        have := parS k r (by omega)
        rw [show (S.getD r [])[k]? = par S k r from rfl, this]
        split_ifs with hkN
        · rw [upE _ hj k hkN, up_first_high rL anc _ hk]
        · rfl
    · rw [par_copy_inside i0 (by omega), parS k (r + i) (by omega), Sl]
      split_ifs with hkN
      · rw [upE _ hj k hkN, up_inside rL anc i0 hi]
      · rfl

/-! ### Standard matrices -/

theorem anc_form (A : Mx N) {m p j : ℕ} (hm : m < N) (hj : j < A.length) :
    ParentMatrix.Anc (form A) m p j ↔ PatMat.Anc (ent A) (m + 1) p j := by
  rw [PatMat.anc_iff_transGen]
  have e : ∀ {p j}, j < A.length → (par (form A) m j = some p ↔ Par (ent A) m p j) := fun hj => by
    rw [par_form A hj, if_pos hm, up_some]
  constructor
  · intro h
    induction h with
    | single h => exact .single ((e hj).1 h)
    | tail _ h ih => have := (e hj).1 h; exact .tail (ih (this.1.lt.trans hj)) this
  · intro h
    induction h with
    | single h => exact .single ((e hj).2 h)
    | tail _ h ih => exact .tail (ih (h.1.lt.trans hj)) ((e hj).2 h)

theorem par_form_some (A : Mx N) {m j p : ℕ} (h : par (form A) m j = some p) : j < A.length ∧ m < N ∧ Par (ent A) m p j := by
  have hj : j < A.length := by
    by_contra c
    simp [par, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (form A).length ≤ j by rw [form_length]; omega)] at h
  rw [par_form A hj] at h
  split_ifs at h with hm
  exact ⟨hj, hm, up_some.1 h⟩

/-- The parent form of a matrix is good. -/
theorem good_form (A : Mx N) : Good (form A) where
  left _ _ _ h := (par_form_some A h).2.2.1.lt
  nest _ _ _ h := by
    obtain ⟨hj, hm, hp⟩ := par_form_some A h
    exact (anc_form A (by omega) hj).2 hp.1

theorem form_ne {A : Mx N} (h : A ≠ []) : form A ≠ [] := fun e => h (List.length_eq_zero_iff.1 (by rw [← form_length, e]; rfl))

/-- One expansion in number form is one in parent form. -/
theorem form_red {A B : Mx N} (h : PatMat.Red A B) : Expands (form A) (form B) := by
  obtain ⟨h0, n, rfl⟩ := h
  exact ⟨form_ne h0, n, form_expand B n⟩
theorem form_lt {A B : Mx N} (h : PatMat.Lt A B) : Relation.TransGen Expands (form A) (form B) := h.lift form fun _ _ => form_red

theorem acc_red {A : Mx N} (h : Acc Expands (form A)) : Acc PatMat.Red A :=
  Subrelation.accessible (fun h => form_red h) (InvImage.accessible form h)

/-- **If no good matrix has an infinite path of calls, the standard matrices with `N` rows are well-founded**, for every `N`:
by the paths of expansions, without the values of the patterns. -/
theorem stdLt_wf_of_callsEnd (h : CallsEnd) (N : ℕ) : WellFounded (PatMat.StdLt N) :=
  InvImage.wf Subtype.val ⟨fun A => (acc_red (expansionsEnd_of_callsEnd h _ (good_form A))).transGen⟩

/-- **If every valid tape has a rank, the standard matrices with `N` rows are well-founded**, for every `N`, by this way.
(Without the hypothesis, by the values of the patterns: `PatMat.stdLt_wo`.) -/
theorem stdLt_wf_of_ranked (all : ∀ T, RawBLPWellFormed.Valid T → RawMacroLeaves.Ranked T) (N : ℕ) : WellFounded (PatMat.StdLt N) :=
  stdLt_wf_of_callsEnd (MatrixTape.callsEnd_of_ranked all) N

/-! ### The standard matrices of both forms are the same -/

theorem up_chain {k j m : ℕ} (hm : m < N) (hj : j < k + 1) : up (ent (PatMat.chain N k)) j m = if j = 0 then none else some (j - 1) := by
  have en : ∀ p < k + 1, ∀ m < N, ent (PatMat.chain N k) p m = p := fun p hp m hm => by
    rw [PatMat.ent_eq (by simpa [PatMat.chain] using hp) ⟨m, hm⟩]; simp [PatMat.chain]
  have an : ∀ m ≤ N, ∀ i j, j < k + 1 → (PatMat.Anc (ent (PatMat.chain N k)) m i j ↔ i < j) := by
    intro m
    induction m with
    | zero => intro _ i j _; exact Iff.rfl
    | succ m ih =>
      intro hm i j hj
      refine ⟨fun h => h.lt, fun h => ⟨(ih (by omega) i j hj).2 h, ?_, fun x hx ix _ => ?_⟩⟩
      · rw [en i (by omega) m hm, en j hj m hm]; exact h
      · rw [en i (by omega) m hm, en x (by omega) m hm]; exact ix
  split_ifs with h0
  · exact up_none.2 fun x hx => by have := hx.lt; omega
  · exact up_some.2 (par_of_last ((an (m + 1) hm _ _ hj).2 (by omega)) fun x hx => by have := hx.lt; omega)

theorem par_form_chain {k j : ℕ} (hj : j < k + 1) (m : ℕ) :
    par (form (PatMat.chain N k)) m j = if m < N ∧ j ≠ 0 then some (j - 1) else none := by
  rw [par_form _ (by simpa [PatMat.chain] using hj)]
  by_cases hm : m < N
  · rw [if_pos hm, up_chain hm hj]; by_cases h0 : j = 0 <;> simp [h0, hm]
  · simp [hm]

theorem form_seed (N : ℕ) : form (PatMat.chain N 1) = seed N := by
  refine mat_ext (by simp [form_length, PatMat.chain, seed]) fun j hj m => ?_
  simp only [form_length, PatMat.chain, List.length_map, List.length_range] at hj
  rw [par_form_chain hj]
  match j, hj with
  | 0, _ => simp [par, seed]
  | 1, _ => simp [par, seed, List.getElem?_replicate]

/-- The chain with `k + 1` columns and `N` rows is the expansion `k` of the seed with `N + 1` rows. -/
theorem form_chain (N k : ℕ) : form (PatMat.chain N k) = expand (seed (N + 1)) k := by
  have e : expand (seed (N + 1)) k = expandAt [[]] (List.replicate (N + 1) 0) 0 k :=
    expand_append (S := [[]]) (L := List.replicate (N + 1) 0) (c := 0) (by rw [List.getLast?_replicate, if_neg (by omega)]) k
  have l : ([[]] : Mat).length = 1 := rfl
  rw [e]
  refine mat_ext (by rw [form_length, expandAt_length (by simp)]; simp [PatMat.chain]; omega) fun j hj m => ?_
  simp only [form_length, PatMat.chain, List.length_map, List.length_range] at hj
  rw [par_form_chain hj]
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · rw [par_expandAt_old (by simp)]; simp [par]
  · obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    have := par_copy (S := [[]]) (C := List.replicate (N + 1) 0) (c := 0) (by simp) (n := k) (t := t) (j := 0) (by omega) (by simp) m
    rw [l, show 1 + t * (1 - 0) + 0 = t + 1 by omega] at this
    rw [this]
    simp [par, copyBlock, sh, List.getElem?_replicate]

theorem standard_expand {P : Mat} (h : Standard P) (n : ℕ) : Standard (expand P n) := by
  by_cases h0 : P = []
  · subst h0; exact h
  · obtain ⟨K, hK⟩ := h; exact ⟨K, hK.tail ⟨h0, n, rfl⟩⟩

/-- **The standard matrices in parent form are the parent forms of the standard matrices.** -/
theorem standard_iff {P : Mat} : Standard P ↔ ∃ N, ∃ A : Mx N, PatMat.Std N A ∧ form A = P := by
  constructor
  · rintro ⟨K, h⟩
    refine ⟨K, ?_⟩
    induction h with
    | refl => exact ⟨_, .chain 1, form_seed K⟩
    | tail _ h ih =>
      obtain ⟨A, hA, rfl⟩ := ih
      obtain ⟨-, n, rfl⟩ := h
      exact ⟨_, hA.expand n, form_expand A n⟩
  · rintro ⟨N, A, hA, rfl⟩
    induction hA with
    | chain k => rw [form_chain]; exact standard_expand ⟨N + 1, .refl⟩ k
    | expand n _ ih => rw [form_expand]; exact standard_expand ih n

/-- Matrices with the same parents have the same value. -/
theorem val_of_form {A B : Mx N} (h : form A = form B) : PatMat.val A = PatMat.val B := by
  have l : A.length = B.length := by rw [← form_length, h, form_length]
  have c : ∀ f, PatMat.CovF PatMat.Rw N (ent A) B.length f ↔ PatMat.CovF PatMat.Rw N (ent B) B.length f := fun f => by
    unfold PatMat.CovF
    refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun h1 => forall_congr' fun h2 =>
      forall_congr' fun i => forall_congr' fun j => forall_congr' fun hj => ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [← anc_form A (by omega) (by omega), ← anc_form B (by omega) hj, h]
  have a := PatMat.val_isLeast A
  simp only [l, c] at a
  exact a.unique (PatMat.val_isLeast B)

/-- **A standard matrix is given by its parents.** -/
theorem form_inj {A B : Mx N} (hA : PatMat.Std N A) (hB : PatMat.Std N B) (h : form A = form B) : A = B := by
  rcases PatMat.std_total hA hB with c | c | c
  · exact absurd (PatMat.val_lt c) (by rw [val_of_form h]; exact lt_irrefl _)
  · exact c
  · exact absurd (PatMat.val_lt c) (by rw [val_of_form h]; exact lt_irrefl _)

/-- **On standard matrices the order of the number form is reachability by expansions in parent form.** -/
theorem lt_iff_form {A B : Mx N} (hA : PatMat.Std N A) (hB : PatMat.Std N B) :
    PatMat.Lt A B ↔ Relation.TransGen Expands (form A) (form B) := by
  refine ⟨form_lt, fun h => ?_⟩
  have key : ∀ Q, Relation.TransGen Expands Q (form B) → ∃ C : Mx N, form C = Q ∧ PatMat.Lt C B := by
    intro Q hQ
    induction hQ using Relation.TransGen.head_induction_on with
    | single h =>
      obtain ⟨h0, n, rfl⟩ := h
      exact ⟨_, form_expand B n, .single ⟨fun e => h0 (by rw [e]; rfl), n, rfl⟩⟩
    | head h _ ih =>
      obtain ⟨C, rfl, hC⟩ := ih
      obtain ⟨h0, n, rfl⟩ := h
      exact ⟨_, form_expand C n, .head ⟨fun e => h0 (by rw [e]; rfl), n, rfl⟩ hC⟩
  obtain ⟨C, hC, l⟩ := key _ h
  rwa [← form_inj (hB.of_le l.le) hA hC]

#print axioms form_expand
#print axioms stdLt_wf_of_ranked
#print axioms standard_iff
#print axioms lt_iff_form
end LogicUnity.CrossRepo.RoadMatrixBridge
