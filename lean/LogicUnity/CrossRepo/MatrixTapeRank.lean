import LogicUnity.CrossRepo.MatrixTapeCalls

/-! Qi's calls on the tape of a matrix are the calls on the matrix; so, if every valid tape has a rank,
no matrix has an infinite path of calls. -/
namespace LogicUnity.CrossRepo.MatrixTape

open LogicUnity.TrackA LogicUnity.CrossRepo.ParentMatrix
open LogicUnity.TrackA.Raw hiding sh
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawOrderedCopy LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawMacroLeaves

/-! ### Rows of a tape -/

theorem rows_get (D : ℕ → ℕ) : ∀ (W : Lay) (e j k : ℕ) (hj : j < W.length), k < (W[j]).2 →
    (rows D e W)[wid (W.take j) + k]? = some (mk D (W[j]).1 (e + wid (W.take j)) k) := by
  intro W
  induction W with
  | nil => intro e j k hj; simp at hj
  | cons x W ih =>
    intro e j k hj hk
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hk
      simp only [rows, List.take_zero, wid_nil, Nat.zero_add, List.getElem_cons_zero, Nat.add_zero]
      rw [List.getElem?_append_left (by simpa using hk)]
      simp [band, hk]
    | succ j =>
      simp only [List.getElem_cons_succ] at hk
      simp only [rows, List.take_succ_cons, wid_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by simp; omega), band_length,
        show x.2 + wid (List.take j W) + k - x.2 = wid (List.take j W) + k by omega,
        ih _ _ _ (by simpa using hj) hk, Nat.add_assoc]

theorem wid_find : ∀ (W : Lay) (i : ℕ), i < wid W → ∃ (j k : ℕ) (hj : j < W.length), k < (W[j]).2 ∧ i = wid (W.take j) + k := by
  intro W
  induction W with
  | nil => intro i h; simp at h
  | cons x W ih =>
    intro i h
    by_cases hx : i < x.2
    · exact ⟨0, i, by simp, by simpa using hx, by simp⟩
    · simp only [wid_cons] at h
      obtain ⟨j, k, hj, hk, e⟩ := ih (i - x.2) (by omega)
      exact ⟨j + 1, k, by simpa using hj, by simpa using hk, by simp only [List.take_succ_cons, wid_cons]; omega⟩

theorem tape_get (W : Lay) {j k : ℕ} (hj : j < W.length) (hk : k < (W[j]).2) :
    (tape W)[pos W j + k - 1]? = some (mk (pos W) (W[j]).1 (pos W j) k) := by
  have := rows_get (pos W) W 3 j k hj hk
  rw [tape, List.getElem?_append_right (by simp [base, pos]; omega), ← pos] at *
  rw [← this]; congr 1; simp [base, pos]; omega

theorem mk_rowAt {D : ℕ → ℕ} {C : Col} {e k : ℕ} (e3 : 3 ≤ e) (h : ∀ p, C[k - 1]? = some p → 3 ≤ D p ∧ D p + k < e) :
    RowAt (e + k) (mk D C e k) := by
  unfold mk
  split
  · subst k
    refine ⟨?_, by simp, rfl, rfl, by simp [StepAllowed]⟩
    simp [Increasing]; omega
  · split
    · subst k
      split
      · refine ⟨?_, by simp, rfl, rfl, by simp [StepAllowed]⟩
        simp [Increasing]; omega
      · rename_i c hc
        have := h c hc
        refine ⟨?_, by simp, rfl, rfl, by simp [StepAllowed]⟩
        simp [Increasing]; omega
    · split
      · refine ⟨?_, by simp, rfl, rfl, by simp [StepAllowed]⟩
        simp [Increasing]; omega
      · rename_i c hc
        have := h c hc
        have len : (List.range' (D c) (k + 1) ++ List.range' e (k + 2)).length = 2 * k + 3 := by simp; omega
        have g : ∀ i, i ≤ k + 1 → (List.range' (D c) (k + 1) ++ List.range' e (k + 2)).getD (k + 1 + i) 0 = e + i := by
          intro i hi
          rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp; omega)]; simp
        refine ⟨?_, by simp only [len]; omega, ?_, ?_, ?_⟩
        · simp only [Increasing, List.pairwise_append]
          refine ⟨List.pairwise_lt_range', List.pairwise_lt_range', ?_⟩
          intro a ha b hb; simp only [List.mem_range'_1] at ha hb; omega
        · simp only [fromEnd, len]
          rw [show 2 * k + 3 - 2 = k + 1 + k by omega, g k (by omega)]
        · simp only [fromEnd, len]
          rw [show 2 * k + 3 - 1 = k + 1 + (k + 1) by omega, g (k + 1) le_rfl]; omega
        · left; simp only [len]; omega

theorem Ok.mk_parent {h : ℕ} {W : Lay} (o : Ok h W) {j k : ℕ} (hj : j < W.length) :
    ∀ p, (W[j]).1[k - 1]? = some p → 3 ≤ pos W p ∧ pos W p + k < pos W j := by
  intro p hp
  have a := o.parent_low hj (List.mem_of_getElem? hp)
  have b := (List.getElem?_eq_some_iff.mp hp).1
  have c := o.height _ (List.getElem_mem hj)
  exact ⟨by unfold pos; omega, by omega⟩

theorem valid_tape {h : ℕ} {W : Lay} (o : Ok h W) : Valid (tape W) := by
  refine ⟨List.prefix_append _ _, ?_⟩
  intro i hi
  by_cases i2 : i < 2
  · have : (tape W)[i] = base[i]'(by simpa [base] using i2) := List.getElem_append_left _
    rw [this]
    interval_cases i
    · exact ⟨by simp [base, Increasing], by simp [base], rfl, rfl, by simp [base, StepAllowed]⟩
    · exact ⟨by simp [base, Increasing], by simp [base], rfl, rfl, by simp [base, StepAllowed]⟩
  · obtain ⟨j, k, hj, hk, e⟩ := wid_find W (i - 2) (by simp at hi; omega)
    have g := tape_get W hj hk
    have ei : pos W j + k - 1 = i := by unfold pos; omega
    rw [ei, List.getElem?_eq_getElem hi] at g
    rw [Option.some.inj g, show i + 1 = pos W j + k by omega]
    exact mk_rowAt (by unfold pos; omega) (o.mk_parent hj)

/-! ### Completion adds nothing -/

theorem fullcomp_same {p : Pat} {i l lo x : ℕ} {s : Row} (hr : p[i - 1]? = some (s, l)) (hlo : s.getD (l - 1) 0 = lo)
    (hx : s.getD l 0 = x) (h : fromEnd (p.getD (x - 1) ([], 0)).1 3 ≤ lo) : fullcomp p i = p := by
  have e : ((chainXs p lo x x).drop 1).dropLast = [] := by
    cases x with
    | zero => rfl
    | succ x =>
      unfold chainXs
      split
      · cases x with
        | zero => rfl
        | succ x =>
          unfold chainXs
          rw [if_neg (not_lt.mpr h)]; rfl
      · rfl
  unfold fullcomp
  rw [hr]
  simp only [hlo, hx, e]
  simp [comp]

theorem fullcomp_tape (W : Lay) (i : ℕ) (hs : suitable ((tape W).getD i ([], 0)).1 = true) :
    fullcomp (tape W) (i + 1) = tape W := by
  have b1 : (tape W).getD (2 - 1) ([], 0) = ([0, 1, 2, 3], 1) := rfl
  by_cases hi : i < (tape W).length
  swap
  · rw [List.getD_eq_default _ _ (by omega)] at hs; simp [suitable] at hs
  by_cases i2 : i < 2
  · have : (tape W).getD i ([], 0) = base.getD i ([], 0) := List.getD_append _ _ _ _ (by simpa [base] using i2)
    rw [this] at hs
    interval_cases i <;> simp [suitable, base] at hs
  obtain ⟨j, k, hj, hk, e⟩ := wid_find W (i - 2) (by simp at hi; omega)
  have g := tape_get W hj hk
  have ei : pos W j + k - 1 = i := by unfold pos; omega
  rw [ei] at g
  have hs' : suitable (mk (pos W) (W[j]).1 (pos W j) k).1 = true := by
    rw [List.getD_eq_getElem?_getD, g] at hs; exact hs
  have g0 := tape_get W hj (k := 0) (by omega)
  have z : ((tape W).getD (pos W j - 1) ([], 0)) = ([0, pos W j, pos W j + 1], 1) := by
    rw [List.getD_eq_getElem?_getD, show pos W j - 1 = pos W j + 0 - 1 by omega, g0]; simp [mk]
  unfold mk at g hs'
  split at g
  · simp_all [suitable]
  · rename_i k0
    simp only [if_neg k0] at hs'
    split at g
    · rename_i k1
      simp only [if_pos k1] at hs'
      split at g
      · exact fullcomp_same (x := 2) (lo := 1) (by simpa using g) rfl rfl (by rw [b1]; decide)
      · rename_i c hc
        simp only [hc] at hs'
        simp [suitable] at hs'
    · rename_i k1
      simp only [if_neg k1] at hs'
      split at g
      · rename_i hc; simp only [hc] at hs'; simp [suitable] at hs'
      · rename_i c hc
        refine fullcomp_same (x := pos W j) (lo := pos W c + k) (by simpa using g) ?_ ?_ ?_
        · rw [Nat.add_sub_cancel, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]; simp
        · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]; simp
        · rw [z]; exact Nat.zero_le _

theorem foldl_same {α β : Type*} {f : α → β → α} {a : α} : ∀ {l : List β}, (∀ x ∈ l, f a x = a) → l.foldl f a = a
  | [], _ => rfl
  | x :: l, h => by
    rw [List.foldl_cons, h x List.mem_cons_self]
    exact foldl_same fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem M_tape {W : Lay} {p : Pat} (hp : copied p = some (tape W)) : M p = some (tape W) := by
  unfold M
  rw [hp, Option.map_some]
  congr 1
  refine foldl_same fun i hi => fullcomp_tape W i ?_
  exact (List.mem_filter.mp hi).2

/-! ### The cases -/

theorem case_del {Y : Pat} {i : ℕ} (hY : 2 ≤ Y.length) : case (Y ++ [([0, i, i + 1], 1)]) = .del := by
  have : copied (Y ++ [([0, i, i + 1], 1)]) = none := by
    unfold copied
    rw [if_neg (by simp; omega)]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    unfold copiedWith
    rw [if_pos (Or.inr (by simp [fromEnd]))]
  unfold case
  rw [if_neg (by simp; omega), if_pos this]

theorem case_successor {Z : Pat} {i : ℕ} : case (base ++ Z ++ [([0, 1, 2, i, i + 1], 2)]) = .successor := by
  have : copied (base ++ Z ++ [([0, 1, 2, i, i + 1], 2)]) ≠ none := by
    unfold copied
    rw [if_neg (by simp [base])]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    simp [copiedWith, fromEnd, base, optMap, ap, apEntry]
  unfold case
  rw [if_neg (by simp [base]), if_neg this]
  unfold kind
  rw [if_neg (by simp [base])]
  simp [List.getLast?_append]

theorem case_limit {Z : Pat} {i d : ℕ} : case (base ++ Z ++ [([0, 1, 2, d, i, i + 1], 3)]) = .limit := by
  have : copied (base ++ Z ++ [([0, 1, 2, d, i, i + 1], 3)]) ≠ none := by
    unfold copied
    rw [if_neg (by simp [base])]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    simp [copiedWith, fromEnd, base, optMap, ap, apEntry]
  unfold case
  rw [if_neg (by simp [base]), if_neg this]
  unfold kind
  rw [if_neg (by simp [base])]
  simp [List.getLast?_append]

theorem case_M {Y q : Pat} {t : Row} {l : ℕ} (hY : 2 ≤ Y.length) (hq : copied (Y ++ [(t, l)]) = some q) (ht : t.take 3 ≠ [0, 1, 2]) :
    case (Y ++ [(t, l)]) = .M := by
  unfold case
  rw [if_neg (by simp; omega), if_neg (by rw [hq]; simp)]
  unfold kind
  rw [if_neg (by simp; omega)]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rw [if_neg (fun a => ht a.1), if_neg (fun a => ht a.1)]

/-! ### The last band -/

theorem tape_last {W : Lay} {L : Col} {h : ℕ} (o : Ok h W) (hL : ∀ p ∈ L, p < W.length) (w : ℕ) :
    tape (W ++ [(L, w)]) = tape W ++ band (pos W) L (3 + wid W) w := by
  rw [tape, rows_append, tape, List.append_assoc]
  congr 2
  · exact rows_congr (fun x hx p hp => pos_left (mem_parent_lt o hx hp).le) _
  · rw [rows, rows, List.append_nil, band, band]
    exact List.map_congr_left fun k _ => mk_congr (fun p hp => pos_left (hL p hp).le) _ _

theorem tape_snoc {W : Lay} {L : Col} {h : ℕ} (o : Ok h W) (hL : ∀ p ∈ L, p < W.length) (w : ℕ) :
    tape (W ++ [(L, w + 1)]) = tape (W ++ [(L, w)]) ++ [mk (pos W) L (3 + wid W) w] := by
  rw [tape_last o hL, tape_last o hL, band, List.range_succ, List.map_append, ← band, List.append_assoc]; rfl

abbrev Calls : Pat → Pat → Prop := StepR rawStep

theorem calls_del {Y : Pat} {i : ℕ} (hY : 2 ≤ Y.length) : Calls Y (Y ++ [([0, i, i + 1], 1)]) :=
  ⟨0, by simp [rawStep, case_del hY]⟩

theorem mk_blank {D : ℕ → ℕ} {L : Col} {e k : ℕ} (h : k = 0 ∨ 2 ≤ k ∧ L.length < k) : mk D L e k = ([0, e + k, e + k + 1], 1) := by
  unfold mk
  rcases h with rfl | ⟨h, hl⟩
  · simp
  · rw [if_neg (by omega), if_neg (by omega), List.getElem?_eq_none (by omega)]

theorem calls_cut {W : Lay} {L : Col} {h : ℕ} (o : Ok h W) (hL : ∀ p ∈ L, p < W.length) {w : ℕ} (w2 : 2 ≤ w) (wL : L.length < w) (n : ℕ) :
    Relation.ReflTransGen Calls (tape (W ++ [(L, w)])) (tape (W ++ [(L, w + n)])) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine ih.tail ?_
    rw [← Nat.add_assoc, tape_snoc o hL, mk_blank (Or.inr ⟨by omega, by omega⟩)]
    exact calls_del (by simp)

theorem sim {h : ℕ} {V : Lay} (o : Ok h V) {Q : Mat} (cl : Call Q (cols V)) :
    ∃ V', Ok h V' ∧ cols V' = Q ∧ Relation.TransGen Calls (tape V') (tape V) := by
  have split : ∀ (S : Mat) (L : Col), cols V = S ++ [L] → ∃ W w, V = W ++ [(L, w)] ∧ cols W = S := by
    intro S L e
    obtain ⟨W, U, rfl, hW, hU⟩ := List.map_eq_append_iff.mp e
    obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.mp hU
    exact ⟨W, x.2, by rw [← hx], hW⟩
  have parts : ∀ {W : Lay} {L : Col} {w : ℕ}, V = W ++ [(L, w)] →
      Ok h W ∧ (∀ p ∈ L, p < W.length) ∧ L.length ≤ h ∧ h + 1 ≤ w := by
    rintro W L w rfl
    refine ⟨⟨o.one, ?_, fun x hx => o.height x (by simp [hx]), fun x hx => o.width x (by simp [hx])⟩, ?_, ?_, ?_⟩
    · intro j hj p hp
      exact o.left j (by simp; omega) p (by rw [List.getElem_append_left hj]; exact hp)
    · intro p hp
      exact o.left W.length (by simp) p (by simpa using hp)
    · exact o.height (L, w) (by simp)
    · exact o.width (L, w) (by simp)
  have h1 := o.one
  generalize hP : cols V = P at cl
  cases cl with
  | zero =>
    obtain ⟨W, w, rfl, rfl⟩ := split _ _ hP
    obtain ⟨oW, hL, _, hw⟩ := parts rfl
    refine ⟨W, oW, rfl, ?_⟩
    have cut := calls_cut oW hL (w := 2) le_rfl (by simp) (w - 2)
    rw [show 2 + (w - 2) = w by omega] at cut
    refine Relation.TransGen.trans_left ?_ cut
    refine .tail (b := tape (W ++ [([], 1)])) (.single ?_) ?_
    · have e := tape_snoc oW hL 0
      rw [mk_blank (Or.inl rfl)] at e
      have z : tape (W ++ [(([] : Col), 0)]) = tape W := by rw [tape_last oW hL]; simp [band]
      rw [z] at e
      rw [show (1 : ℕ) = 0 + 1 from rfl, e]
      exact calls_del (by simp)
    · have e := tape_snoc oW hL 1
      have m : mk (pos W) [] (3 + wid W) 1 = ([0, 1, 2, 3 + wid W + 1, 3 + wid W + 2], 2) := rfl
      rw [show (2 : ℕ) = 1 + 1 from rfl, e, m]
      refine ⟨0, ?_⟩
      have c := case_successor (Z := rows (pos (W ++ [(([] : Col), 1)])) 3 (W ++ [([], 1)])) (i := 3 + wid W + 1)
      rw [← tape] at c
      simp [rawStep, c]
  | one S c m =>
    obtain ⟨W, w, rfl, rfl⟩ := split _ _ hP
    obtain ⟨oW, hL, _, hw⟩ := parts rfl
    have hc : c < W.length := hL c (by simp)
    -- the row left over goes to the band before
    obtain ⟨U, ⟨C, u⟩, rfl⟩ : ∃ U x, W = U ++ [x] := by
      rcases List.eq_nil_or_concat W with rfl | ⟨U, x, rfl⟩
      · simp at hc
      · exact ⟨U, x, by simp⟩
    have pU : Ok h U ∧ (∀ p ∈ C, p < U.length) ∧ C.length ≤ h ∧ h + 1 ≤ u := by
      refine ⟨⟨h1, ?_, fun x hx => oW.height x (by simp [hx]), fun x hx => oW.width x (by simp [hx])⟩, ?_, ?_, ?_⟩
      · intro j hj p hp
        exact oW.left j (by simp; omega) p (by rw [List.getElem_append_left hj]; exact hp)
      · intro p hp
        exact oW.left U.length (by simp) p (by simpa using hp)
      · exact oW.height (C, u) (by simp)
      · exact oW.width (C, u) (by simp)
    obtain ⟨oU, hC, hCl, hu⟩ := pU
    have oW' : Ok h (U ++ [(C, u + 1)]) := by
      refine ok_append oU ?_ ?_ ?_
      · intro j hj p hp
        simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj
        exact hC p (by simpa using hp)
      · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hCl
      · intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp only; omega
    have hc' : c < (U ++ [(C, u + 1)]).length := by simpa using hc
    have run := eiter_tape (m + 1) oW' hc'
    have cW : cols (U ++ [(C, u + 1)]) = cols (U ++ [(C, u)]) := by simp [cols]
    have lenW : (cols (U ++ [(C, u)])).length = (U ++ [(C, u)]).length := by simp [cols]
    have cQ : cols (steps c (m + 1) (U ++ [(C, u + 1)])) = expandAt (cols (U ++ [(C, u)])) [c] c (2 ^ (m + 1) - 1) := by
      rw [cols_steps (S := cols (U ++ [(C, u)])) (by rw [lenW]; exact hc) (m + 1) (n := 0) (by rw [cW]; simp [reps]),
        expandAt_one (by rw [lenW]; exact hc)]
      · simp
      · intro p hp
        have g : (cols (U ++ [(C, u)])).getD c [] = ((U ++ [(C, u)])[c]).1 := by
          rw [List.getD_eq_getElem _ _ (by rw [lenW]; exact hc)]; simp only [cols, List.getElem_map]
        rw [g] at hp
        exact oW.left c hc p hp
    refine ⟨steps c (m + 1) (U ++ [(C, u + 1)]), run.2, cQ, ?_⟩
    have cut := calls_cut oW hL (w := 2) le_rfl (by simp) (w - 2)
    rw [show 2 + (w - 2) = w by omega] at cut
    refine Relation.TransGen.trans_left (.single ?_) cut
    have e := tape_snoc oW hL 1
    have mm : mk (pos (U ++ [(C, u)])) [c] (3 + wid (U ++ [(C, u)])) 1 =
        ([0, 1, 2, pos (U ++ [(C, u)]) c, 3 + wid (U ++ [(C, u)]) + 1, 3 + wid (U ++ [(C, u)]) + 2], 3) := rfl
    have e1 : tape (U ++ [(C, u)] ++ [([c], 1)]) = tape (U ++ [(C, u + 1)]) := by
      have a := tape_snoc oW hL 0
      have z : tape (U ++ [(C, u)] ++ [([c], 0)]) = tape (U ++ [(C, u)]) := by rw [tape_last oW hL]; simp [band]
      rw [mk_blank (Or.inl rfl), z] at a
      rw [show (1 : ℕ) = 0 + 1 from rfl, a, tape_snoc oU hC u, mk_blank (Or.inr ⟨by omega, by omega⟩)]
      simp [Nat.add_assoc]
    have posc : pos (U ++ [(C, u)]) c = pos (U ++ [(C, u + 1)]) c := by
      have : c ≤ U.length := by simp at hc; omega
      rw [pos_left this, pos_left this]
    rw [show (2 : ℕ) = 1 + 1 from rfl, e, mm]
    refine ⟨m, ?_⟩
    have cs := case_limit (Z := rows (pos (U ++ [(C, u)] ++ [([c], 1)])) 3 (U ++ [(C, u)] ++ [([c], 1)]))
      (i := 3 + wid (U ++ [(C, u)]) + 1) (d := pos (U ++ [(C, u)]) c)
    rw [← tape] at cs
    simp only [rawStep, cs]
    unfold E
    rw [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    rw [e1, ← run.1, posc]; rfl
  | high S L c L2 ctl =>
    obtain ⟨W, w, rfl, rfl⟩ := split _ _ hP
    obtain ⟨oW, hL, hLh, hw⟩ := parts rfl
    have hc : c < W.length := hL c (List.mem_of_getLast? ctl)
    have cp := copied_tape oW hc hLh hL L2 ctl
    refine ⟨copyLay W L c, ok_copyLay oW hc hLh hL, cols_copyLay W L c, ?_⟩
    have cut := calls_cut oW hL (w := L.length + 1) (by omega) (by omega) (w - (L.length + 1))
    rw [show L.length + 1 + (w - (L.length + 1)) = w by omega] at cut
    refine Relation.TransGen.trans_left (.single ⟨0, ?_⟩) cut
    have cs : case (tape (W ++ [(L, L.length + 1)])) = .M := by
      have ctl' : L[L.length - 1]? = some c := by rw [← List.getLast?_eq_getElem?]; exact ctl
      have e := tape_snoc oW hL L.length
      rw [e] at cp ⊢
      simp only [mk, if_neg (show ¬ L.length = 0 by omega), if_neg (show ¬ L.length = 1 by omega), ctl'] at cp ⊢
      refine case_M (by simp) cp ?_
      have : 3 ≤ pos W c := by unfold pos; omega
      rw [List.range'_succ]
      simp only [List.cons_append, List.take_succ_cons]
      intro a
      have := (List.cons.inj a).1
      omega
    simp only [rawStep, cs, if_true]
    exact M_tape cp

theorem acc_call {p : Pat} (a : Acc Calls p) : ∀ {h : ℕ} {V : Lay}, Ok h V → tape V = p → Acc Call (cols V) := by
  have b := a.transGen
  induction b with
  | intro p _ ih =>
    intro h V o e
    refine .intro _ fun Q hQ => ?_
    obtain ⟨V', o', rfl, t⟩ := sim o hQ
    subst e
    exact ih _ t (a.inv_of_transGen t) o' rfl

/-- The layout with `h + 1` rows for each column. -/
def lay (h : ℕ) (P : Mat) : Lay := P.map fun C => (C, h + 1)

theorem cols_lay (h : ℕ) (P : Mat) : cols (lay h P) = P := by simp [cols, lay, Function.comp_def]

theorem ok_lay {h : ℕ} {P : Mat} (h1 : 1 ≤ h) (hP : ∀ C ∈ P, C.length ≤ h) (left : Leftward P) : Ok h (lay h P) := by
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro j hj p hp
    simp only [lay, List.length_map] at hj
    simp only [lay, List.getElem_map] at hp
    obtain ⟨r, hr⟩ := List.getElem?_of_mem hp
    exact left r j p (by unfold par; rw [List.getD_eq_getElem _ _ hj]; exact hr)
  · intro x hx; simp only [lay, List.mem_map] at hx; obtain ⟨C, hC, rfl⟩ := hx; exact hP C hC
  · intro x hx; simp only [lay, List.mem_map] at hx; obtain ⟨C, hC, rfl⟩ := hx; exact le_rfl

def height (P : Mat) : ℕ := 1 + (P.map List.length).sum

theorem le_height {P : Mat} {C : Col} (hC : C ∈ P) : C.length ≤ height P := by
  have := List.single_le_sum (l := P.map List.length) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hC)
  unfold height; omega

theorem ok_matrix {P : Mat} (left : Leftward P) : Ok (height P) (lay (height P) P) :=
  ok_lay (by unfold height; omega) (fun _ => le_height) left

/-- If the tape of `P` has a rank, no infinite path of calls begins at the matrix `P`. -/
theorem acc_call_of_ranked {P : Mat} (left : Leftward P) (r : Ranked (tape (lay (height P) P))) : Acc Call P := by
  have o := ok_matrix left
  have := acc_call ((ranked_iff_acc (valid_tape o)).mp r) o rfl
  rwa [cols_lay] at this

/-- If every valid tape has a rank, no matrix has an infinite path of calls. -/
theorem callsEnd_of_ranked (all : ∀ T, Valid T → Ranked T) : CallsEnd := fun _ g =>
  acc_call_of_ranked g.left (all _ (valid_tape (ok_matrix g.left)))

end LogicUnity.CrossRepo.MatrixTape

#print axioms LogicUnity.CrossRepo.MatrixTape.callsEnd_of_ranked
