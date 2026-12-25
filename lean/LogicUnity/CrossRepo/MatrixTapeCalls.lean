import LogicUnity.CrossRepo.MatrixTapeStep

/-! The rounds of `E`, and the plain copy, on the tape of a matrix. -/
namespace LogicUnity.CrossRepo.MatrixTape

open LogicUnity.TrackA LogicUnity.CrossRepo.ParentMatrix
open LogicUnity.TrackA.Raw hiding sh

theorem sh_lt {c d p v : ℕ} (h : p < v) : sh c d p < v + d := by unfold sh; split <;> omega

theorem ok_append {h : ℕ} {W R : Lay} (o : Ok h W)
    (left : ∀ (j : ℕ) (hj : j < R.length), ∀ p ∈ (R[j]).1, p < W.length + j)
    (height : ∀ x ∈ R, x.1.length ≤ h) (width : ∀ x ∈ R, h + 1 ≤ x.2) : Ok h (W ++ R) := by
  refine ⟨o.one, ?_, ?_, ?_⟩
  · intro j hj p hp
    by_cases jw : j < W.length
    · rw [List.getElem_append_left jw] at hp; exact o.left j jw p hp
    · rw [List.getElem_append_right (by omega)] at hp
      have := left _ _ p hp; omega
  · intro x hx; rcases List.mem_append.mp hx with hx | hx
    · exact o.height x hx
    · exact height x hx
  · intro x hx; rcases List.mem_append.mp hx with hx | hx
    · exact o.width x hx
    · exact width x hx

theorem ok_step {h : ℕ} {W : Lay} (o : Ok h W) {c : ℕ} (hc : c < W.length) : Ok h (step c W) := by
  refine ok_append o ?_ ?_ ?_
  · intro j hj p hp
    simp only [List.length_map, List.length_drop] at hj
    simp only [List.getElem_map, List.getElem_drop, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have := sh_lt (c := c) (d := W.length - c) (o.left (c + j) (by omega) q hq); omega
  · intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
    simpa using o.height y (List.mem_of_mem_drop hy)
  · intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
    exact o.width y (List.mem_of_mem_drop hy)

def steps (c : ℕ) : ℕ → Lay → Lay
  | 0, W => W
  | m + 1, W => steps c m (step c W)

theorem step_length (c : ℕ) (W : Lay) : (step c W).length = W.length + (W.length - c) := by simp [step]

theorem eiter_tape {h c : ℕ} (m : ℕ) : ∀ {W : Lay}, Ok h W → c < W.length →
    Eiter (pos W c) m (tape W) = some (tape (steps c m W)) ∧ Ok h (steps c m W) := by
  induction m with
  | zero => intro W o _; exact ⟨rfl, o⟩
  | succ m ih =>
    intro W o hc
    have := ih (ok_step o hc) (by rw [step_length]; omega)
    refine ⟨?_, this.2⟩
    rw [Eiter, estep_tape o hc, Option.bind_some, steps, ← this.1, step, pos_left hc.le]

/-- `n` copies of the block from `c` on, all entries moved. -/
def reps (S : Mat) (c n : ℕ) : Mat :=
  S ++ (List.range n).flatMap fun i => (S.drop c).map (List.map (sh c ((i + 1) * (S.length - c))))

theorem reps_length (S : Mat) (c n : ℕ) : (reps S c n).length = S.length + n * (S.length - c) := by
  simp [reps, List.length_flatMap]

theorem sh_sh (c a b p : ℕ) : sh c a (sh c b p) = sh c (b + a) p := by
  by_cases h : p < c
  · simp only [sh, if_pos h]
  · simp only [sh, if_neg h, if_neg (show ¬ p + b < c by omega)]; omega

theorem step_reps {S : Mat} {c n : ℕ} (hc : c < S.length) :
    reps S c n ++ ((reps S c n).drop c).map (List.map (sh c ((reps S c n).length - c))) = reps S c (2 * n + 1) := by
  have e : (reps S c n).length - c = (n + 1) * (S.length - c) := by
    rw [reps_length, Nat.succ_mul]; omega
  rw [e]
  conv_lhs => enter [2]; rw [reps, List.drop_append_of_le_length hc.le]
  rw [reps, reps, List.append_assoc]
  congr 1
  rw [show 2 * n + 1 = n + (1 + n) by omega, List.range_add, List.flatMap_append]
  congr 1
  rw [List.range_add, List.map_append (l₂ := List.map _ _), List.flatMap_append, List.map_append]
  congr 1
  · simp
  · simp only [List.map_flatMap, List.flatMap_map, List.map_map]
    refine List.flatMap_congr fun i _ => List.map_congr_left fun C _ => ?_
    simp only [Function.comp, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    rw [Function.comp, sh_sh]
    congr 1
    rw [← Nat.add_mul]; congr 1; omega

theorem cols_step (c : ℕ) (W : Lay) : cols (step c W) = cols W ++ ((cols W).drop c).map (List.map (sh c ((cols W).length - c))) := by
  simp [cols, step, List.map_drop, Function.comp_def]

theorem cols_steps {S : Mat} {c : ℕ} (hc : c < S.length) (m : ℕ) : ∀ {W : Lay} {n : ℕ}, cols W = reps S c n →
    cols (steps c m W) = reps S c (2 ^ m * (n + 1) - 1) := by
  induction m with
  | zero => intro W n h; simpa [steps] using h
  | succ m ih =>
    intro W n h
    rw [steps, ih (n := 2 * n + 1)]
    · congr 1; rw [pow_succ]; congr 1; ring
    · rw [cols_step, h, step_reps hc]

/-- For a one-row last column the expansion copies whole columns. -/
theorem expandAt_one {S : Mat} {c : ℕ} (hc : c < S.length) (h : ∀ p ∈ S.getD c [], p < c) (n : ℕ) :
    expandAt S [c] c n = reps S c n := by
  unfold expandAt reps copyBlock
  congr 1
  refine List.flatMap_congr fun i _ => ?_
  rw [List.drop_eq_getElem_cons hc, List.map_cons]
  congr 1
  rw [List.getD_eq_getElem _ _ hc] at h ⊢
  simp only [List.dropLast_singleton, List.map_nil, List.nil_append, List.length_singleton, Nat.sub_self, List.drop_zero]
  symm
  exact (List.map_congr_left fun p hp => if_pos (h p hp)).trans (List.map_id' _)

/-! ### The plain copy -/

/-- The new layout after a copy at row `|L|` of the last column. -/
def copyLay (W : Lay) (L : Col) (c : ℕ) : Lay :=
  W ++ (L.dropLast ++ ((cols W).getD c []).drop (L.length - 1), (W[c]?.getD ([], 0)).2) ::
    (W.drop (c + 1)).map fun x => (x.1.map (sh c (W.length - c)), x.2)

theorem cols_copyLay (W : Lay) (L : Col) (c : ℕ) : cols (copyLay W L c) = expandAt (cols W) L c 1 := by
  have : sh c 0 = id := by funext p; unfold sh; split <;> rfl
  simp [copyLay, expandAt, copyBlock, cols, this, List.map_drop, Function.comp_def]

theorem ok_copyLay {h : ℕ} {W : Lay} {L : Col} {c : ℕ} (o : Ok h W) (hc : c < W.length) (hL : L.length ≤ h)
    (hLp : ∀ p ∈ L, p < W.length) : Ok h (copyLay W L c) := by
  have hg : (cols W).getD c [] = (W[c]).1 := by simp [cols, List.getD, hc]
  have hw : (W[c]?.getD ([], 0)).2 = (W[c]).2 := by simp [hc]
  have hh := o.height _ (List.getElem_mem hc)
  refine ok_append o ?_ ?_ ?_
  · intro j hj p hp
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.mem_append, hg] at hp
      rcases hp with hp | hp
      · exact hLp p (List.dropLast_subset _ hp)
      · have := o.left c hc p (List.mem_of_mem_drop hp); omega
    | succ j =>
      simp only [List.length_cons, List.length_map, List.length_drop] at hj
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_drop, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have := sh_lt (c := c) (d := W.length - c) (o.left (c + 1 + j) (by omega) q hq); omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [hg, List.length_append, List.length_dropLast, List.length_drop]; omega
    · simp only [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
      simpa using o.height y (List.mem_of_mem_drop hy)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [hw]; exact o.width _ (List.getElem_mem hc)
    · simp only [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
      exact o.width y (List.mem_of_mem_drop hy)

theorem band_split (D C e : _) {k w : ℕ} (h : k ≤ w) :
    band D C e w = band D C e k ++ (List.range' k (w - k)).map (mk D C e) := by
  have e : List.range w = List.range k ++ List.range' k (w - k) := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_range] at h1
    by_cases ik : i < k
    · rw [List.getElem_append_left (by simpa using ik)]; simp
    · rw [List.getElem_append_right (by simpa using ik)]; simp; omega
  rw [band, e, List.map_append]; rfl

/-- The tape whose last band ends with the row of the control of `L`. -/
theorem copied_tape {h : ℕ} {W : Lay} {L : Col} {c : ℕ} (o : Ok h W) (hc : c < W.length) (hL : L.length ≤ h)
    (hLp : ∀ p ∈ L, p < W.length) (L2 : 2 ≤ L.length) (ctl : L.getLast? = some c) :
    copied (tape (W ++ [(L, L.length + 1)])) = some (tape (copyLay W L c)) := by
  obtain ⟨k, hk⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by omega⟩
  set e := 3 + wid W with he
  set s := pos W c with hs
  have gap : s + (h + 1) ≤ e := by rw [he, ← pos_length]; exact pos_gap o.width hc hc
  have s3 : 3 ≤ s := by rw [hs, pos]; omega
  have wc := o.width _ (List.getElem_mem hc)
  have hh := o.height _ (List.getElem_mem hc)
  have sc : pos W (c + 1) = s + (W[c]).2 := by
    rw [pos_drop, List.drop_eq_getElem_cons hc]; simp only [List.take_succ_cons, List.take_zero, wid_cons, wid_nil, Nat.add_zero]; rfl
  have ctl' : L[k]? = some c := by rw [List.getLast?_eq_getElem?, hk] at ctl; exact ctl
  -- the parts of the tape
  set A := base ++ rows (pos W) 3 (W.take c) ++ band (pos W) (W[c]).1 s (k + 1) with hA
  set B := (List.range' (k + 1) ((W[c]).2 - (k + 1))).map (mk (pos W) (W[c]).1 s) ++
    rows (pos W) (s + (W[c]).2) (W.drop (c + 1)) with hB
  set X := band (pos W) L e (k + 1) with hX
  have front : tape W = A ++ B := by
    rw [tape, rows_split _ _ c, List.drop_eq_getElem_cons hc, rows, ← hs, band_split _ _ _ (show k + 1 ≤ (W[c]).2 by omega)]
    simp [hA, hB, List.append_assoc]
  have whole : tape (W ++ [(L, L.length + 1)]) =
      A ++ B ++ X ++ [(List.range' s (k + 1 + 1) ++ List.range' e (k + 1 + 2), k + 1 + 1)] := by
    rw [← front, tape, rows_append]
    have a : rows (pos (W ++ [(L, L.length + 1)])) 3 W = rows (pos W) 3 W :=
      rows_congr (fun x hx p hp => pos_left (mem_parent_lt o hx hp).le) _
    have b : rows (pos (W ++ [(L, L.length + 1)])) (3 + wid W) [(L, L.length + 1)] =
        rows (pos W) (3 + wid W) [(L, L.length + 1)] := by
      refine rows_congr (fun x hx p hp => ?_) _
      simp only [List.mem_singleton] at hx; subst hx
      exact pos_left (hLp p hp).le
    rw [a, b, rows, rows, List.append_nil, hk, band, List.range_succ, List.map_append, List.map_singleton, tape, ← he]
    simp only [List.append_assoc]
    have lastRow : mk (pos W) L e (k + 1) = (List.range' s (k + 1 + 1) ++ List.range' e (k + 1 + 2), k + 1 + 1) := by
      simp only [mk, if_neg (show ¬ k + 1 = 0 by omega), if_neg (show ¬ k + 1 = 1 by omega), Nat.add_sub_cancel, ctl', ← hs]
    rw [lastRow]; rfl
  have lenA : A.length = s + (k + 1) - 1 := by
    simp [hA, base, hs, pos]; omega
  have lenAB : A.length + B.length = 2 + wid W := by rw [← List.length_append, ← front, tape_length]
  have ent : ∀ r ∈ B, ∀ y ∈ r.1, y ≤ e := by
    intro r hr y hy
    refine o.rows_drop_le c r ?_ y hy
    rw [List.drop_eq_getElem_cons hc, rows, ← hs, band_split _ _ _ (show k + 1 ≤ (W[c]).2 by omega), List.append_assoc]
    exact List.mem_append_right _ hr
  have t_e : fromEnd (List.range' s (k + 1 + 1) ++ List.range' e (k + 1 + 2)) (k + 1 + 1 + 1) = e := by
    unfold fromEnd
    rw [show (List.range' s (k + 1 + 1) ++ List.range' e (k + 1 + 2)).length - (k + 1 + 1 + 1) = k + 2 by simp; try omega,
      List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]; simp
  have t_a : fromEnd (List.range' s (k + 1 + 1) ++ List.range' e (k + 1 + 2)) (k + 1 + 1 + 2) = s + (k + 1) := by
    unfold fromEnd
    rw [show (List.range' s (k + 1 + 1) ++ List.range' e (k + 1 + 2)).length - (k + 1 + 1 + 2) = k + 1 by simp; try omega,
      List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]; simp
  rw [whole, copied_shift (s := s) (δ := e - s) (a := s + (k + 1)) (b := e) (by simp) t_a (by omega) t_e lenA (by omega)
    (fun y hy => entry_ribbon hy (by omega)) ent (by omega), ← front]
  -- the new tape
  congr 1
  set R := (L.dropLast ++ ((cols W).getD c []).drop (L.length - 1), (W[c]?.getD ([], 0)).2) ::
    (W.drop (c + 1)).map fun x => (x.1.map (sh c (W.length - c)), x.2) with hR
  have hg : (cols W).getD c [] = (W[c]).1 := by simp [cols, List.getD, hc]
  have hw : (W[c]?.getD ([], 0)).2 = (W[c]).2 := by simp [hc]
  have mv := fun p (hp : p < W.length) => moves_pos (R := R) o.width hc
    (by rw [hR, List.drop_eq_getElem_cons hc]; simp only [hw, List.map_cons, List.map_map]; rfl) hp
  rw [← hs, ← he] at mv
  rw [copyLay, ← hR]
  conv_rhs => rw [tape, rows_append, ← he]
  have a : rows (pos (W ++ R)) 3 W = rows (pos W) 3 W := rows_congr (fun x hx p hp => pos_left (mem_parent_lt o hx hp).le) _
  rw [a, ← List.append_assoc, ← tape, List.append_assoc]
  congr 1
  rw [hR, rows, ← hR, hw, hg, hk, Nat.add_sub_cancel, band_split _ _ _ (show k + 1 ≤ (W[c]).2 by omega), List.append_assoc, hB, List.map_append]
  have dl : L.dropLast.length = k := by simp [hk]
  congr 1
  · rw [hX]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_range] at hi
    unfold mk
    split
    · rfl
    · have q : (L.dropLast ++ List.drop k (W[c]).1)[i - 1]? = L[i - 1]? := by
        rw [List.getElem?_append_left (by omega), List.getElem?_dropLast, if_pos (by omega)]
      have q0 : i = 1 → (L.dropLast ++ List.drop k (W[c]).1)[0]? = L[0]? := by rintro rfl; exact q
      split
      · rename_i i1
        rw [q0 i1]
        cases hx : L[0]? with
        | none => rfl
        | some x => simp only [pos_left (hLp x (List.mem_of_getElem? hx)).le]
      · rw [q]
        cases hx : L[i - 1]? with
        | none => rfl
        | some x => simp only [pos_left (hLp x (List.mem_of_getElem? hx)).le]
  · congr 1
    · rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      simp only [List.mem_range'_1] at hi
      rw [Function.comp]
      rw [mk_shift (D' := pos (W ++ R)) (C' := L.dropLast ++ List.drop k (W[c]).1) s3 le_rfl, show s + (e - s) = e by omega]
      have q : (L.dropLast ++ List.drop k (W[c]).1)[i - 1]? = (W[c]).1[i - 1]? := by
        rw [List.getElem?_append_right (by omega), List.getElem?_drop, dl]; congr 1; omega
      rw [q]
      cases hx : (W[c]).1[i - 1]? with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some x =>
        have xc := o.left c hc x (List.mem_of_getElem? hx)
        have xl := (List.getElem?_eq_some_iff.mp hx).1
        refine Or.inr ⟨x, x, rfl, rfl, Or.inl ⟨?_, pos_left (by omega)⟩⟩
        have := pos_gap o.width xc (by omega); omega
    · rw [rows_shift (D' := pos (W ++ R)) (f := sh c (W.length - c)) (h := h) s3 (fun x hx =>
        ⟨o.height x (List.mem_of_mem_drop hx), fun p hp => mv p (mem_parent_lt o (List.mem_of_mem_drop hx) hp)⟩) (by omega)]
      congr 1; omega

end LogicUnity.CrossRepo.MatrixTape
