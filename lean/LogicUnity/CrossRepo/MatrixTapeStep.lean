import LogicUnity.CrossRepo.MatrixTape

/-! One round of Qi's `E`, and the copying step of `M`, on the tape of a matrix. -/
namespace LogicUnity.CrossRepo.MatrixTape

open LogicUnity.TrackA LogicUnity.CrossRepo.ParentMatrix
open LogicUnity.TrackA.Raw hiding sh

def cols (W : Lay) : Mat := W.map Prod.fst

structure Ok (h : ℕ) (W : Lay) : Prop where
  one : 1 ≤ h
  left : ∀ (j : ℕ) (hj : j < W.length), ∀ p ∈ (W[j]).1, p < j
  height : ∀ x ∈ W, x.1.length ≤ h
  width : ∀ x ∈ W, h + 1 ≤ x.2

theorem pos_left {V U : Lay} {j : ℕ} (h : j ≤ V.length) : pos (V ++ U) j = pos V j := by
  simp [pos, List.take_append_of_le_length h]

theorem pos_right (V U : Lay) (u : ℕ) : pos (V ++ U) (V.length + u) = 3 + wid V + wid (U.take u) := by
  simp [pos, List.take_append, List.take_of_length_le, Nat.add_assoc]

theorem pos_drop (W : Lay) (c u : ℕ) : pos W (c + u) = pos W c + wid ((W.drop c).take u) := by
  simp [pos, List.take_add, Nat.add_assoc]

theorem pos_length (W : Lay) : pos W W.length = 3 + wid W := by simp [pos]

theorem pos_mono (W : Lay) {i j : ℕ} (h : i ≤ j) : pos W i ≤ pos W j := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pos_drop]; omega

theorem pos_gap {W : Lay} {h i j : ℕ} (hw : ∀ x ∈ W, h + 1 ≤ x.2) (ij : i < j) (hi : i < W.length) :
    pos W i + (h + 1) ≤ pos W j := by
  refine le_trans ?_ (pos_mono W (show i + 1 ≤ j from ij))
  have e : wid ((W.drop i).take 1) = (W[i]).2 := by
    rw [List.drop_eq_getElem_cons hi]; simp only [List.take_succ_cons, List.take_zero, wid_cons, wid_nil, Nat.add_zero]
  have := hw _ (List.getElem_mem hi)
  rw [pos_drop, e]; omega

theorem wid_take_congr {U V : Lay} (h : U.map Prod.snd = V.map Prod.snd) (u : ℕ) : wid (U.take u) = wid (V.take u) := by
  simp only [wid, List.map_take, h]

/-- The columns of a copied block keep their parents, in the new numbering of the rows. -/
theorem moves_pos {W R : Lay} {h c p : ℕ} (hw : ∀ x ∈ W, h + 1 ≤ x.2) (hc : c < W.length)
    (hR : R.map Prod.snd = (W.drop c).map Prod.snd) (hp : p < W.length) :
    Moves (pos W) (pos (W ++ R)) (pos W c) (3 + wid W - pos W c) h p (sh c (W.length - c) p) := by
  unfold sh
  split
  · rename_i pc
    left
    refine ⟨?_, pos_left hp.le⟩
    have := pos_gap hw pc hp; omega
  · rename_i pc
    right
    have a := pos_mono W (show c ≤ p by omega)
    refine ⟨a, ?_⟩
    have b := pos_drop W c (p - c)
    have e := pos_right W R (p - c)
    rw [wid_take_congr hR] at e
    rw [show c + (p - c) = p by omega] at b
    rw [show W.length + (p - c) = p + (W.length - c) by omega] at e
    have := pos_mono W hc.le
    rw [pos_length] at this
    omega

theorem mk_le {D : ℕ → ℕ} {C : Col} {e k y : ℕ} (h : ∀ p, C[k - 1]? = some p → D p + k ≤ e)
    (hy : y ∈ (mk D C e k).1) : y ≤ e + k + 1 := by
  unfold mk at hy
  split at hy
  · simp at hy; omega
  · split at hy
    · split at hy
      · simp at hy; omega
      · rename_i k1 _ c hc
        subst k1
        have := h c hc
        simp at hy; omega
    · split at hy
      · simp at hy; omega
      · rename_i c hc
        have := h c hc
        simp only [List.mem_append, List.mem_range'_1] at hy; omega

theorem band_le {D : ℕ → ℕ} {C : Col} {h e w : ℕ} (hC : C.length ≤ h) (hD : ∀ p ∈ C, D p + h ≤ e) :
    ∀ r ∈ band D C e w, ∀ y ∈ r.1, y ≤ e + w := by
  intro r hr y hy
  simp only [band, List.mem_map, List.mem_range] at hr
  obtain ⟨k, hk, rfl⟩ := hr
  have := mk_le (fun p hp => by
    have a := hD p (List.mem_of_getElem? hp)
    have b := (List.getElem?_eq_some_iff.mp hp).1
    omega) hy
  omega

theorem rows_le {D : ℕ → ℕ} {h : ℕ} {W : Lay} : ∀ {e : ℕ}, (∀ x ∈ W, x.1.length ≤ h) →
    (∀ (j : ℕ) (hj : j < W.length), ∀ p ∈ (W[j]).1, D p + h ≤ e + wid (W.take j)) →
    ∀ r ∈ rows D e W, ∀ y ∈ r.1, y ≤ e + wid W := by
  induction W with
  | nil => intro e _ _ r hr; simp [rows] at hr
  | cons x W ih =>
    intro e h1 h2 r hr y hy
    simp only [rows, List.mem_append] at hr
    simp only [wid_cons]
    rcases hr with hr | hr
    · have := band_le (h1 x List.mem_cons_self) (fun p hp => by simpa using h2 0 (by simp) p hp) r hr y hy
      omega
    · have := ih (e := e + x.2) (fun z hz => h1 z (List.mem_cons_of_mem _ hz)) (fun j hj p hp => by
        have := h2 (j + 1) (by simpa using hj) p (by simpa using hp)
        simpa [Nat.add_assoc] using this) r hr y hy
      omega

theorem Ok.parent_low {h : ℕ} {W : Lay} (o : Ok h W) {j : ℕ} (hj : j < W.length) {p : ℕ} (hp : p ∈ (W[j]).1) :
    pos W p + (h + 1) ≤ pos W j := by
  have := o.left j hj p hp
  exact pos_gap o.width this (by omega)

theorem Ok.rows_drop_le {h : ℕ} {W : Lay} (o : Ok h W) (c : ℕ) :
    ∀ r ∈ rows (pos W) (pos W c) (W.drop c), ∀ y ∈ r.1, y ≤ 3 + wid W := by
  intro r hr y hy
  have := rows_le (h := h) (fun x hx => o.height x (List.mem_of_mem_drop hx)) (fun j hj p hp => by
    rw [List.getElem_drop] at hp
    have := o.parent_low _ hp
    rw [pos_drop] at this; omega) r hr y hy
  have e := pos_drop W c W.length
  rw [List.take_of_length_le (by simp)] at e
  have f : pos W (c + W.length) = 3 + wid W := by simp [pos, List.take_of_length_le]
  omega

/-- The rows from column `c` on, copied behind the tape. -/
def step (c : ℕ) (W : Lay) : Lay := W ++ (W.drop c).map fun x => (x.1.map (sh c (W.length - c)), x.2)

theorem mem_parent_lt {h : ℕ} {W : Lay} (o : Ok h W) {x : Col × ℕ} (hx : x ∈ W) {p : ℕ} (hp : p ∈ x.1) : p < W.length := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact (o.left j hj p hp).trans hj

theorem rows_split (D : ℕ → ℕ) (W : Lay) (c : ℕ) :
    rows D 3 W = rows D 3 (W.take c) ++ rows D (pos W c) (W.drop c) := by
  conv_lhs => rw [← List.take_append_drop c W, rows_append]
  rfl

theorem estep_tape {h : ℕ} {W : Lay} (o : Ok h W) {c : ℕ} (hc : c < W.length) :
    Estep (pos W c) (tape W) = some (tape (step c W)) := by
  have hle : pos W c + (h + 1) ≤ 3 + wid W := by rw [← pos_length]; exact pos_gap o.width hc hc
  have tl : tape W = (base ++ rows (pos W) 3 (W.take c)) ++ rows (pos W) (pos W c) (W.drop c) ++ [] := by
    rw [tape, rows_split _ _ c]; simp
  have wd : wid (W.take c) + wid (W.drop c) = wid W := by rw [← wid_append, List.take_append_drop]
  unfold Estep
  rw [tape_length]
  conv_lhs => rw [tl]
  rw [copied_shift (s := pos W c) (δ := 2 + wid W + 1 - pos W c) (a := pos W c) (b := 2 + wid W + 1) (by simp) rfl
    (by unfold pos; omega) rfl (by simp [base, pos]; omega) (by simp [pos]; omega)
    (fun y hy => entry_unary hy) (fun r hr y hy => by have := o.rows_drop_le c r hr y hy; omega)
    (by simp [base]; omega)]
  rw [← tl]
  congr 1
  have mv := fun p (hp : p < W.length) => moves_pos (R := (W.drop c).map fun x => (x.1.map (sh c (W.length - c)), x.2))
    o.width hc (by simp [List.map_map, Function.comp_def]) hp
  rw [show 2 + wid W + 1 - pos W c = 3 + wid W - pos W c by omega,
    rows_shift (D' := pos (step c W)) (f := sh c (W.length - c)) (h := h) (by unfold pos; omega) (fun x hx =>
      ⟨o.height x (List.mem_of_mem_drop hx), fun p hp => mv p (mem_parent_lt o (List.mem_of_mem_drop hx) hp)⟩) le_rfl]
  rw [show pos W c + (3 + wid W - pos W c) = 3 + wid W by omega]
  conv_rhs => rw [tape, step, rows_append]
  rw [tape, List.append_assoc, ← step]
  congr 2
  refine rows_congr (fun x hx p hp => ?_) _
  exact (pos_left (mem_parent_lt o hx hp).le).symm

end LogicUnity.CrossRepo.MatrixTape
