import LogicUnity.CrossRepo.RoadIblpLimit

/-! The three kinds of calls together, and the end of every run (`covered_acc`). -/
namespace LogicUnity.CrossRepo.RoadIblpRank

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover RoadIblpCopy RoadIblpCall RoadIblpLimit

/-- the last row is {0, 1, 2, a, n} with step 3, or anything with the same two pairs -/
structure LimitRow (T : Diagram) (a : ℕ) : Prop where
  first : First (last T) 0
  low : Pair (last T) 0 a
  high : Pair (last T) 1 T.length
  pos : 0 < a
  lt : a < T.length

theorem marks_fine {X : Diagram} (h : ∀ v, 0 < v → v ≤ X.length → (row X v).marks = ∅) (v : ℕ) : (row X v).marks = ∅ := by
  rcases Nat.eq_zero_or_pos v with e | p
  · subst e
    rcases Nat.eq_zero_or_pos X.length with e | q
    · rw [List.length_eq_zero_iff.mp e]; rfl
    · exact h 1 (by omega) q
  · by_cases l : v ≤ X.length
    · exact h v p l
    · unfold row; rw [List.getD_eq_default _ _ (by omega)]

/-- the call with number 1 for a last row with pivot 1: it only replaces the last row -/
theorem op_one {D Y : Diagram} (F : Facts D) (rY : Reach D Y) (N2 : 2 ≤ Y.length) {b : ℕ}
    (f0 : First (last Y) 0) (p0 : Pair (last Y) 0 b) (p1 : Pair (last Y) 1 Y.length) :
    ∃ r : DRow, op Y 1 = Y.dropLast ++ [r] ∧ r.pts = {b, Y.length} ∧ r.step = 1 := by
  have sC : Form (last Y) Y.length := (F.shape Y rY _ (by omega) le_rfl).toForm
  have pv : Row.pivot (last Y) = 1 := nth_eq p1.1 (by rw [p1.2.2, cnt_top sC.top.2]; omega)
  have pY : 0 < Row.pivot (last Y) := by omega
  have lo : Row.low (last Y) = 0 := (Form.low sC).uniq f0
  have s1 := F.shape Y rY 1 (by omega) (by omega)
  have sub : (row Y 1).pts ⊆ {0, 1} := fun x hx => by
    have := s1.top.2 x hx; simp only [mem_insert, mem_singleton]; omega
  have c2 : (row Y 1).pts.card ≤ 2 := (card_le_card sub).trans (by rw [card_pair (by omega)])
  have st : (row Y 1).step = 1 := by have := s1.pos; have := s1.len; omega
  have pt : (row Y 1).pts = {0, 1} := eq_of_subset_of_card_le sub (by
    rw [card_pair (by omega)]; have := s1.len; omega)
  set r := transfer Y (last Y) (row Y 1) with hr
  have r0 : Row.ren (last Y) Y.length 0 = b := by
    have q := ren_mid sC (x := 0) (by omega) (by omega) ⟨p0.1, by have := p0.2.2; omega⟩
    exact cnt_inj q.2.1 p0.2.1 (by have := q.2.2; have := p0.2.2; omega)
  have r1 : Row.ren (last Y) Y.length 1 = Y.length := by
    rw [ren_high sC (by omega), pv]; omega
  have rp : r.pts = {b, Y.length} := by
    change (row Y 1).pts.image _ = _
    rw [pt, image_insert, image_singleton, r0, r1]
  have rs : r.step = 1 := st
  refine ⟨r, ?_, rp, rs⟩
  -- the first row of the scan is r
  have lt : Row.pivot (last Y) < Y.length := by omega
  have B := bareCopy_split Y (Y.length - Row.pivot (last Y))
  rw [← fresh_one pY lt] at B
  have hd : row (Y.dropLast ++ fresh Y 1) (Y.dropLast.length + 1 + 0) = r := by
    rw [B, show Y.dropLast.length + 1 + 0 = Y.length + 0 by rw [List.length_dropLast]; omega,
      bare_new (by omega) pY (by omega) (by omega), pv]
  rw [row_append_right] at hd
  have ls : (fresh Y 1).length = Y.length - 1 := by
    have := congrArg List.length B
    rw [List.length_append, List.length_dropLast, bare_length (by omega) pY] at this; omega
  have sg := F.stage Y rY pY 1 (by omega)
  have e : op Y 1 = (scan (fresh Y 1).length Y.dropLast (List.replicate (Y.length - 1) ∅) (fresh Y 1)).take Y.length := by
    unfold op; rw [if_neg (by omega), if_pos rfl]; rfl
  obtain ⟨r', rest, hf⟩ : ∃ r' rest, fresh Y 1 = r' :: rest := by
    cases h : fresh Y 1 with
    | nil => rw [h] at ls; simp at ls; omega
    | cons r' rest => exact ⟨r', rest, rfl⟩
  rw [hf] at hd sg e
  have : r' = r := hd
  subst this
  simp only [List.length_cons, Stages] at sg
  have mk : r.marks = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro x hx
    have w := sg.1.window x hx
    have : r.pts.card ≤ 2 := by rw [rp]; exact card_le_two
    omega
  rw [e, scan_eq]
  simp only [List.length_cons, scanG]
  rw [markC_none mk]
  have nt : native Y.dropLast r = ∅ := if_pos (.inl rs)
  rw [nt]
  have ff : family (Y.dropLast.length + 1) r ∅ = [r] := if_pos rfl
  rw [ff]
  obtain ⟨W, hW⟩ := scan_prefix (nat := native) rest.length (Y.dropLast ++ [r])
    (List.replicate (Y.length - 1) ∅ ++ ∅ :: List.replicate (∅ : Finset ℕ).card ∅) (rest.map (raise (Y.dropLast.length + 1) (∅ : Finset ℕ).card))
  rw [← hW, List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]

/-- **One call by the limit rule is covered.** -/
theorem cover_E {D X T : Diagram} {φ : ℕ → ℕ} (F : Facts D) (h : Reach D X) (c : Cov φ T X) (tp : Tape T)
    (T0 : 2 ≤ T.length) {a : ℕ} (lr : LimitRow T a) {k : ℕ} (k0 : 0 < k) :
    ∃ φ' X', Reach D X' ∧ Relation.TransGen Child X' X ∧ Cov φ' (callE T a k) X' ∧ Tape (callE T a k) := by
  obtain ⟨le, pc, lY⟩ := c.cut tp (by omega)
  obtain ⟨rY, wY⟩ := cut h _ le
  set Y := X.take (φ T.length) with hY
  have N2 : 2 ≤ Y.length := by
    rw [lY]; have := c.mono (show 1 < T.length by omega); rw [c.one] at this; omega
  have f0 : First (last Y) 0 := by
    have := pc.first _ lr.first; rw [← lY, c.zero] at this; exact this
  have p0 : Pair (last Y) 0 (φ a) := by
    have := pc.pair _ _ lr.low; rw [← lY, c.zero] at this; exact this
  have p1 : Pair (last Y) 1 Y.length := by
    have := pc.pair _ _ lr.high; rw [← lY, c.one] at this; exact this
  obtain ⟨r, eX, rp, rs⟩ := op_one F rY N2 f0 p0 p1
  set X1 := op Y 1 with hX1
  have r1 : Reach D X1 := .next rY 1
  have l1 : X1.length = Y.length := by rw [eX]; simp; omega
  have neY : Y ≠ [] := by intro q; rw [q] at N2; simp at N2
  have la : last X1 = r := by
    unfold last; rw [l1, eX]
    have := row_append_right (X := Y.dropLast) (Y := [r]) 0
    rw [List.length_dropLast, show Y.length - 1 + 1 + 0 = Y.length by omega] at this
    exact this
  have E1 : Ends X1 (φ a) := by
    refine ⟨by rw [la, rp, l1], by rw [la, rs], ?_, ?_⟩
    · exact lt_of_le_of_lt (Nat.zero_le _) (c.mono lr.pos)
    · rw [l1, lY]; exact c.mono lr.lt
  have ET := Ends.withEnd_ends (T := T) (by omega) lr.pos lr.lt
  set T1 := withEnd T a with hT1
  have lT1 : T1.length = T.length := by rw [hT1]; simp [withEnd]; omega
  have oT : ∀ v, 0 < v → v < T.length → row T1 v = row T v := fun v p q => by
    rw [hT1]; unfold withEnd
    rw [row_append_left p (by rw [List.length_dropLast]; omega), row_dropLast p q]
  have oX : ∀ v, 0 < v → v < Y.length → row X1 v = row Y v := fun v p q => by
    rw [eX, row_append_left p (by rw [List.length_dropLast]; omega), row_dropLast p q]
  have hN : φ T1.length = X1.length := by rw [lT1, l1, lY]
  have R : Run φ T.length T1 X1 := by
    refine ⟨⟨φ, a, ET, E1, ⟨c.mono, c.zero, c.one, fun v p q => ?_, ?_, ?_⟩, hN, fun _ _ => rfl⟩, lT1.ge, ?_, ?_, by omega⟩
    · rw [lT1] at q
      refine (pc.rows v p q).congr (tp.fine v p q.le).shape (fun _ _ => rfl) (oT v p q) (c.mono (Nat.lt_succ_self v)) fun w w1 w2 => ?_
      have := c.mono p; have := c.mono.monotone (show v + 1 ≤ T.length from q)
      exact oX w (by omega) (by omega)
    · intro m hm; rw [ET.first hm, hN]; exact E1.is_first
    · intro x y p
      obtain ⟨rfl, rfl⟩ := ET.pair p
      rw [hN]; exact E1.is_pair
    · intro v p q; rw [lT1] at q; rw [oT v p q]; exact ⟨tp.fine v p q.le, tp.marks v⟩
    · intro v p q; exact ⟨F.shape X1 r1 v p q.le, F.marks X1 r1 v p q.le⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨φ', cc, ag, _⟩ := (R.copies j).1.bare
  obtain ⟨RK, pT, pX⟩ := R.copies (j + 1)
  have dT : T1.dropLast = T.dropLast := by rw [hT1]; exact List.dropLast_concat
  rw [dT] at pT
  have eA := drop_prefix pT
  have eB := drop_prefix pX
  rw [List.length_dropLast] at eA eB
  have eB' : X1.dropLast ++ fresh X1 (j + 1) = (copies X1 (j + 1)).dropLast := eB
  have go := cover_go (φ := φ') (k := j + 1) F r1 (by rw [E1.pivot]; exact E1.pos) (by omega) (by omega)
    (P := T.dropLast) (src := (copies T1 (j + 1)).dropLast.drop (T.length - 1))
    (by intro q; have := congrArg List.length q; rw [List.length_dropLast, List.length_nil] at this; omega)
    (by
      rw [eA]; intro v p q; rw [List.length_dropLast] at q
      rw [row_dropLast p (by omega)]; exact (RK.fine v p (by omega)).1)
    (by
      rw [eA]; refine marks_fine fun v p q => ?_
      rw [List.length_dropLast] at q
      rw [row_dropLast p (by omega)]; exact (RK.fine v p (by omega)).2)
    (by
      rw [eB']; intro v p q; rw [List.length_dropLast] at q
      rw [row_dropLast p (by omega)]; exact RK.shape v p (by omega))
    (by rw [eA, eB']; exact cc)
    (by rw [List.length_dropLast, show T.length - 1 + 1 = T.length by omega, ag _ le_rfl, l1, lY])
  obtain ⟨φ₂, c2, t2⟩ := go
  have neX : X1 ≠ [] := by intro q; rw [q] at l1; simp at l1; omega
  exact ⟨φ₂, _, .next r1 _, .head ⟨neX, _, rfl⟩ (.head' ⟨neY, 1, rfl⟩ wY), c2, t2⟩

/-- **Dropping the last row is covered.** -/
theorem cover_drop {D X T : Diagram} {φ : ℕ → ℕ} (h : Reach D X) (c : Cov φ T X) (tp : Tape T) (T0 : 2 ≤ T.length) :
    ∃ φ' X', Reach D X' ∧ Relation.TransGen Child X' X ∧ Cov φ' T.dropLast X' ∧ Tape T.dropLast := by
  obtain ⟨le, pc, lY⟩ := c.cut tp (by omega)
  have N0 : 1 < φ T.length := by have := c.mono (show 1 < T.length by omega); rw [c.one] at this; omega
  obtain ⟨rZ, wZ⟩ := cut h (φ T.length - 1) (by omega)
  have lZ : (X.take (φ T.length - 1)).length = φ T.length - 1 := by rw [List.length_take]; omega
  have lT : T.dropLast.length = T.length - 1 := List.length_dropLast
  have neZ : X.take (φ T.length - 1) ≠ [] := by intro q; rw [q] at lZ; simp at lZ; omega
  refine ⟨φ, _, rZ, ?_, ⟨c.mono, c.zero, c.one, by rw [lT, lZ, show T.length - 1 + 1 = T.length by omega]; omega, fun v p q => ?_⟩,
    fun v p q => ?_, marks_fine fun v p q => ?_⟩
  · refine (Relation.reflTransGen_iff_eq_or_transGen.mp wZ).resolve_left fun q => ?_
    have := congrArg List.length q; omega
  · rw [lT] at q
    refine (c.rows v p (by omega)).congr (tp.fine v p (by omega)).shape (fun _ _ => rfl) (row_dropLast p (by omega))
      (c.mono (Nat.lt_succ_self v)) fun w w1 w2 => ?_
    have := c.mono.monotone (show v + 1 ≤ T.length by omega)
    exact (row_prefix (List.take_prefix _ X) neZ (by omega)).symm
  · rw [lT] at q; rw [row_dropLast p (by omega)]; exact tp.fine v p (by omega)
  · rw [lT] at q; rw [row_dropLast p (by omega)]; exact tp.marks v

/-- the calls of a tape: drop, rule M, the limit rule -/
inductive Call : Diagram → Diagram → Prop
  | drop {T} (h : 2 < T.length) : Call T.dropLast T
  | copy {T} (h : 2 < T.length) (c : Copyable T) : Call (callM T) T
  | limit {T a k} (h : 2 < T.length) (l : LimitRow T a) (k0 : 0 < k) : Call (callE T a k) T

/-- T is covered, with ladders, by a diagram reached from D -/
def Covered (D T : Diagram) : Prop := ∃ φ X, Reach D X ∧ Cov φ T X

theorem call_covered {D X T T' : Diagram} {φ : ℕ → ℕ} (F : Facts D) (h : Reach D X) (c : Cov φ T X) (tp : Tape T)
    (k : Call T' T) : ∃ φ' X', Reach D X' ∧ Relation.TransGen Child X' X ∧ Cov φ' T' X' ∧ Tape T' := by
  cases k with
  | drop l => exact cover_drop h c tp (by omega)
  | copy l cp => exact cover_M F h c tp (by omega) cp
  | limit l lr k0 => exact cover_E F h c tp (by omega) lr k0

/-- everything reached is accessible -/
theorem reach_acc {D X : Diagram} (F : Facts D) (h : Reach D X) : Acc Child X := by
  induction h with
  | here => exact F.acc
  | @next X h n ih =>
    by_cases e : X = []
    · subst e
      have : op [] n = [] := by unfold op; rw [if_pos (.inr rfl)]; rfl
      rw [this]; exact ih
    · exact ih.inv ⟨e, n, rfl⟩

/-- **From the outside facts: every covered tape is accessible for its calls.** -/
theorem covered_acc {D T : Diagram} (F : Facts D) (tp : Tape T) (c : Covered D T) : Acc Call T := by
  obtain ⟨φ, X, h, c⟩ := c
  have acc := (reach_acc F h).transGen
  suffices H : ∀ X, Acc (Relation.TransGen Child) X → Reach D X → ∀ φ T, Tape T → Cov φ T X → Acc Call T from
    H X acc h φ T tp c
  intro X acc
  induction acc with
  | intro X _ ih =>
    intro h φ T tp c
    refine .intro _ fun T' k => ?_
    obtain ⟨φ', X', h', lt, c', tp'⟩ := call_covered F h c tp k
    exact ih X' lt h' φ' T' tp' c'

end LogicUnity.CrossRepo.RoadIblpRank
