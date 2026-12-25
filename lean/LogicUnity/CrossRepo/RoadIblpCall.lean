import LogicUnity.CrossRepo.RoadIblpCopy

/-! Rule M: the tape's own scan, the cut of the diagram, and one covered call (`cover_M`). -/
namespace LogicUnity.CrossRepo.RoadIblpCall

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover RoadIblpCopy

/-- a tape row at place v -/
structure Fine (r : DRow) (v : ℕ) : Prop where
  shape : Shape r v
  plump : Plump r

theorem mapR_fine {f : ℕ → ℕ} (m : StrictMono f) {r : DRow} {v : ℕ} (h : Fine r v) : Fine (mapR f r) (f v) :=
  ⟨mapR_shape m h.shape, by unfold Plump; rw [mapR_card m]; exact h.plump⟩

theorem family_fine {X : Diagram} (t : Tops X) {r : DRow} (h : Fine r (X.length + 1)) :
    ∀ j ≤ (nativeT X r).card, Fine (member (X.length + 1) r (nativeT X r) j) (X.length + 1 + j) := by
  intro j hj
  by_cases e : nativeT X r = ∅
  · rw [e] at hj ⊢
    have : j = 0 := by simpa using hj
    subst this; rw [member_empty]; exact h
  have med : r.pts.card = 2 * r.step := by
    by_contra k; exact e (if_neg k)
  have en : nativeT X r = native X r := if_pos med
  have two : 2 ≤ r.step := by
    by_contra k
    have one : r.step = 1 := by have := h.shape.pos; omega
    exact e (en.trans (if_pos (.inl one)))
  have mem := mem_native t h.shape two le_rfl
  rw [← en] at mem
  have s : Site (X.length + 1) r (nativeT X r) (Row.pivot r) (Row.lim r) :=
    ⟨h.shape.top, two, by omega, h.shape.pivot, h.shape.lim, fun x hx => ⟨((mem x).mp hx).1, ((mem x).mp hx).2.1⟩⟩
  have cm := s.card_member hj
  have ge : 2 + j ≤ (member (X.length + 1) r (nativeT X r) j).step := by
    change 2 + j ≤ (if _ then r.step else r.step + 1) + j
    split
    · exact Nat.add_le_add_right two j
    · exact Nat.add_le_add_right (two.trans (Nat.le_succ _)) j
  refine ⟨⟨s.member_top j, by omega, ?_, ?_⟩, ?_⟩
  · split at cm <;> omega
  · split at cm
    · right; right; omega
    · right; left; omega
  · right
    split at cm
    · next k =>
      have : (member (X.length + 1) r (nativeT X r) j).step = r.step + 1 + j := by
        change (if _ then r.step else r.step + 1) + j = _
        rw [if_neg (by omega)]
      omega
    · omega

theorem tape_scan : ∀ (n : ℕ) (src : List DRow), src.length = n → ∀ (X : Diagram) (book : List (Finset ℕ)),
    X ≠ [] → (∀ v, 0 < v → v ≤ X.length → Fine (row X v) v) →
    (∀ k < n, (src_ src k).marks = ∅ ∧ Fine (src_ src k) (X.length + 1 + k)) →
    Stages nativeT StageOK n X book src ∧
      ∀ v, 0 < v → v ≤ (scanG nativeT n X book src).length → Fine (row (scanG nativeT n X book src) v) v := by
  intro n
  induction n with
  | zero => intro src _ X book _ h _; exact ⟨trivial, h⟩
  | succ n ih =>
    intro src hn X book ne fX fs
    obtain _ | ⟨r, rest⟩ := src
    · simp at hn
    have rl0 : rest.length = n := by simpa using hn
    obtain ⟨m0, f0⟩ := fs 0 (by omega)
    have m0 : r.marks = ∅ := m0
    have f0 : Fine r (X.length + 1) := f0
    have es : markC r (recordOf X book r) = r := markC_none m0 _
    have tX : Tops X := fun v a b => (fX v a b).shape.top
    simp only [Stages, scanG]
    rw [es]
    set T0 := nativeT X r with hT0
    have lX' : (X ++ family (X.length + 1) r T0).length = X.length + T0.card + 1 := by
      rw [List.length_append, length_family]; omega
    have gm : StrictMono (fun v => if X.length + 1 < v then v + T0.card else v) := by
      intro u v l; simp only; split <;> split <;> omega
    have := ih (rest.map (raise (X.length + 1) T0.card)) (by simp [rl0]) (X ++ family (X.length + 1) r T0)
      (book ++ (T0 :: List.replicate T0.card ∅)) (by simp [ne]) (by
        intro v a b
        by_cases o : v ≤ X.length
        · rw [row_append_left a o]; exact fX v a o
        · rw [lX'] at b
          have := family_fine tX f0 (v - (X.length + 1)) (by rw [← hT0]; omega)
          rw [← hT0] at this
          rw [show v = X.length + 1 + (v - (X.length + 1)) by omega, row_family (by omega)]
          exact this) (by
        intro k hk
        have rg : src_ (rest.map (raise (X.length + 1) T0.card)) k =
            mapR (fun v => if X.length + 1 < v then v + T0.card else v) (src_ rest k) := by
          unfold src_
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_map]; rfl
        obtain ⟨m1, f1⟩ := fs (k + 1) (by omega)
        have m1 : (src_ rest k).marks = ∅ := m1
        have f1 : Fine (src_ rest k) (X.length + 1 + (k + 1)) := f1
        rw [rg]
        refine ⟨by change (src_ rest k).marks.image _ = ∅; rw [m1]; rfl, ?_⟩
        have := mapR_fine gm f1
        rw [if_pos (by omega)] at this
        rw [lX', show X.length + T0.card + 1 + 1 + k = X.length + 1 + (k + 1) + T0.card by omega]; exact this)
    exact ⟨⟨⟨f0.shape.top, by rw [m0]; exact empty_subset _, f0.shape.pos, .inl m0⟩, this.1⟩, this.2⟩

/-- forget the marks -/
def strip (X : Diagram) : Diagram := X.map fun r => ⟨r.pts, r.step, ∅⟩

theorem row_strip (X : Diagram) (v : ℕ) : row (strip X) v = ⟨(row X v).pts, (row X v).step, ∅⟩ := by
  unfold row strip
  rcases Nat.lt_or_ge (v - 1) X.length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ h]

theorem _root_.LogicUnity.CrossRepo.RoadIblpCover.Cov.strip {φ : ℕ → ℕ} {T X : Diagram} (c : Cov φ T X) : Cov φ (strip T) X := by
  have l : (RoadIblpCall.strip T).length = T.length := by simp [RoadIblpCall.strip]
  refine ⟨c.mono, c.zero, c.one, by rw [l]; exact c.last, fun v a b => ?_⟩
  have R := c.rows v a (by rwa [l] at b)
  refine ⟨?_, ?_, ?_⟩
  · rw [row_strip]; exact R.first
  · rw [row_strip]; exact R.pair
  · intro md m hm
    rw [row_strip] at md hm
    obtain ⟨S, L⟩ := R.lad md m hm
    refine ⟨S, ?_⟩
    have : Low φ (RoadIblpCall.strip T) v = Low φ T v := by
      funext x y; unfold Low; rw [row_strip]; rfl
    rw [this, row_strip]; exact L

/-- a tape in the form of a diagram without marks -/
structure Tape (T : Diagram) : Prop where
  fine : ∀ v, 0 < v → v ≤ T.length → Fine (row T v) v
  marks : ∀ v, (row T v).marks = ∅

/-- the last row can be used for copying -/
structure Copyable (T : Diagram) : Prop where
  pos : 0 < Row.pivot (last T)
  good : ∀ v, Row.pivot (last T) ≤ v → v < Row.lim (last T) → Good (last T) (row T v).pts

/-- number of rows that a copy of the tape appends -/
def span (T : Diagram) : ℕ := Row.lim (last T) - Row.pivot (last T)

/-- rule M: copy, then complete the copied rows natively -/
def callM (T : Diagram) : Diagram :=
  strip (scanG nativeT (span T) T.dropLast (List.replicate (T.length - 1) ∅) ((bareCopy T (span T)).drop (T.length - 1)))

theorem bareCopy_split (X : Diagram) (k : ℕ) : X.dropLast ++ (bareCopy X k).drop (X.length - 1) = bareCopy X k := by
  unfold bareCopy
  rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp)]; rfl

/-- cutting off rows -/
theorem cut {D X : Diagram} (h : Reach D X) : ∀ k ≤ X.length, Reach D (X.take k) ∧ Relation.ReflTransGen Child (X.take k) X := by
  have key : ∀ d ≤ X.length, Reach D (X.take (X.length - d)) ∧ Relation.ReflTransGen Child (X.take (X.length - d)) X := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.sub_zero, List.take_length]; exact ⟨h, .refl⟩
    | succ d ih =>
      intro hd
      obtain ⟨a, b⟩ := ih (by omega)
      have e : op (X.take (X.length - d)) 0 = X.take (X.length - (d + 1)) := by
        unfold op; rw [if_pos (.inl rfl), List.dropLast_eq_take, List.length_take, List.take_take]; congr 1; omega
      refine ⟨e ▸ .next a 0, .head ⟨?_, 0, e.symm⟩ b⟩
      intro k; have := congrArg List.length k; rw [List.length_take, List.length_nil] at this; omega
  intro k hk
  have := key (X.length - k) (by omega)
  rwa [show X.length - (X.length - k) = k by omega] at this

theorem _root_.LogicUnity.CrossRepo.RoadIblpCover.Cov.cut {φ : ℕ → ℕ} {T X : Diagram} (c : Cov φ T X) (tp : Tape T) (T0 : 0 < T.length) :
    φ T.length ≤ X.length ∧ PreCov φ T (X.take (φ T.length)) ∧ (X.take (φ T.length)).length = φ T.length := by
  have le : φ T.length ≤ X.length := by have := c.mono (show T.length < T.length + 1 by omega); have := c.last; omega
  have l : (X.take (φ T.length)).length = φ T.length := by simp [le]
  have p : 0 < φ T.length := lt_of_le_of_lt (Nat.zero_le _) (c.mono T0)
  have rw' : ∀ w, w ≤ φ T.length → row (X.take (φ T.length)) w = row X w := by
    intro w h
    refine (row_prefix (List.take_prefix _ X) ?_ (by rw [l]; exact h)).symm
    intro k; rw [k] at l; simp at l; omega
  have R := c.rows T.length T0 le_rfl
  refine ⟨le, ⟨c.mono, c.zero, c.one, fun v v0 vl => ?_, ?_, ?_⟩, l⟩
  · refine (c.rows v v0 vl.le).congr (tp.fine v v0 vl.le).shape (fun _ _ => rfl) rfl (c.mono (Nat.lt_succ_self v)) fun w _ h => ?_
    exact rw' w (by have := c.mono.monotone (show v + 1 ≤ T.length from vl); omega)
  · rw [rw' _ le_rfl]; exact R.first
  · rw [rw' _ le_rfl]; exact R.pair

theorem fresh_one {X : Diagram} (p0 : 0 < Row.pivot (last X)) (l : Row.pivot (last X) < X.length) :
    fresh X 1 = (bareCopy X (X.length - Row.pivot (last X))).drop (X.length - 1) := by
  unfold fresh bareCopy
  change (copy X).dropLast.drop _ = _
  congr 1
  unfold copy
  rw [List.dropLast_append_of_ne_nil (by simp; omega)]
  congr 1
  rw [List.dropLast_eq_take]; congr 1; simp; omega

theorem append_drop_bare (X : Diagram) (k : ℕ) : X.dropLast ++ (bareCopy X k).drop (X.length - 1) = bareCopy X k :=
  bareCopy_split X k

/-- **One call by rule M is covered**, by a diagram reached in at least one step. -/
theorem cover_M {D X T : Diagram} {φ : ℕ → ℕ} (F : Facts D) (h : Reach D X) (c : Cov φ T X) (tp : Tape T)
    (T0 : 2 ≤ T.length) (cp : Copyable T) :
    ∃ φ' X', Reach D X' ∧ Relation.TransGen Child X' X ∧ Cov φ' (callM T) X' ∧ Tape (callM T) := by
  obtain ⟨le, pc, lY⟩ := c.cut tp (by omega)
  obtain ⟨rY, wY⟩ := cut h _ le
  set Y := X.take (φ T.length) with hY
  have T1 : 0 < T.length := by omega
  have N2 : 2 ≤ Y.length := by
    rw [lY]; have := c.mono (show 1 < T.length by omega); rw [c.one] at this; omega
  have shT := fun v a b => (tp.fine v a b).shape
  have shY := F.shape Y rY
  have sC : Shape (last T) T.length := shT _ T1 le_rfl
  have sC' : Shape (last Y) Y.length := shY _ (by omega) le_rfl
  -- pivots correspond
  have ea : Row.pivot (last Y) = φ (Row.pivot (last T)) := by
    have q := pc.pair _ _ sC.pivot_pair
    rw [← lY] at q
    change Pair (last Y) _ _ at q
    refine nth_eq q.1 ?_
    have := q.2.2; rwa [cnt_top sC'.top.2, Nat.zero_add] at this
  have pY : 0 < Row.pivot (last Y) := by rw [ea]; exact lt_of_le_of_lt (Nat.zero_le _) (c.mono cp.pos)
  have R0 := F.ready Y rY pY 0
  change Ready Y at R0
  have gY : ∀ v, Row.pivot (last Y) ≤ v → v ≤ Y.length → Good (last Y) (row Y v).pts :=
    fun v a b x hx l1 l2 => R0.src v a b x hx l1 l2
  obtain ⟨φ₁, c1, _, _⟩ := cover_bare pc T1 lY.symm shT shY cp.pos cp.good gY
  -- the bare rows of T
  have ab : Row.pivot (last T) < Row.lim (last T) := sC.pivot_lim
  have bn : Row.lim (last T) ≤ T.length := sC.top.2 _ sC.lim.1
  have lA : (bareCopy T (span T)).length = T.length - 1 + span T := bare_length (by unfold span; omega) cp.pos
  have fA : ∀ v, 0 < v → v ≤ (bareCopy T (span T)).length → Fine (row (bareCopy T (span T)) v) v := by
    intro v a b
    by_cases o : v < T.length
    · rw [bare_old a o]; exact tp.fine v a o.le
    · rw [lA] at b
      have e : v = T.length + (v - T.length) := by omega
      have hy : Row.pivot (last T) + (v - T.length) < Row.lim (last T) := by unfold span at b; omega
      rw [e, bare_new T1 cp.pos (by omega) (by omega)]
      have g := cp.good _ (by omega) hy
      have f := tp.fine (Row.pivot (last T) + (v - T.length)) (by have := cp.pos; omega) (by omega)
      have m := moved_transfer T (last T) (row T (Row.pivot (last T) + (v - T.length)))
      have mo := ren_mono sC g
      have s := m.shape mo f.shape
      rw [ren_high sC (by omega)] at s
      have q := m.plump mo f.plump
      rw [show T.length + (v - T.length) = Row.pivot (last T) + (v - T.length) + (T.length - Row.pivot (last T)) by omega]
      exact ⟨s, q⟩
  have mA : ∀ v, (row (bareCopy T (span T)) v).marks = ∅ := by
    intro v
    unfold row
    rcases Nat.lt_or_ge (v - 1) (bareCopy T (span T)).length with hv | hv
    · rw [List.getD_eq_getElem _ _ hv]
      have mem := List.getElem_mem hv
      generalize (bareCopy T (span T))[v - 1] = r at mem
      unfold bareCopy at mem
      have old : ∀ r ∈ T, r.marks = ∅ := by
        intro r hr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
        have := tp.marks (i + 1)
        unfold row at this; rwa [List.getD_eq_getElem _ _ (by simpa using hi)] at this
      rcases List.mem_append.mp mem with k | k
      · exact old r (List.mem_of_mem_dropLast k)
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp (List.mem_of_mem_take k)
        change ((r'.marks.filter _).image _) = ∅
        rw [old r' (List.mem_of_mem_drop hr')]; rfl
    · rw [List.getD_eq_default _ _ hv]
  -- the scan of T
  set srcA := (bareCopy T (span T)).drop (T.length - 1) with hsA
  have eA : T.dropLast ++ srcA = bareCopy T (span T) := bareCopy_split _ _
  have lsA : srcA.length = span T := by rw [hsA, List.length_drop, lA]; omega
  have neT : T.dropLast ≠ [] := by
    intro k; have := congrArg List.length k; rw [List.length_dropLast, List.length_nil] at this; omega
  have lT : T.dropLast.length + 1 = T.length := by rw [List.length_dropLast]; omega
  have rA : ∀ k < span T, row (bareCopy T (span T)) (T.dropLast.length + 1 + k) = src_ srcA k := by
    intro k _; rw [← eA, row_append_right]
  have tA : ∀ v, 0 < v → v ≤ T.dropLast.length → Fine (row T.dropLast v) v := by
    intro v a b
    rw [← row_append_left (Y := srcA) a b, eA]; exact fA v a (by rw [lA]; omega)
  obtain ⟨stA, fA'⟩ := tape_scan (span T) srcA lsA T.dropLast (List.replicate (T.length - 1) ∅) neT tA
    (fun k hk => by rw [← rA k hk]; exact ⟨mA _, fA _ (by omega) (by rw [lA]; omega)⟩)
  set A' := scanG nativeT (span T) T.dropLast (List.replicate (T.length - 1) ∅) srcA with hA'
  obtain ⟨ψA, UA, recA, dA, _⟩ := scan_done steady_nativeT (span T) srcA lsA T.dropLast (List.replicate (T.length - 1) ∅)
    neT (by simp)
    (fun k hk x hx => by rw [← rA k hk] at hx; exact (fA _ (by omega) (by rw [lA]; omega)).shape.top.2 x hx)
    (fun k hk => by rw [← rA k hk, mA]; exact empty_subset _)
    (fun v a b => (fA' v a b).shape.top) stA
  have CA := comp_of_done neT dA
  rw [eA, lT] at CA
  -- the scan of Y
  have pl : Row.pivot (last Y) < Y.length := R0.lt
  set srcB := fresh Y 1 with hsB
  have eB : Y.dropLast ++ srcB = bareCopy Y (Y.length - Row.pivot (last Y)) := by
    rw [hsB, fresh_one pY pl]; exact bareCopy_split _ _
  have lB : (bareCopy Y (Y.length - Row.pivot (last Y))).length = Y.length - 1 + (Y.length - Row.pivot (last Y)) :=
    bare_length (by omega) pY
  have neY : Y.dropLast ≠ [] := by
    intro k; have := congrArg List.length k; rw [List.length_dropLast, List.length_nil] at this; omega
  have lY1 : Y.dropLast.length + 1 = Y.length := by rw [List.length_dropLast]; omega
  have eZ : op Y 2 = scanG native srcB.length Y.dropLast (List.replicate (Y.length - 1) ∅) srcB := by
    unfold op; rw [if_neg (by omega), if_neg (by omega)]
    exact scan_eq _ _ _ _
  set Z := op Y 2 with hZ
  have rZ : Reach D Z := .next rY 2
  have shZ := F.shape Z rZ
  have sB : ∀ v, 0 < v → v ≤ (bareCopy Y (Y.length - Row.pivot (last Y))).length →
      Shape (row (bareCopy Y (Y.length - Row.pivot (last Y))) v) v ∧
      (row (bareCopy Y (Y.length - Row.pivot (last Y))) v).marks ⊆ (row (bareCopy Y (Y.length - Row.pivot (last Y))) v).pts := by
    intro v a b
    by_cases o : v < Y.length
    · rw [bare_old a o]; exact ⟨shY v a o.le, F.marks Y rY v a o.le⟩
    · rw [lB] at b
      have e : v = Y.length + (v - Y.length) := by omega
      rw [e, bare_new (by omega) pY (by omega) (by omega)]
      set w := Row.pivot (last Y) + (v - Y.length) with hw
      have m := moved_transfer Y (last Y) (row Y w)
      have s := m.shape (ren_mono sC' (gY w (by omega) (by omega))) (shY w (by omega) (by omega))
      rw [ren_high sC' (by omega)] at s
      rw [show Y.length + (v - Y.length) = w + (Y.length - Row.pivot (last Y)) by omega]
      exact ⟨s, image_subset_image ((filter_subset _ _).trans (F.marks Y rY w (by omega) (by omega)))⟩
  have rB : ∀ k, row (bareCopy Y (Y.length - Row.pivot (last Y))) (Y.dropLast.length + 1 + k) = src_ srcB k := by
    intro k; rw [← eB, row_append_right]
  have lsB : srcB.length = Y.length - Row.pivot (last Y) := by
    have := congrArg List.length eB; rw [List.length_append, lB, List.length_dropLast] at this; omega
  have stB := Stages.imp (fun _ _ _ m => MarkFacts.ok m) _ _ _ _ (F.stage Y rY pY 1 (by omega))
  rw [← hsB] at stB
  obtain ⟨ψB, UB, recB, dB, _⟩ := scan_done steady_native srcB.length srcB rfl Y.dropLast (List.replicate (Y.length - 1) ∅)
    neY (by simp)
    (fun k hk x hx => by rw [← rB k] at hx; exact (sB _ (by omega) (by rw [lB]; omega)).1.top.2 x hx)
    (fun k hk => by rw [← rB k]; exact (sB _ (by omega) (by rw [lB]; omega)).2)
    (by rw [← eZ]; exact fun v a b => (shZ v a b).top) stB
  have CB := comp_of_done neY dB
  rw [eB, lY1, ← eZ] at CB
  have hn : φ₁ T.length = Y.length := by
    rw [lY]; exact ‹∀ x ≤ T.length, φ₁ x = φ x› _ le_rfl
  obtain ⟨φ₂, c2, _⟩ := cover_scan CA CB c1 hn mA (fun v a b => (fA v a b).shape) (fun v a b => (sB v a b).1)
    (fun v a b => (fA' v a b).shape) shZ (fun v a b => (fA' v a b).plump) (F.ways Z rZ)
  refine ⟨φ₂, Z, rZ, .head' ⟨?_, 2, rfl⟩ wY, c2.strip, ⟨fun v a b => ?_, fun v => by unfold callM; rw [row_strip]⟩⟩
  · intro k; rw [k] at N2; simp at N2
  · have l : (callM T).length = A'.length := by unfold callM; simp [strip, hA', hsA]
    unfold callM; rw [row_strip]
    have := fA' v a (by rwa [l] at b)
    exact ⟨⟨this.shape.top, this.shape.pos, this.shape.len, this.shape.kind⟩, this.plump⟩

end LogicUnity.CrossRepo.RoadIblpCall
