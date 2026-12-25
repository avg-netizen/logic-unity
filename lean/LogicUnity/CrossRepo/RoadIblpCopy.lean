import LogicUnity.CrossRepo.RoadIblpCover

/-! Lemma 4 of `iblp-trial/HAND.md`: the bare copy of a covered tape is covered by the bare copy. -/
namespace LogicUnity.CrossRepo.RoadIblpCopy

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover

/-! ### Renaming by a map that grows on the points of the row -/

section
variable {f : ℕ → ℕ} {A : Finset ℕ}

theorem cnt_image_on (m : StrictMonoOn f A) {x : ℕ} (hx : x ∈ A) : cnt (A.image f) (f x) = cnt A x := by
  unfold cnt
  have : (A.image f).filter (f x < ·) = (A.filter (x < ·)).image f := by
    ext z; simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, l⟩; exact ⟨y, ⟨hy, (m.lt_iff_lt hx hy).mp l⟩, rfl⟩
    · rintro ⟨y, ⟨hy, l⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, m hx hy l⟩
  rw [this, card_image_of_injOn]
  exact m.injOn.mono (by intro z hz; exact (mem_filter.mp hz).1)

/-- r' has the renamed points of r and the same step -/
def Moved (f : ℕ → ℕ) (r r' : DRow) : Prop := r'.pts = r.pts.image f ∧ r'.step = r.step

variable {r r' : DRow}

theorem Moved.pair (h : Moved f r r') (m : StrictMonoOn f r.pts) {x y : ℕ} (p : Pair r x y) : Pair r' (f x) (f y) := by
  unfold Pair; rw [h.1, h.2]
  exact ⟨mem_image_of_mem f p.1, mem_image_of_mem f p.2.1, by
    rw [cnt_image_on m p.1, cnt_image_on m p.2.1]; exact p.2.2⟩

theorem Moved.pair_inv (h : Moved f r r') (m : StrictMonoOn f r.pts) {x y : ℕ} (p : Pair r' x y) :
    ∃ x' y', x = f x' ∧ y = f y' ∧ Pair r x' y' := by
  unfold Pair at p; rw [h.1, h.2] at p
  obtain ⟨x', hx, rfl⟩ := mem_image.mp p.1
  obtain ⟨y', hy, rfl⟩ := mem_image.mp p.2.1
  exact ⟨x', y', rfl, rfl, hx, hy, by have := p.2.2; rwa [cnt_image_on m hx, cnt_image_on m hy] at this⟩

theorem Moved.card (h : Moved f r r') (m : StrictMonoOn f r.pts) : r'.pts.card = r.pts.card := by
  rw [h.1, card_image_of_injOn m.injOn]

theorem Moved.first (h : Moved f r r') (m : StrictMonoOn f r.pts) {a : ℕ} (k : First r a) : First r' (f a) := by
  unfold First; rw [h.1]
  refine ⟨mem_image_of_mem f k.1, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact (m.le_iff_le k.1 hy).mpr (k.2 y hy)

theorem Moved.form (h : Moved f r r') (m : StrictMonoOn f r.pts) {N : ℕ} (k : Form r N) : Form r' (f N) := by
  refine ⟨⟨by rw [h.1]; exact mem_image_of_mem f k.top.1, fun x hx => ?_⟩, by rw [h.2]; exact k.pos, ?_⟩
  · rw [h.1] at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; exact (m.le_iff_le hy k.top.1).mpr (k.top.2 y hy)
  · rw [h.card m, h.2]; exact k.len

theorem Moved.shape (h : Moved f r r') (m : StrictMonoOn f r.pts) {N : ℕ} (k : Shape r N) : Shape r' (f N) :=
  ⟨h.form m k.toForm, by rw [h.card m, h.2]; exact k.kind⟩

theorem Moved.pivot (h : Moved f r r') (m : StrictMonoOn f r.pts) {N : ℕ} (k : Form r N) :
    Row.pivot r' = f (Row.pivot r) := by
  refine nth_eq (by rw [h.1]; exact mem_image_of_mem f k.pivot.1) ?_
  rw [h.1, h.2, cnt_image_on m k.pivot.1]; exact k.pivot.2

theorem Moved.lim (h : Moved f r r') (m : StrictMonoOn f r.pts) {N : ℕ} (k : Form r N) :
    Row.lim r' = f (Row.lim r) := by
  refine nth_eq (by rw [h.1]; exact mem_image_of_mem f k.lim.1) ?_
  rw [h.1, h.2, cnt_image_on m k.lim.1]; exact k.lim.2

theorem Moved.plump (h : Moved f r r') (m : StrictMonoOn f r.pts) (k : Plump r) : Plump r' := by
  unfold Plump; rw [h.card m, h.2]; exact k

theorem Moved.med (h : Moved f r r') (m : StrictMonoOn f r.pts) : Med r' ↔ Med r := by
  unfold Med; rw [h.card m, h.2]
end

theorem Form.low {C : DRow} {N : ℕ} (h : Form C N) : First C (Row.low C) := by
  obtain ⟨x, hx, c⟩ := exists_cnt (A := C.pts) (k := C.pts.card - 1) (by have := h.len; omega)
  rw [Row.low, nth_eq hx c]
  refine ⟨hx, fun y hy => ?_⟩
  by_contra b
  have := cnt_lt (not_le.mp b) hx; have := cnt_lt_card hy; omega

/-! ### The renaming by a control row -/

/-- the points of a set are fit for renaming by C -/
def Good (C : DRow) (P : Finset ℕ) : Prop :=
  ∀ x ∈ P, Row.low C ≤ x → x < Row.pivot C → x ∈ C.pts ∧ C.step ≤ cnt C.pts x

section
variable {C : DRow} {N : ℕ} (h : Form C N)
include h

theorem ren_low {x : ℕ} (l : x < Row.low C) : Row.ren C N x = x := if_pos l

theorem ren_high {x : ℕ} (l : Row.pivot C ≤ x) : Row.ren C N x = x + (N - Row.pivot C) := by
  have := (Form.low h).2 _ h.pivot.1
  rw [Row.ren, if_neg (by omega), if_pos l]

theorem ren_mid {x : ℕ} (a : Row.low C ≤ x) (b : x < Row.pivot C) (c : x ∈ C.pts ∧ C.step ≤ cnt C.pts x) :
    Pair C x (Row.ren C N x) := by
  obtain ⟨z, hz, e⟩ := exists_cnt (A := C.pts) (k := cnt C.pts x - C.step) (by have := cnt_lt_card c.1; omega)
  rw [Row.ren, if_neg (by omega), if_neg (by omega), nth_eq hz e]
  exact ⟨c.1, hz, by omega⟩

theorem ren_mono {P : Finset ℕ} (g : Good C P) : StrictMonoOn (Row.ren C N) P := by
  have pN : Row.pivot C ≤ N := h.top.2 _ h.pivot.1
  intro x hx y hy l
  have mid : ∀ z ∈ P, Row.low C ≤ z → z < Row.pivot C → z < Row.ren C N z ∧ Row.ren C N z < N := by
    intro z hz a b
    have p := ren_mid h a b (g z hz a b)
    refine ⟨p.lt h.pos, lt_of_cnt (A := C.pts) ?_⟩
    have := cnt_lt b h.pivot.1; have := p.2.2; have := h.pivot.2
    rw [cnt_top h.top.2]; omega
  by_cases x1 : x < Row.low C
  · rw [ren_low h x1]
    by_cases y1 : y < Row.low C
    · rwa [ren_low h y1]
    by_cases y2 : Row.pivot C ≤ y
    · rw [ren_high h y2]; omega
    · have := (mid y hy (by omega) (by omega)).1; omega
  by_cases x2 : Row.pivot C ≤ x
  · rw [ren_high h x2, ren_high h (by omega)]; omega
  by_cases y2 : Row.pivot C ≤ y
  · have := (mid x hx (by omega) (by omega)).2
    rw [ren_high h y2]; omega
  have p := ren_mid h (by omega) (by omega) (g x hx (by omega) (by omega))
  have q := ren_mid h (by omega) (by omega) (g y hy (by omega) (by omega))
  refine lt_of_cnt (A := C.pts) ?_
  have := cnt_lt l q.1; have := p.2.2; have := q.2.2; omega
end

/-! ### The bare copy, cut to its first k new rows -/

/-- X without its last row, and then the copies of the first k rows from the pivot on -/
def bareCopy (X : Diagram) (k : ℕ) : Diagram := X.dropLast ++ ((X.drop (Row.pivot (last X) - 1)).map (transfer X (last X))).take k

section
variable {X : Diagram} {k : ℕ}

theorem bare_old {v : ℕ} (a : 0 < v) (b : v < X.length) : row (bareCopy X k) v = row X v := by
  rw [bareCopy, row_append_left a (by simp; omega)]
  unfold row
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast]

theorem bare_new (h : 0 < X.length) (p0 : 0 < Row.pivot (last X)) {i : ℕ} (ik : i < k) (l : Row.pivot (last X) + i ≤ X.length) :
    row (bareCopy X k) (X.length + i) = transfer X (last X) (row X (Row.pivot (last X) + i)) := by
  have e : X.length + i = X.dropLast.length + 1 + i := by simp; omega
  rw [bareCopy, e, row_append_right]
  unfold row
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
  simp only [List.getElem_take, List.getElem_map, List.getElem_drop]
  congr 2; omega

theorem bare_length (l : k + Row.pivot (last X) ≤ X.length + 1) (p0 : 0 < Row.pivot (last X)) :
    (bareCopy X k).length = X.length - 1 + k := by
  simp [bareCopy]; omega
end

theorem moved_transfer (X : Diagram) (C r : DRow) : Moved (Row.ren C X.length) r (transfer X C r) := ⟨rfl, rfl⟩

/-- a mark whose own row has its source as pivot survives, if it is not below the pivot of C -/
theorem survives_short {X : Diagram} {C r : DRow} {b : ℕ} (s : Row.source r b < b) (p : Row.pivot (row X b) ≤ Row.source r b)
    (l : Row.pivot C ≤ b) : survives X C r b = true := by
  have : trace X r b = [b] := by
    obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
    unfold trace
    rw [chase, if_neg (by omega)]
    cases n with
    | zero => rfl
    | succ n => rw [chase, if_pos p]
  unfold survives
  rw [this]
  have : List.find? (fun x => decide (x < Row.pivot C)) [b] = none := by simp; omega
  rw [this]

/-- T is covered by X, but of its last row only the first point and the pairs -/
structure PreCov (φ : ℕ → ℕ) (T X : Diagram) : Prop where
  mono : StrictMono φ
  zero : φ 0 = 0
  one : φ 1 = 1
  rows : ∀ v, 0 < v → v < T.length → RowOK φ T X v
  first : ∀ m, First (row T T.length) m → First (row X (φ T.length)) (φ m)
  pair : ∀ x y, Pair (row T T.length) x y → Pair (row X (φ T.length)) (φ x) (φ y)

/-- **Lemma 4.** -/
theorem cover_bare {φ : ℕ → ℕ} {T X : Diagram} (cov : PreCov φ T X) (T0 : 0 < T.length) (hN : φ T.length = X.length)
    (shT : ∀ v, 0 < v → v ≤ T.length → Form (row T v) v) (shX : ∀ v, 0 < v → v ≤ X.length → Form (row X v) v)
    (p0 : 0 < Row.pivot (last T))
    (gT : ∀ v, Row.pivot (last T) ≤ v → v < Row.lim (last T) → Good (last T) (row T v).pts)
    (gX : ∀ v, Row.pivot (last X) ≤ v → v ≤ X.length → Good (last X) (row X v).pts) :
    ∃ φ', Cov φ' (bareCopy T (Row.lim (last T) - Row.pivot (last T))) (bareCopy X (X.length - Row.pivot (last X))) ∧
      (∀ x ≤ T.length, φ' x = φ x) ∧
      (∀ y, Row.pivot (last T) ≤ y → φ' (y + (T.length - Row.pivot (last T))) = φ y + (X.length - Row.pivot (last X))) := by
  have X0 : 0 < X.length := by
    rw [← hN]; exact lt_of_le_of_lt (Nat.zero_le _) (cov.mono T0)
  set n := T.length with hn
  set N := X.length with hNN
  have sC : Form (last T) n := shT n T0 le_rfl
  have sC' : Form (last X) N := shX N X0 le_rfl
  have lX0 : row X (φ n) = last X := by rw [hN]; rfl
  have Rp : ∀ x y, Pair (last T) x y → Pair (last X) (φ x) (φ y) := fun x y p => by
    rw [← lX0]; exact cov.pair x y p
  have Rf : ∀ m, First (last T) m → First (last X) (φ m) := fun m p => by
    rw [← lX0]; exact cov.first m p
  set a := Row.pivot (last T) with ha
  set b := Row.lim (last T) with hb
  have ab : a < b := sC.pivot_lim
  have bn : b ≤ n := sC.top.2 _ sC.lim.1
  have ea : Row.pivot (last X) = φ a := by
    have q := Rp _ _ sC.pivot_pair
    rw [hN] at q
    refine nth_eq q.1 ?_
    have := q.2.2; rwa [cnt_top sC'.top.2, Nat.zero_add] at this
  have el : Row.low (last X) = φ (Row.low (last T)) := (Form.low sC').uniq (Rf _ (Form.low sC))
  have aN : φ a < N := by rw [← hN]; exact cov.mono (by omega)
  rw [ea] at gX ⊢
  have pa : 0 < φ a := lt_of_le_of_lt (Nat.zero_le _) (cov.mono p0)
  -- the new map
  let φ' : ℕ → ℕ := fun x => if x ≤ n then φ x else φ (x - (n - a)) + (N - φ a)
  have o1 : ∀ x ≤ n, φ' x = φ x := fun x h => if_pos h
  have o2 : ∀ y, a ≤ y → φ' (y + (n - a)) = φ y + (N - φ a) := by
    intro y hy
    rcases Nat.eq_or_lt_of_le hy with e | l
    · subst e; rw [o1 _ (by omega), show a + (n - a) = n by omega, hN]; omega
    · simp only [φ']; rw [if_neg (by omega)]; congr 2; omega
  have mono : StrictMono φ' := by
    refine strictMono_nat_of_lt_succ fun x => ?_
    by_cases h : x + 1 ≤ n
    · rw [o1 _ h, o1 _ (by omega)]; exact cov.mono (Nat.lt_succ_self x)
    · have := o2 (x - (n - a)) (by omega); rw [show x - (n - a) + (n - a) = x by omega] at this
      have h2 := o2 (x + 1 - (n - a)) (by omega); rw [show x + 1 - (n - a) + (n - a) = x + 1 by omega] at h2
      rw [this, h2]; have := cov.mono (show x - (n - a) < x + 1 - (n - a) by omega); omega
  -- the two renamings fit together
  have comm : ∀ v, a ≤ v → v < b → ∀ x ∈ (row T v).pts,
      φ' (Row.ren (last T) n x) = Row.ren (last X) N (φ x) := by
    intro v av vb x hx
    by_cases x1 : x < Row.low (last T)
    · rw [ren_low sC x1, ren_low sC' (by rw [el]; exact cov.mono x1), o1]
      have := (Form.low sC).2 _ sC.pivot.1; omega
    by_cases x2 : a ≤ x
    · rw [ren_high sC x2, ren_high sC' (by rw [ea]; exact cov.mono.monotone x2), ea]; exact o2 x x2
    · have g := gT v av vb x hx (by omega) (by omega)
      have p := ren_mid sC (by omega) (by omega) g
      have q := Rp _ _ p
      have c1 : Row.low (last X) ≤ φ x := by rw [el]; exact cov.mono.monotone (by omega)
      have c2 : φ x < Row.pivot (last X) := by rw [ea]; exact cov.mono (by omega)
      have r := ren_mid sC' c1 c2 ⟨q.1, by have := q.2.2; omega⟩
      rw [o1 _ (sC.top.2 _ p.2.1)]
      exact cnt_inj q.2.1 r.2.1 (by have := q.2.2; have := r.2.2; omega)
  have lT : (bareCopy T (b - a)).length = n - 1 + (b - a) := bare_length (by omega) p0
  have lX : (bareCopy X (N - φ a)).length = N - 1 + (N - φ a) := by
    rw [bare_length (by rw [ea]; omega) (by rw [ea]; exact pa)]
  refine ⟨φ', ⟨mono, by rw [o1 0 (by omega), cov.zero], by rw [o1 1 (by omega), cov.one], ?_, ?_⟩, o1, o2⟩
  · rw [lT, lX, show n - 1 + (b - a) + 1 = b + (n - a) by omega, o2 b ab.le]
    have := cov.mono.monotone bn; omega
  intro v v0 vl
  rw [lT] at vl
  by_cases vn : v < n
  · refine (cov.rows v v0 vn).congr (shT v v0 vn.le) (fun x hx => o1 x (by omega)) (bare_old v0 vn)
      (cov.mono (Nat.lt_succ_self v)) fun w w1 w2 => ?_
    have : 0 < φ v := lt_of_le_of_lt (Nat.zero_le _) (cov.mono v0)
    refine bare_old (by omega) ?_
    have := cov.mono.monotone (show v + 1 ≤ n from vn); omega
  -- a copied row
  set i := v - n with hi
  set y := a + i with hy
  have ev : v = n + i := by omega
  have ev' : v = y + (n - a) := by omega
  have yb : y < b := by omega
  have sy := shT y (by omega) (by omega)
  have Ry := cov.rows y (by omega) (by omega)
  have rT : row (bareCopy T (b - a)) v = transfer T (last T) (row T y) := by
    rw [ev]; exact bare_new T0 p0 (by omega) (by omega)
  have rX : ∀ w, φ a ≤ w → w < N → row (bareCopy X (N - φ a)) (w + (N - φ a)) = transfer X (last X) (row X w) := by
    intro w h1 h2
    have := bare_new (X := X) (k := N - φ a) X0 (by rw [ea]; exact pa) (i := w - φ a) (by omega) (by rw [ea]; omega)
    rw [ea, show φ a + (w - φ a) = w by omega] at this
    rw [← this]; congr 1; omega
  have mT := moved_transfer T (last T) (row T y)
  have monT := ren_mono sC (gT y (by omega) yb)
  have monX : ∀ w, φ a ≤ w → w ≤ N → StrictMonoOn (Row.ren (last X) N) (row X w).pts := fun w h1 h2 => ren_mono sC' (gX w h1 h2)
  have ay : φ a ≤ φ y := cov.mono.monotone (by omega)
  have yN : φ (y + 1) ≤ N := by rw [← hN]; exact cov.mono.monotone (by omega)
  have yN' : φ y < N := lt_of_lt_of_le (cov.mono (Nat.lt_succ_self y)) yN
  have mX := fun w => moved_transfer X (last X) (row X w)
  have cm := comm y (by omega) yb
  have hv : φ' v = φ y + (N - φ a) := by rw [ev']; exact o2 y (by omega)
  have hv1 : φ' (v + 1) = φ (y + 1) + (N - φ a) := by
    rw [show v + 1 = (y + 1) + (n - a) by omega]; exact o2 _ (by omega)
  refine ⟨fun m hm => ?_, fun x z q => ?_, fun md m hm => ?_⟩
  · rw [rT] at hm
    obtain ⟨m0, h0⟩ := exists_first sy.top.1
    rw [hv, rX _ ay yN', hm.uniq (mT.first monT h0), cm _ h0.1]
    exact (mX _).first (monX _ ay yN'.le) (Ry.first _ h0)
  · rw [rT] at q
    obtain ⟨x', z', rfl, rfl, q'⟩ := mT.pair_inv monT q
    rw [hv, rX _ ay yN', cm _ q'.1, cm _ q'.2.1]
    exact (mX _).pair (monX _ ay yN'.le) (Ry.pair _ _ q')
  · rw [rT] at md hm
    obtain ⟨m0, h0⟩ := exists_first sy.top.1
    obtain ⟨S, L⟩ := Ry.lad ((mT.med monT).mp md) m0 h0
    have inS : ∀ R ∈ S, φ a ≤ R ∧ R < N := fun R hR => by have := L.bd R hR; omega
    have shR : ∀ R ∈ S, Form (row X R) R := fun R hR => shX R (by have := inS R hR; omega) (inS R hR).2.le
    have hf : ∀ R ∈ S, Row.ren (last X) N R = R + (N - φ a) := fun R hR => by
      rw [ren_high sC' (by rw [ea]; exact (inS R hR).1), ea]
    have mR : ∀ R ∈ S, StrictMonoOn (Row.ren (last X) N) (row X R).pts := fun R hR => monX R (inS R hR).1 (inS R hR).2.le
    refine ⟨S.image (· + (N - φ a)), ?_⟩
    rw [rT, hm.uniq (mT.first monT h0), mT.pivot monT sy, mT.lim monT sy, cm _ h0.1, cm _ sy.pivot.1, cm _ sy.lim.1, hv, hv1]
    refine ⟨mem_image_of_mem _ L.lo_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro R' hR'; obtain ⟨R, hR, rfl⟩ := mem_image.mp hR'
      have := L.bd R hR; (try simp only); omega
    · intro R' hR'; obtain ⟨R, hR, rfl⟩ := mem_image.mp hR'
      (try simp only); rw [rX R (inS R hR).1 (inS R hR).2]
      exact (mX R).first (mR R hR) (L.first R hR)
    · intro R' hR' x z q; obtain ⟨R, hR, rfl⟩ := mem_image.mp hR'
      (try simp only); rw [rX R (inS R hR).1 (inS R hR).2]
      obtain ⟨x1, z1, q, l, rfl, rfl⟩ := q
      rw [rT] at q
      obtain ⟨x', z', rfl, rfl, q'⟩ := mT.pair_inv monT q
      rw [cm _ q'.1, cm _ q'.2.1]
      refine (mX R).pair (mR R hR) (L.old R hR _ _ ⟨x', z', q', ?_, rfl, rfl⟩)
      have ty : Row.ren (last T) n y = v := by rw [ren_high sC (by omega)]; exact ev'.symm
      change Row.ren (last T) n z' < v at l
      rw [← ty] at l
      exact (monT.lt_iff_lt q'.2.1 sy.top.1).mp l
    · intro G' hG' R' hR' l
      obtain ⟨G, hG, rfl⟩ := mem_image.mp hG'; obtain ⟨R, hR, rfl⟩ := mem_image.mp hR'
      (try simp only at l ⊢)
      rw [rX R (inS R hR).1 (inS R hR).2, rX G (inS G hG).1 (inS G hG).2, (mX G).pivot (mR G hG) (shR G hG), ← hf G hG]
      exact (mX R).pair (mR R hR) (L.own G hG R hR (by omega))
    · intro G' hG' R' hR' l
      obtain ⟨G, hG, rfl⟩ := mem_image.mp hG'; obtain ⟨R, hR, rfl⟩ := mem_image.mp hR'
      (try simp only at l ⊢)
      rw [rX R (inS R hR).1 (inS R hR).2, ← hf G hG]
      have q := L.own G hG R hR (by omega)
      have es : Row.source (row X R) G = Row.pivot (row X G) := nth_eq q.1 q.2.2
      refine mem_image_of_mem _ (mem_filter.mpr ⟨L.star G hG R hR (by omega), survives_short ?_ ?_ ?_⟩)
      · rw [es]; exact q.lt (shR R hR).pos
      · rw [es]
      · rw [ea]; exact (inS G hG).1
    · rw [rX _ ay yN', (mX _).pivot (monX _ ay yN'.le) (shR _ L.lo_mem), L.start]
    · intro R' hR'; obtain ⟨R, hR, rfl⟩ := mem_image.mp hR'
      (try simp only); rw [rX R (inS R hR).1 (inS R hR).2]; exact L.two R hR
    · intro R' hR'; obtain ⟨R, hR, rfl⟩ := mem_image.mp hR'
      (try simp only)
      rw [rX R (inS R hR).1 (inS R hR).2, (mX R).lim (mR R hR) (shR R hR), (mX R).card (mR R hR), (mX R).2]
      rcases L.next R hR with ⟨c1, c2, c3⟩ | ⟨c1, R1, hR1, c2, c3, c4⟩
      · refine .inl ⟨by rw [c1], c2, fun Q hQ => ?_⟩
        obtain ⟨Q, hQ', rfl⟩ := mem_image.mp hQ; have := c3 Q hQ'; (try simp only); omega
      · refine .inr ⟨c1, R1 + (N - φ a), mem_image_of_mem _ hR1, by omega, fun Q hQ => ?_, ?_⟩
        · obtain ⟨Q, hQ', rfl⟩ := mem_image.mp hQ; have := c3 Q hQ'; (try simp only); omega
        · rw [rX R1 (inS R1 hR1).1 (inS R1 hR1).2, (mX R1).pivot (mR R1 hR1) (shR R1 hR1), c4]

end LogicUnity.CrossRepo.RoadIblpCopy
