import LogicUnity.CrossRepo.RoadIblpRaw

/-! Lemma 6 of `iblp-trial/HAND.md`: completing from the last row to the first (`Fd`) gives the same as
completing from the first to the last (`Gw`, `scanG nativeT`).  And the bare copy of a raw tape. -/
namespace LogicUnity.CrossRepo.RoadIblpOrder

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover RoadIblpCopy RoadIblpCall RoadIblpLimit RoadIblpRank RoadIblpD RoadIblpRaw
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy

/-! ### The bare copy -/

theorem forall2_map {α β γ : Type*} {R : α → β → Prop} {f : α → γ} {g : β → γ} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (k : ∀ a b, R a b → f a = g b) : l.map f = l'.map g := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, k _ _ a, ih]

theorem remap_ent {n : ℕ} {t s c : Raw.Row × ℕ} {X : Diagram} (T : RowAt n t) (l : X.length = n) (h : remap t s = some c) :
    ent c = transfer X (ent t) (ent s) ∧ Good (ent t) (ent s).pts := by
  unfold remap at h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold ap at hu
  split at hu
  · contradiction
  have rel := optMap_rel _ hu
  have len := rel.length_eq
  have at' : ∀ j (h : j < s.1.length), apEntry t.1 t.2 s.1[j] = some (u[j]'(by omega)) := fun j h => rel.get h (by omega)
  refine ⟨?_, ?_⟩
  · unfold transfer; rw [l]
    have e1 : (ent (u, s.2)).pts = (ent s).pts.image (Row.ren (ent t) n) := by
      ext x; rw [mem_ent, mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨_, mem_ent.mpr ⟨j, by simp only at hj; omega, rfl⟩, ((ap_ren T (at' j (by simp only at hj; omega))).1).symm⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, hj, rfl⟩ := mem_ent.mp hy
        exact ⟨j, by simp only; omega, (ap_ren T (at' j (by omega))).1⟩
    change (⟨(ent (u, s.2)).pts, s.2, ∅⟩ : DRow) = _
    rw [e1]; rfl
  · intro x hx a b
    obtain ⟨j, hj, rfl⟩ := mem_ent.mp hx
    exact (ap_ren T (at' j (by omega))).2 a b

theorem copied_dg {P C : Pat} (v : Valid P) (size : 2 < P.length) (h : copied P = some C) :
    Copyable (dg P) ∧ dg C = bareCopy (dg P) (span (dg P)) := by
  have L : P.length - 1 < P.length := by omega
  set t := P[P.length - 1] with ht
  have T : RowAt P.length t := by have := v.rows _ L; rwa [show P.length - 1 + 1 = P.length by omega] at this
  have la : last (dg P) = ent t := by
    unfold last; rw [dg_length]
    have := row_dg L; rwa [show P.length - 1 + 1 = P.length by omega] at this
  have run : copiedWith P t.1 t.2 = some C := by
    unfold copied at h
    rw [if_neg (by omega), List.getLast?_eq_getElem?, List.getElem?_eq_getElem L] at h
    exact h
  change (if t.1.length < t.2 + 2 ∨ cutLo t < 1 then none else
    (optMap (remap t) (spanRows P t)).map (P.dropLast ++ ·)) = some C at run
  split at run
  · contradiction
  next ok =>
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp run
  have rel := optMap_rel _ hE
  have ep : Row.pivot (last (dg P)) = cutLo t := by rw [la, ent_pivot T]; rfl
  have el : Row.lim (last (dg P)) = cutHi t := by rw [la, ent_lim T]; rfl
  have bd := cuts T
  have sl := span_length (P := P) (r := t) (by omega) bd.2
  refine ⟨⟨by omega, fun w a b => ?_⟩, ?_⟩
  · rw [ep] at a; rw [el] at b
    have k1 : w - cutLo t < (spanRows P t).length := by omega
    obtain ⟨hk, se⟩ := span_get (w - cutLo t) k1
    have g := rel.get k1 (by rw [← rel.length_eq]; exact k1)
    simp only [List.get_eq_getElem] at g
    rw [se] at g
    have := (remap_ent (X := dg P) T (dg_length P) g).2
    rw [la]
    have rr := row_dg hk
    rw [show cutLo t - 1 + (w - cutLo t) + 1 = w by omega] at rr
    rw [rr]; exact this
  · have m : E.map ent = (spanRows P t).map fun s => transfer (dg P) (ent t) (ent s) :=
      (forall2_map (f := fun s => transfer (dg P) (ent t) (ent s)) (g := ent) rel fun a b q => ((remap_ent T (dg_length P) q).1).symm).symm
    have es : span (dg P) = cutHi t - cutLo t := by unfold span; rw [ep, el]
    have e1 : dg (P.dropLast ++ E) = (dg P).dropLast ++ E.map ent := by simp only [dg, List.map_append, List.map_dropLast]
    unfold bareCopy
    rw [ep, la, es, e1, m]
    congr 1
    change _ = (((P.map ent).drop (cutLo t - 1)).map (transfer (dg P) (ent t))).take (cutHi t - cutLo t)
    rw [← List.map_drop, List.map_map, ← List.map_take]; rfl

/-! ### Renaming a whole diagram -/

theorem nth_image {g : ℕ → ℕ} (m : StrictMono g) (z : g 0 = 0) (A : Finset ℕ) (k : ℕ) : nth (A.image g) k = g (nth A k) := by
  rcases Nat.lt_or_ge k A.card with h | h
  · obtain ⟨x, hx, c⟩ := exists_cnt h
    rw [nth_eq hx c]; exact nth_eq (mem_image_of_mem _ hx) (by rw [cnt_image m]; exact c)
  · have e : ∀ B : Finset ℕ, B.card ≤ k → nth B k = 0 := fun B hB => by
      rcases nth_mem_or (A := B) k with ⟨a, b⟩ | e
      · have := cnt_lt_card a; omega
      · exact e
    rw [e _ (by rwa [card_image_of_injective _ m.injective]), e _ h, z]

/-- g renames the ways of X₁ to those of X₂, and is a translation from the end of X₁ on -/
structure Sim (g : ℕ → ℕ) (X₁ X₂ : Diagram) : Prop where
  mono : StrictMono g
  zero : g 0 = 0
  tail : ∀ j, g (X₁.length + 1 + j) = X₂.length + 1 + j
  dad : ∀ v, 0 < v → v ≤ X₁.length → Row.father (row X₂ (g v)) = g (Row.father (row X₁ v))
  tops : Tops X₁

theorem Sim.between {g : ℕ → ℕ} {X₁ X₂ : Diagram} (s : Sim g X₁ X₂) (stop : ℕ) : ∀ f f' x, 0 < x → x ≤ f → g x ≤ f' →
    x ≤ X₁.length → between X₂ (g stop) f' (g x) = (between X₁ stop f x).image g := by
  intro f
  induction f with
  | zero => intro f' x a b; omega
  | succ f ih =>
    intro f' x a b c d
    have gx : 0 < g x := by have := s.mono a; omega
    obtain ⟨f', rfl⟩ : ∃ e, f' = e + 1 := ⟨f' - 1, by omega⟩
    simp only [RoadIblpDiagram.between]
    rw [s.dad x a d]
    have fl := father_lt s.tops a d
    by_cases h : Row.father (row X₁ x) ≤ stop
    · rw [if_pos h, if_pos (s.mono.monotone h)]; rfl
    · rw [if_neg h, if_neg (by rw [s.mono.le_iff_le]; exact h), image_insert]
      congr 1
      exact ih f' _ (by omega) (by omega) (by have := s.mono fl; omega) (by omega)

theorem Sim.native {g : ℕ → ℕ} {X₁ X₂ : Diagram} (s : Sim g X₁ X₂) {r : DRow} (h : Shape r (X₁.length + 1)) :
    nativeT X₂ (mapR g r) = (nativeT X₁ r).image g := by
  unfold nativeT
  rw [mapR_card s.mono]
  change (if r.pts.card = 2 * r.step then _ else _) = _
  split
  swap
  · rfl
  unfold RoadIblpDiagram.native
  rw [mapR_card s.mono]
  change (if r.step = 1 ∨ 2 * r.step < r.pts.card then _ else _) = _
  split
  · rfl
  next k =>
  have p : Row.pivot (mapR g r) = g (Row.pivot r) := nth_image s.mono s.zero _ _
  have l : Row.lim (mapR g r) = g (Row.lim r) := nth_image s.mono s.zero _ _
  rw [p, l]
  have := h.lim_lt (by have := h.pos; omega)
  exact s.between _ _ _ _ (by have := h.pivot_lim; omega) le_rfl le_rfl (by omega)

theorem image_lowest {g : ℕ → ℕ} (m : StrictMono g) (T : Finset ℕ) (i : ℕ) : lowest (T.image g) i = (lowest T i).image g := by
  have pl : ∀ x, ((T.image g).filter (· < g x)).card = (T.filter (· < x)).card := fun x => by
    rw [filter_image, card_image_of_injective _ m.injective]
    congr 1; ext z; simp only [mem_filter, m.lt_iff_lt]
  ext y; simp only [lowest, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩; rw [pl] at h; exact ⟨x, ⟨hx, h⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [pl]⟩

/-- the family without marks -/
def fam (N : ℕ) (r : DRow) (T : Finset ℕ) : Diagram := strip (family N r T)

theorem fam_length (N : ℕ) (r : DRow) (T : Finset ℕ) : (fam N r T).length = T.card + 1 := by
  unfold fam strip; rw [List.length_map, length_family]

theorem strip_none {r : DRow} (h : r.marks = ∅) : (⟨r.pts, r.step, ∅⟩ : DRow) = r := by cases r; simp only at h; rw [h]

theorem mapR_member {g : ℕ → ℕ} (m : StrictMono g) (z : g 0 = 0) {N N' : ℕ} (tr : ∀ j, g (N + j) = N' + j) (r : DRow) (T : Finset ℕ) (i : ℕ) :
    (⟨(member N' (mapR g r) (T.image g) i).pts, (member N' (mapR g r) (T.image g) i).step, ∅⟩ : DRow) =
      mapR g ⟨(member N r T i).pts, (member N r T i).step, ∅⟩ := by
  have cT : (T.image g).card = T.card := card_image_of_injective _ m.injective
  have l : Row.lim (mapR g r) = g (Row.lim r) := nth_image m z _ _
  have io : Ioc N' (N' + i) = (Ioc N (N + i)).image g := by
    ext x; simp only [mem_Ioc, mem_image]
    constructor
    · rintro ⟨a, b⟩; exact ⟨N + (x - N'), by omega, by rw [tr]; omega⟩
    · rintro ⟨y, ⟨a, b⟩, rfl⟩; rw [show y = N + (y - N) by omega, tr]; omega
  simp only [member, mapR, image_empty]
  have cr : (r.pts.image g).card = r.pts.card := card_image_of_injective _ m.injective
  have l' : Row.lim ⟨r.pts.image g, r.step, r.marks.image g⟩ = g (Row.lim r) := l
  rw [cT, cr, l', image_union, image_union, image_lowest m, io]
  congr 2
  split
  · rw [image_erase m.injective]
  · rfl

theorem mapR_fam {g : ℕ → ℕ} (m : StrictMono g) (z : g 0 = 0) {N N' : ℕ} (tr : ∀ j, g (N + j) = N' + j) (r : DRow) (T : Finset ℕ) :
    fam N' (mapR g r) (T.image g) = (fam N r T).map (mapR g) := by
  unfold fam family strip
  by_cases e : T = ∅
  · subst e; simp [mapR]
  · rw [if_neg e, if_neg (by simpa using e), card_image_of_injective _ m.injective, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    exact mapR_member m z tr r T i

/-- the rows that the scan of a tape appends, without marks -/
def Gw : ℕ → Diagram → List DRow → List DRow
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | f + 1, A, r :: S =>
    fam (A.length + 1) r (nativeT A r) ++
      Gw f (A ++ fam (A.length + 1) r (nativeT A r)) (S.map (raise (A.length + 1) (nativeT A r).card))

/-- tape rows S that stand at the places from N on -/
def Rows (N : ℕ) (S : List DRow) : Prop := ∀ k < S.length, (src_ S k).marks = ∅ ∧ Fine (src_ S k) (N + k)

theorem Rows.head {N : ℕ} {r : DRow} {S : List DRow} (h : Rows N (r :: S)) : r.marks = ∅ ∧ Fine r N := h 0 (by simp)
theorem Rows.tail {N : ℕ} {r : DRow} {S : List DRow} (h : Rows N (r :: S)) : Rows (N + 1) S := fun k hk => by
  have := h (k + 1) (by simp; omega)
  rw [show N + 1 + k = N + (k + 1) by omega]; exact this

theorem Rows.raise {N u : ℕ} {S : List DRow} (h : Rows (N + 1) S) : Rows (N + u + 1) (S.map (RoadIblpDiagram.raise N u)) := fun k hk => by
  rw [List.length_map] at hk
  have gm : StrictMono (fun v => if N < v then v + u else v) := by
    intro a b l; simp only; split <;> split <;> omega
  have rg : src_ (S.map (RoadIblpDiagram.raise N u)) k = mapR (fun v => if N < v then v + u else v) (src_ S k) := by
    unfold src_
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk, List.getElem_map]; rfl
  obtain ⟨a, b⟩ := h k hk
  rw [rg]
  refine ⟨by change (src_ S k).marks.image _ = ∅; rw [a]; rfl, ?_⟩
  have := mapR_fine gm b
  rw [if_pos (by omega)] at this
  rwa [show N + u + 1 + k = N + 1 + k + u by omega]

theorem row_fam {X : Diagram} {r : DRow} {T : Finset ℕ} {j : ℕ} (h : j ≤ T.card) :
    row (X ++ fam (X.length + 1) r T) (X.length + 1 + j) =
      ⟨(member (X.length + 1) r T j).pts, (member (X.length + 1) r T j).step, ∅⟩ := by
  have := row_family (X := X) (s := r) h
  rw [row_append_right] at this ⊢
  unfold fam strip
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, length_family]; omega), List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by rw [length_family]; omega)] at this
  rw [this]

theorem tape_grow {A : Diagram} (tA : Tape A) {r : DRow} (h : Fine r (A.length + 1)) :
    Tape (A ++ fam (A.length + 1) r (nativeT A r)) := by
  have t : Tops A := fun v a b => (tA.fine v a b).shape.top
  have key : ∀ v, 0 < v → v ≤ (A ++ fam (A.length + 1) r (nativeT A r)).length →
      Fine (row (A ++ fam (A.length + 1) r (nativeT A r)) v) v ∧ (row (A ++ fam (A.length + 1) r (nativeT A r)) v).marks = ∅ := by
    intro v a b
    rw [List.length_append, fam_length] at b
    by_cases o : v ≤ A.length
    · rw [row_append_left a o]; exact ⟨tA.fine v a o, tA.marks v⟩
    · have f := family_fine t h (v - (A.length + 1)) (by omega)
      have e := row_fam (X := A) (r := r) (T := nativeT A r) (j := v - (A.length + 1)) (by omega)
      rw [show A.length + 1 + (v - (A.length + 1)) = v by omega] at e f
      rw [e]
      exact ⟨⟨⟨f.shape.top, f.shape.pos, f.shape.len, f.shape.kind⟩, f.plump⟩, rfl⟩
  exact ⟨fun v a b => (key v a b).1, marks_fine fun v a b => (key v a b).2⟩

/-- completing commutes with renaming -/
theorem Gw_sim : ∀ (n : ℕ) (S : List DRow), S.length = n → ∀ {g : ℕ → ℕ} {X₁ X₂ : Diagram}, Sim g X₁ X₂ → Tape X₁ → Rows (X₁.length + 1) S →
    Gw n X₂ (S.map (mapR g)) = (Gw n X₁ S).map (mapR g) := by
  intro n
  induction n with
  | zero => intro S _ g X₁ X₂ _ _ _; rfl
  | succ n ih =>
    intro S hS g X₁ X₂ s t hR
    obtain _ | ⟨r, S⟩ := S
    · rfl
    have h1 := hR.head
    have nt := s.native h1.2.shape
    have cT : ((nativeT X₁ r).image g).card = (nativeT X₁ r).card := card_image_of_injective _ s.mono.injective
    simp only [Gw, List.map_cons, List.map_append]
    rw [nt, cT, mapR_fam s.mono s.zero s.tail]
    congr 1
    set T := nativeT X₁ r with hT
    have rr : (S.map (mapR g)).map (raise (X₂.length + 1) T.card) = (S.map (raise (X₁.length + 1) T.card)).map (mapR g) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp, raise_eq, mapR_mapR]
      congr 1; funext v
      have h0 := s.tail 0
      simp only [Nat.add_zero] at h0
      simp only [Function.comp]
      by_cases l : X₁.length + 1 < v
      · rw [if_pos l, if_pos (by rw [← h0]; exact s.mono l)]
        have a := s.tail (v - (X₁.length + 1)); have b := s.tail (v - (X₁.length + 1) + T.card)
        rw [show X₁.length + 1 + (v - (X₁.length + 1)) = v by omega] at a
        rw [show X₁.length + 1 + (v - (X₁.length + 1) + T.card) = v + T.card by omega] at b
        omega
      · rw [if_neg l, if_neg (by rw [← h0]; intro k; exact l (s.mono.lt_iff_lt.mp k))]
    rw [rr]
    have t' := tape_grow t h1.2
    rw [← hT] at t'
    refine ih _ (by simpa using hS) ⟨s.mono, s.zero, fun j => ?_, fun v a b => ?_, fun v a b => (t'.fine v a b).shape.top⟩ t' ?_
    · rw [List.length_append, List.length_append, List.length_map, fam_length]
      have := s.tail (T.card + 1 + j)
      rw [show X₁.length + (T.card + 1) + 1 + j = X₁.length + 1 + (T.card + 1 + j) by omega, this]; omega
    · rw [List.length_append, fam_length] at b
      by_cases o : v ≤ X₁.length
      · have gv : 0 < g v := by have := s.mono a; omega
        have gl : g v ≤ X₂.length := by have := s.mono (show v < X₁.length + 1 by omega); have := s.tail 0; simp only [Nat.add_zero] at this; omega
        rw [row_append_left a o, row_append_left gv gl]; exact s.dad v a o
      · have e1 := s.tail (v - (X₁.length + 1))
        rw [show X₁.length + 1 + (v - (X₁.length + 1)) = v by omega] at e1
        have e2 := row_append_right (X := X₁) (Y := fam (X₁.length + 1) r T) (v - (X₁.length + 1))
        rw [show X₁.length + 1 + (v - (X₁.length + 1)) = v by omega] at e2
        rw [e1, row_append_right, e2, List.getD_eq_getElem _ _ (by rw [List.length_map, fam_length]; omega),
          List.getD_eq_getElem _ _ (by rw [fam_length]; omega), List.getElem_map]
        exact nth_image s.mono s.zero _ _
    · rw [List.length_append, fam_length]
      rw [show X₁.length + (T.card + 1) + 1 = X₁.length + 1 + T.card + 1 by omega]
      exact Rows.raise hR.tail

/-- complete the row at place v in a finished tape -/
def fill (X : Diagram) (v : ℕ) : Diagram :=
  X.take (v - 1) ++ fam v (row X v) (nativeT X (row X v)) ++ (X.drop v).map (raise v (nativeT X (row X v)).card)

/-- the last row first -/
def Fd : List DRow → Diagram → Diagram
  | [], A => A
  | r :: S, A => fill (Fd S (A ++ [r])) (A.length + 1)

theorem tape_snoc {A : Diagram} (tA : Tape A) {r : DRow} (m : r.marks = ∅) (h : Fine r (A.length + 1)) : Tape (A ++ [r]) := by
  have key : ∀ v, 0 < v → v ≤ (A ++ [r]).length → Fine (row (A ++ [r]) v) v ∧ (row (A ++ [r]) v).marks = ∅ := by
    intro v a b
    by_cases o : v ≤ A.length
    · rw [row_append_left a o]; exact ⟨tA.fine v a o, tA.marks v⟩
    · have e : v = A.length + 1 + 0 := by simp at b; omega
      subst e; rw [row_append_right]; exact ⟨h, m⟩
  exact ⟨fun v a b => (key v a b).1, marks_fine fun v a b => (key v a b).2⟩

/-- **Lemma 6.** -/
theorem Fd_eq : ∀ (S : List DRow) (A : Diagram), A ≠ [] → Tape A → Rows (A.length + 1) S → Fd S A = A ++ Gw S.length A S := by
  intro S
  induction S with
  | nil => intro A _ _ _; simp [Fd, Gw]
  | cons r S ih =>
    intro A ne tA hR
    obtain ⟨m, f⟩ := hR.head
    have tA1 := tape_snoc tA m f
    have h1 := ih (A ++ [r]) (by simp) tA1 (by rw [List.length_append]; exact hR.tail)
    simp only [Fd, List.length_cons, Gw]
    rw [h1]
    set W := Gw S.length (A ++ [r]) S with hW
    set T := nativeT A r with hT
    have rowN : row (A ++ [r] ++ W) (A.length + 1) = r := by
      rw [row_append_left (by omega) (by simp)]
      exact row_append_right (X := A) (Y := [r]) 0
    have nt : nativeT (A ++ [r] ++ W) r = T :=
      steady_nativeT (by rw [List.append_assoc]; exact List.prefix_append _ _) ne (fun v a b => (tA.fine v a b).shape.top) f.shape.top f.shape.pos
    unfold fill
    rw [rowN, nt]
    have d1 : (A ++ [r] ++ W).take (A.length + 1 - 1) = A := by simp
    have d2 : (A ++ [r] ++ W).drop (A.length + 1) = W := by
      rw [show A.length + 1 = (A ++ [r]).length by simp]; simp
    rw [d1, d2, ← List.append_assoc]
    congr 1
    -- the later rows
    have s : Sim (fun v => if A.length + 1 < v then v + T.card else v) (A ++ [r]) (A ++ fam (A.length + 1) r T) := by
      refine ⟨?_, by rw [if_neg (by omega)], fun j => ?_, fun v a b => ?_, fun v a b => (tA1.fine v a b).shape.top⟩
      · intro a b l; simp only; split <;> split <;> omega
      · rw [List.length_append, List.length_append, fam_length, if_pos (by simp; omega)]; simp; omega
      · rw [if_neg (by simp at b; omega)]
        have fl := father_lt (fun v a b => (tA1.fine v a b).shape.top) a b
        rw [if_neg (by simp at b; omega)]
        by_cases o : v ≤ A.length
        · rw [row_append_left a o, row_append_left a o]
        · have e : v = A.length + 1 + 0 := by simp at b; omega
          rw [e, row_fam (Nat.zero_le _), row_append_right]
          change Row.father (member (A.length + 1) r T 0) = Row.father r
          by_cases z : T = ∅
          · rw [z, member_empty]
          have med : r.pts.card = 2 * r.step := by by_contra k; exact z (if_neg k)
          have two : 2 ≤ r.step := by
            by_contra k
            have one : r.step = 1 := by have := f.shape.pos; omega
            exact z ((if_pos med).trans (if_pos (.inl one)))
          have mem := mem_native (X := A) (fun v a b => (tA.fine v a b).shape.top) f.shape two le_rfl
          have en : T = native A r := if_pos med
          refine Ripe.father_zero (N := A.length + 1) ⟨f.shape.top, two, by omega, fun x hx => ?_⟩ (by rwa [Ne, card_eq_zero])
          rw [en] at hx; exact ((mem x).mp hx).2.1
    exact (Gw_sim S.length S rfl s tA1 (by rw [List.length_append]; exact hR.tail)).symm

end LogicUnity.CrossRepo.RoadIblpOrder
