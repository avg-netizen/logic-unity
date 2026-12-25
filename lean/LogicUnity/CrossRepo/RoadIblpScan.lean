import LogicUnity.CrossRepo.RoadIblpLadder

/-! What the completion of a whole diagram does: the scan written as one statement on places (`Done`). -/
namespace LogicUnity.CrossRepo.RoadIblpScan

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative

/-- rename a row -/
def mapR (f : ℕ → ℕ) (r : DRow) : DRow := ⟨r.pts.image f, r.step, r.marks.image f⟩

theorem mapR_mapR (f g : ℕ → ℕ) (r : DRow) : mapR f (mapR g r) = mapR (f ∘ g) r := by
  simp [mapR, image_image]

theorem mapR_id {f : ℕ → ℕ} {r : DRow} (h : ∀ x ∈ r.pts, f x = x) (k : ∀ x ∈ r.marks, f x = x) :
    mapR f r = r := by
  have a : r.pts.image f = r.pts := by rw [image_congr (g := id) (fun x hx => h x hx), image_id]
  have b : r.marks.image f = r.marks := by rw [image_congr (g := id) (fun x hx => k x hx), image_id]
  simp [mapR, a, b]

/-- a row at place N, before its completion by marks, during the scan -/
structure StageOK (X : Diagram) (book : List (Finset ℕ)) (r : DRow) : Prop where
  top : X.length + 1 ∈ r.pts ∧ ∀ x ∈ r.pts, x ≤ X.length + 1
  low : r.marks ⊆ r.pts
  pos : 0 < r.step
  fits : r.marks = ∅ ∨ Fits r (recordOf X book r)

/-- the scan with any native completion; `native` for diagrams, `nativeT` for tapes -/
def scanG (nat : Diagram → DRow → Finset ℕ) : ℕ → Diagram → List (Finset ℕ) → List DRow → Diagram
  | 0, X, _, _ => X
  | _ + 1, X, _, [] => X
  | f + 1, X, book, r :: rest =>
    let s := markC r (recordOf X book r)
    let N := X.length + 1
    let T := nat X s
    scanG nat f (X ++ family N s T) (book ++ (T :: List.replicate T.card ∅)) (rest.map (raise N T.card))

theorem scan_eq : ∀ f X book src, scan f X book src = scanG native f X book src := by
  intro f
  induction f with
  | zero => exact fun _ _ _ => rfl
  | succ f ih =>
    intro X book src
    cases src with
    | nil => rfl
    | cons r rest => exact ih _ _ _

/-- the native completion of tapes: only rows with exactly 2 * step points -/
def nativeT (X : Diagram) (r : DRow) : Finset ℕ := if r.pts.card = 2 * r.step then native X r else ∅

/-- what the scan needs of a native completion: it does not look at later rows -/
def Steady (nat : Diagram → DRow → Finset ℕ) : Prop :=
  ∀ ⦃X Z : Diagram⦄, X <+: Z → X ≠ [] → Tops X → ∀ ⦃s : DRow⦄,
    (X.length + 1 ∈ s.pts ∧ ∀ x ∈ s.pts, x ≤ X.length + 1) → 0 < s.step → nat Z s = nat X s

/-- P at every stage of the scan -/
def Stages (nat : Diagram → DRow → Finset ℕ) (P : Diagram → List (Finset ℕ) → DRow → Prop) :
    ℕ → Diagram → List (Finset ℕ) → List DRow → Prop
  | 0, _, _, _ => True
  | _ + 1, _, _, [] => True
  | f + 1, X, book, r :: rest =>
    P X book r ∧
    let s := markC r (recordOf X book r)
    let N := X.length + 1
    let T := nat X s
    Stages nat P f (X ++ family N s T) (book ++ (T :: List.replicate T.card ∅)) (rest.map (raise N T.card))

theorem markC_none {r : DRow} (h : r.marks = ∅) (recs) : markC r recs = r := by
  cases r; simp only at h; subst h; simp [markC]

theorem StageOK.s_top {X book r} (h : StageOK X book r) :
    X.length + 1 ∈ (markC r (recordOf X book r)).pts ∧
      ∀ x ∈ (markC r (recordOf X book r)).pts, x ≤ X.length + 1 := by
  rcases h.fits with e | f
  · rw [markC_none e]; exact h.top
  · exact markC_top f h.top

theorem member_empty (N : ℕ) (s : DRow) : member N s ∅ 0 = s := by
  cases s; simp [member, lowest]

theorem row_family {X : Diagram} {s : DRow} {T : Finset ℕ} {j : ℕ} (h : j ≤ T.card) :
    row (X ++ family (X.length + 1) s T) (X.length + 1 + j) = member (X.length + 1) s T j := by
  rw [row_append_right]
  by_cases e : T = ∅
  · subst e
    have : j = 0 := by simpa using h
    subst this; simp [family, member_empty]
  · rw [family, if_neg e, List.getD_eq_getElem _ _ (by simp; omega)]; simp

theorem length_family (N : ℕ) (s : DRow) (T : Finset ℕ) : (family N s T).length = T.card + 1 := by
  unfold family; split
  · next h => simp [h]
  · simp

theorem row_prefix {X Z : Diagram} (h : X <+: Z) {v : ℕ} (ne : X ≠ []) (b : v ≤ X.length) :
    row Z v = row X v := by
  obtain ⟨Y, rfl⟩ := h
  have := List.length_pos_iff.mpr ne
  unfold row; rw [List.getD_append _ _ _ _ (by omega)]

theorem between_congr {X Z : Diagram} (h : X <+: Z) (ne : X ≠ []) (t : Tops X) (stop : ℕ) :
    ∀ f x, x ≤ X.length → between Z stop f x = between X stop f x := by
  intro f
  induction f with
  | zero => exact fun _ _ => rfl
  | succ f ih =>
    intro x hx
    simp only [between]
    rw [row_prefix h ne hx]
    split
    · rfl
    next k =>
      have xp : 0 < x := by
        by_contra b
        have x0 : x = 0 := by omega
        subst x0
        have e : row X 0 = row X 1 := rfl
        have := father_lt t (v := 1) (by omega) (List.length_pos_iff.mpr ne)
        rw [e] at k; omega
      rw [ih _ ((father_lt t xp hx).le.trans hx)]

theorem native_congr {X Z : Diagram} (h : X <+: Z) (ne : X ≠ []) (t : Tops X) {s : DRow}
    (top : X.length + 1 ∈ s.pts ∧ ∀ x ∈ s.pts, x ≤ X.length + 1) (pos : 0 < s.step) : native Z s = native X s := by
  unfold native
  split
  · rfl
  next k =>
    refine between_congr h ne t _ _ _ ?_
    rcases nth_mem_or (A := s.pts) (s.step - 1) with ⟨m, c⟩ | e
    · have := top.2 _ m
      have : nth s.pts (s.step - 1) ≠ X.length + 1 := by
        intro e; rw [e, cnt_top top.2] at c; omega
      unfold Row.lim; omega
    · unfold Row.lim; omega

/-- The result Z of completing the rows `src`, which stand behind X.  Place v of the bare diagram becomes ψ v,
row k gets the points T k natively, and its marks have the records rec k. -/
structure Done (nat : Diagram → DRow → Finset ℕ) (X : Diagram) (src : List DRow) (Z : Diagram) (ψ : ℕ → ℕ) (T : ℕ → Finset ℕ)
    (rec : ℕ → ℕ → Finset ℕ) : Prop where
  pre : X <+: Z
  fix : ∀ v ≤ X.length + 1, ψ v = v
  succ : ∀ k < src.length, ψ (X.length + 1 + k + 1) = ψ (X.length + 1 + k) + (T k).card + 1
  len : Z.length + 1 = ψ (X.length + 1 + src.length)
  mono : StrictMono ψ
  rows : ∀ k < src.length, ∀ j ≤ (T k).card, row Z (ψ (X.length + 1 + k) + j) =
    member (ψ (X.length + 1 + k)) (markC (mapR ψ (src.getD k ⟨∅, 0, ∅⟩)) (rec k)) (T k) j
  nat : ∀ k < src.length, T k = nat Z (markC (mapR ψ (src.getD k ⟨∅, 0, ∅⟩)) (rec k))
  fits : ∀ k < src.length, (mapR ψ (src.getD k ⟨∅, 0, ∅⟩)).marks = ∅ ∨ Fits (mapR ψ (src.getD k ⟨∅, 0, ∅⟩)) (rec k)
  own : ∀ k < src.length, ∀ i < k, Row.source (mapR ψ (src.getD k ⟨∅, 0, ∅⟩)) (ψ (X.length + 1 + i)) < ψ (X.length + 1 + i) →
    Row.pivot (row Z (ψ (X.length + 1 + i))) ≤ Row.source (mapR ψ (src.getD k ⟨∅, 0, ∅⟩)) (ψ (X.length + 1 + i)) →
    rec k (ψ (X.length + 1 + i)) = T i

theorem trace_self {X : Diagram} {r : DRow} {b : ℕ} (l : Row.source r b < b)
    (h : Row.pivot (row X b) ≤ Row.source r b) : (trace X r b).getLastD 0 = b := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  unfold trace
  rw [chase, if_neg (by omega)]
  have : chase X (Row.source r (n + 1)) n (Row.pivot (row X (n + 1))) = [] := by
    cases n with
    | zero => rfl
    | succ n => rw [chase, if_pos h]
  rw [this]; rfl

theorem Tops.prefix {X Z : Diagram} (t : Tops Z) (h : X <+: Z) : Tops X := by
  intro v a b
  obtain ⟨Y, rfl⟩ := h
  have := t v a (by simp; omega)
  rwa [row_append_left a b] at this

theorem steady_native : Steady native := fun _ _ h ne t _ top pos => native_congr h ne t top pos

theorem steady_nativeT : Steady nativeT := fun _ _ h ne t _ top pos => by
  unfold nativeT; split
  · exact native_congr h ne t top pos
  · rfl

variable {nat : Diagram → DRow → Finset ℕ}

/-- records of already finished rows, more general than `Done.own`: what the scan really reads -/
theorem scan_prefix : ∀ (f : ℕ) X book src, X <+: scanG nat f X book src := by
  intro f
  induction f with
  | zero => exact fun X _ _ => List.prefix_refl _
  | succ f ih =>
    intro X book src
    cases src with
    | nil => exact List.prefix_refl _
    | cons r rest => exact (List.prefix_append _ _).trans (ih _ _ _)

theorem raise_eq (N a : ℕ) : raise N a = mapR (fun v => if N < v then v + a else v) := rfl

/-- the k-th source row -/
abbrev src_ (src : List DRow) (k : ℕ) : DRow := src.getD k ⟨∅, 0, ∅⟩

theorem scan_done (std : Steady nat) : ∀ (n : ℕ) (src : List DRow), src.length = n → ∀ (X : Diagram) (book : List (Finset ℕ)),
    X ≠ [] → book.length = X.length →
    (∀ k < n, ∀ x ∈ (src_ src k).pts, x ≤ X.length + 1 + k) →
    (∀ k < n, (src_ src k).marks ⊆ (src_ src k).pts) →
    Tops (scanG nat n X book src) → Stages nat StageOK n X book src →
    ∃ ψ T rec, Done nat X src (scanG nat n X book src) ψ T rec ∧
      ∀ k < n, ∀ b, b ≤ X.length → 0 < b →
        Row.source (mapR ψ (src_ src k)) b < b →
        Row.pivot (row X b) ≤ Row.source (mapR ψ (src_ src k)) b → rec k b = book.getD (b - 1) ∅ := by
  intro n
  induction n with
  | zero =>
    intro src hn X book ne _ _ _ _ _
    refine ⟨id, fun _ => ∅, fun _ _ => ∅, ?_, ?_⟩
    · refine ⟨List.prefix_refl _, fun _ _ => rfl, ?_, by rw [hn]; rfl, strictMono_id, ?_, ?_, ?_, ?_⟩ <;>
        · rw [hn]; exact fun k hk => absurd hk (Nat.not_lt_zero k)
    · exact fun k hk => absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro src hn X book ne bl low mk tops st
    obtain _ | ⟨r, rest⟩ := src
    · simp at hn
    have rl0 : rest.length = n := by simpa using hn
    simp only [scanG] at tops ⊢
    simp only [Stages] at st
    obtain ⟨ok, st⟩ := st
    set s := markC r (recordOf X book r) with hs
    set N := X.length + 1 with hN
    set T0 := nat X s with hT0
    set X' := X ++ family N s T0 with hX'
    set book' := book ++ (T0 :: List.replicate T0.card ∅) with hb'
    have lX' : X'.length = X.length + T0.card + 1 := by
      rw [hX', List.length_append, length_family]; omega
    set g : ℕ → ℕ := fun v => if N < v then v + T0.card else v with hg
    have g_low : ∀ v ≤ N, g v = v := fun v h => by simp only [hg]; rw [if_neg (by omega)]
    have g_high : ∀ v, N < v → g v = v + T0.card := fun v h => by simp only [hg]; rw [if_pos h]
    have gm : StrictMono g := by
      intro u v l
      by_cases a : N < u
      · rw [g_high u a, g_high v (by omega)]; omega
      · rw [g_low u (by omega)]
        by_cases b : N < v
        · rw [g_high v b]; omega
        · rw [g_low v (by omega)]; exact l
    have rg : ∀ k < n, src_ (rest.map (raise N T0.card)) k = mapR g (src_ rest k) := by
      intro k hk
      unfold src_
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_map]; rfl
    have ne' : X' ≠ [] := by rw [hX']; simp [ne]
    have pre' : X <+: X' := List.prefix_append _ _
    have preZ : X' <+: scanG nat n X' book' (rest.map (raise N T0.card)) := scan_prefix _ _ _ _
    have tX : Tops X := Tops.prefix tops (pre'.trans preZ)
    obtain ⟨ψ', T', rec', d, old⟩ := ih (rest.map (raise N T0.card)) (by simp [rl0]) X' book' ne'
      (by rw [hb', lX']; simp; omega)
      (by
        intro k hk x hx
        rw [rg k hk] at hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        have := low (k + 1) (by omega) y hy
        have : g y ≤ y + T0.card := by simp only [hg]; split <;> omega
        omega)
      (by
        intro k hk
        rw [rg k hk]
        exact image_subset_image (mk (k + 1) (by omega)))
      tops st
    set Z := scanG nat n X' book' (rest.map (raise N T0.card)) with hZ
    have sl : (rest.map (raise N T0.card)).length = n := by simp [rl0]
    have fix : ∀ v ≤ N, ψ' (g v) = v := fun v h => by
      rw [g_low v h]; exact d.fix v (by omega)
    have up : ∀ k, g (N + (k + 1)) = X'.length + 1 + k := fun k => by
      rw [g_high _ (by omega)]; omega
    have r0 : mapR (ψ' ∘ g) r = r :=
      mapR_id (fun x hx => fix x (ok.top.2 x hx)) (fun x hx => fix x (ok.top.2 x (ok.low hx)))
    have rk : ∀ k < n, mapR (ψ' ∘ g) (src_ rest k) = mapR ψ' (src_ (rest.map (raise N T0.card)) k) := by
      intro k hk; rw [rg k hk, mapR_mapR]
    refine ⟨ψ' ∘ g, fun k => k.casesOn T0 T', fun k => k.casesOn (recordOf X book r) rec', ?_, ?_⟩
    · refine ⟨pre'.trans preZ, fun v h => fix v h, ?_, ?_, d.mono.comp gm, ?_, ?_, ?_, ?_⟩
      · rintro (_ | k) hk
        · change ψ' (g (N + (0 + 1))) = ψ' (g N) + T0.card + 1
          rw [up, fix N le_rfl, d.fix _ (by omega)]; omega
        · change ψ' (g (N + (k + 1 + 1))) = ψ' (g (N + (k + 1))) + (T' k).card + 1
          rw [up, up]
          exact d.succ k (by simp at hk ⊢; omega)
      · have := d.len
        rw [sl] at this
        simp only [List.length_cons, Function.comp, rl0]
        rw [up]; exact this
      · rintro (_ | k) hk j hj
        · change row Z (ψ' (g N) + j) = member (ψ' (g N)) (markC (mapR (ψ' ∘ g) r) (recordOf X book r)) T0 j
          change j ≤ T0.card at hj
          rw [fix N le_rfl, r0, row_prefix preZ ne' (by omega)]
          exact row_family hj
        · have hk' : k < n := by simp at hk; omega
          change row Z (ψ' (g (N + (k + 1))) + j) =
            member (ψ' (g (N + (k + 1)))) (markC (mapR (ψ' ∘ g) (src_ rest k)) (rec' k)) (T' k) j
          rw [up, rk k hk']
          exact d.rows k (by rw [sl]; exact hk') j hj
      · rintro (_ | k) hk
        · change T0 = nat Z (markC (mapR (ψ' ∘ g) r) (recordOf X book r))
          rw [r0]
          exact (std (pre'.trans preZ) ne tX ok.s_top (by
            simp only [markC]; have := ok.pos; omega)).symm
        · have hk' : k < n := by simp at hk; omega
          change T' k = nat Z (markC (mapR (ψ' ∘ g) (src_ rest k)) (rec' k))
          rw [rk k hk']; exact d.nat k (by rw [sl]; exact hk')
      · rintro (_ | k) hk
        · change (mapR (ψ' ∘ g) r).marks = ∅ ∨ Fits (mapR (ψ' ∘ g) r) (recordOf X book r)
          rw [r0]; exact ok.fits
        · have hk' : k < n := by simp at hk; omega
          change (mapR (ψ' ∘ g) (src_ rest k)).marks = ∅ ∨ Fits (mapR (ψ' ∘ g) (src_ rest k)) (rec' k)
          rw [rk k hk']; exact d.fits k (by rw [sl]; exact hk')
      · rintro (_ | k) hk i hi
        · omega
        have hk' : k < n := by simp at hk; omega
        rcases i with _ | i
        · change Row.source (mapR (ψ' ∘ g) (src_ rest k)) (ψ' (g N)) < ψ' (g N) →
            Row.pivot (row Z (ψ' (g N))) ≤ Row.source (mapR (ψ' ∘ g) (src_ rest k)) (ψ' (g N)) →
            rec' k (ψ' (g N)) = T0
          rw [fix N le_rfl, rk k hk']
          intro a b
          rw [row_prefix preZ ne' (by omega)] at b
          rw [old k hk' N (by omega) (by omega) a b, hb', show N - 1 = book.length by omega,
            List.getD_append_right _ _ _ _ le_rfl]
          simp
        · change Row.source (mapR (ψ' ∘ g) (src_ rest k)) (ψ' (g (N + (i + 1)))) < ψ' (g (N + (i + 1))) →
            Row.pivot (row Z (ψ' (g (N + (i + 1))))) ≤ Row.source (mapR (ψ' ∘ g) (src_ rest k)) (ψ' (g (N + (i + 1)))) →
            rec' k (ψ' (g (N + (i + 1)))) = T' i
          rw [up, rk k hk']
          exact d.own k (by rw [sl]; exact hk') i (by omega)
    · rintro (_ | k) hk b hb b0
      · change Row.source (mapR (ψ' ∘ g) r) b < b → Row.pivot (row X b) ≤ Row.source (mapR (ψ' ∘ g) r) b →
          recordOf X book r b = _
        rw [r0]
        intro a c
        rw [recordOf, trace_self a c]
      · have hk' : k < n := by omega
        change Row.source (mapR (ψ' ∘ g) (src_ rest k)) b < b →
          Row.pivot (row X b) ≤ Row.source (mapR (ψ' ∘ g) (src_ rest k)) b → rec' k b = _
        rw [rk k hk']
        intro a c
        rw [old k hk' b (by omega) b0 a (by rwa [row_prefix pre' ne hb]), hb',
          List.getD_append _ _ _ _ (by omega)]

end LogicUnity.CrossRepo.RoadIblpScan
