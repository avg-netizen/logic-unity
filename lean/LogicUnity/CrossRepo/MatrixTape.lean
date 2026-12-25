import LogicUnity.CrossRepo.ParentMatrix
import LogicUnity.CrossRepo.RawValidCallOrder

/-! The tape of a matrix, and the copying of a block of its rows. -/
namespace LogicUnity.CrossRepo.MatrixTape

open LogicUnity.TrackA LogicUnity.CrossRepo.ParentMatrix
open LogicUnity.TrackA.Raw hiding sh

/-- A matrix with the number of rows that each column gets on the tape. -/
abbrev Lay := List (Col × ℕ)

def wid (W : Lay) : ℕ := (W.map Prod.snd).sum
/-- The number of the first row of column `j`. -/
def pos (W : Lay) (j : ℕ) : ℕ := 3 + wid (W.take j)

/-- Row `k` of the band of a column `C` that begins at row number `e`; `D` gives the first rows of the columns. -/
def mk (D : ℕ → ℕ) (C : Col) (e k : ℕ) : Row × ℕ :=
  if k = 0 then ([0, e, e + 1], 1)
  else if k = 1 then
    match C[0]? with
    | none => ([0, 1, 2, e + 1, e + 2], 2)
    | some c => ([0, 1, 2, D c, e + 1, e + 2], 3)
  else match C[k - 1]? with
    | none => ([0, e + k, e + k + 1], 1)
    | some c => (List.range' (D c) (k + 1) ++ List.range' e (k + 2), k + 1)

def band (D : ℕ → ℕ) (C : Col) (e w : ℕ) : Pat := (List.range w).map (mk D C e)

def rows (D : ℕ → ℕ) (e : ℕ) : Lay → Pat
  | [] => []
  | (C, w) :: W => band D C e w ++ rows D (e + w) W

def tape (W : Lay) : Pat := base ++ rows (pos W) 3 W

def shr (s δ : ℕ) (r : Row × ℕ) : Row × ℕ := (r.1.map (sh s δ), r.2)

@[simp] theorem wid_nil : wid [] = 0 := rfl
@[simp] theorem wid_cons (x : Col × ℕ) (W : Lay) : wid (x :: W) = x.2 + wid W := by simp [wid]
@[simp] theorem wid_append (V W : Lay) : wid (V ++ W) = wid V + wid W := by simp [wid]

@[simp] theorem band_length (D C e w) : (band D C e w).length = w := by simp [band]
@[simp] theorem rows_length (D e W) : (rows D e W).length = wid W := by
  induction W generalizing e with
  | nil => rfl
  | cons x W ih => simp [rows, ih]

theorem rows_append (D e V W) : rows D e (V ++ W) = rows D e V ++ rows D (e + wid V) W := by
  induction V generalizing e with
  | nil => simp [rows]
  | cons x V ih => simp [rows, ih, Nat.add_assoc]

@[simp] theorem tape_length (W : Lay) : (tape W).length = 2 + wid W := by simp [tape, base]; omega

theorem mk_congr {D D' : ℕ → ℕ} {C : Col} (h : ∀ p ∈ C, D p = D' p) (e k : ℕ) : mk D C e k = mk D' C e k := by
  unfold mk
  split
  · rfl
  · split
    · cases hc : C[0]? with
      | none => rfl
      | some c => simp only [h c (List.mem_of_getElem? hc)]
    · cases hc : C[k - 1]? with
      | none => rfl
      | some c => simp only [h c (List.mem_of_getElem? hc)]

theorem rows_congr {D D' : ℕ → ℕ} {W : Lay} (h : ∀ x ∈ W, ∀ p ∈ x.1, D p = D' p) (e : ℕ) :
    rows D e W = rows D' e W := by
  induction W generalizing e with
  | nil => rfl
  | cons x W ih =>
    simp only [rows, band]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    congr 1
    exact List.map_congr_left fun k _ => mk_congr (h x List.mem_cons_self) _ _

theorem map_range'_low {s δ a n : ℕ} (h : a + n ≤ s) : (List.range' a n).map (sh s δ) = List.range' a n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_range'] at h2
  simp only [List.getElem_map, List.getElem_range', sh]
  rw [if_pos (by omega)]

theorem map_range'_high {s δ a n : ℕ} (h : s ≤ a) :
    (List.range' a n).map (sh s δ) = List.range' (a + δ) n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range', sh]
  rw [if_neg (by omega)]; omega

/-- How the parent of a copied row may be renamed. -/
def Moves (D D' : ℕ → ℕ) (s δ k p p' : ℕ) : Prop :=
  (D p + k < s ∧ D' p' = D p) ∨ (s ≤ D p ∧ D' p' = D p + δ)

theorem mk_shift {D D' : ℕ → ℕ} {C C' : Col} {e s δ k : ℕ} (s3 : 3 ≤ s) (se : s ≤ e)
    (h : (C[k - 1]? = none ∧ C'[k - 1]? = none) ∨
      ∃ p p', C[k - 1]? = some p ∧ C'[k - 1]? = some p' ∧ Moves D D' s δ k p p') :
    shr s δ (mk D C e k) = mk D' C' (e + δ) k := by
  have low : ∀ y, y < s → sh s δ y = y := fun y hy => if_pos hy
  have high : ∀ y, s ≤ y → sh s δ y = y + δ := fun y hy => if_neg (by omega)
  unfold mk
  by_cases k0 : k = 0
  · simp only [k0, if_true, shr, List.map_cons, List.map_nil, low 0 (by omega), high e se, high (e + 1) (by omega),
      Nat.add_right_comm]
  by_cases k1 : k = 1
  · subst k1
    simp only [Nat.sub_self] at h
    simp only [if_neg k0, if_true]
    rcases h with ⟨a, b⟩ | ⟨p, p', a, b, m⟩
    · simp only [a, b, shr, List.map_cons, List.map_nil, low 0 (by omega), low 1 (by omega), low 2 (by omega),
        high (e + 1) (by omega), high (e + 2) (by omega)]
      simp only [Nat.add_right_comm]
    · have : sh s δ (D p) = D' p' := by
        rcases m with ⟨m, r⟩ | ⟨m, r⟩
        · rw [low _ (by omega), r]
        · rw [high _ m, r]
      simp only [a, b, shr, List.map_cons, List.map_nil, low 0 (by omega), low 1 (by omega), low 2 (by omega),
        high (e + 1) (by omega), high (e + 2) (by omega), this]
      simp only [Nat.add_right_comm]
  · simp only [if_neg k0, if_neg k1]
    rcases h with ⟨a, b⟩ | ⟨p, p', a, b, m⟩
    · simp only [a, b, shr, List.map_cons, List.map_nil, low 0 (by omega), high (e + k) (by omega), high (e + k + 1) (by omega)]
      simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and]; omega
    · simp only [a, b, shr, List.map_append, map_range'_high se]
      rcases m with ⟨m, r⟩ | ⟨m, r⟩
      · rw [map_range'_low (show D p + (k + 1) ≤ s by omega), r]
      · rw [map_range'_high m, r]

theorem rows_shift {D D' : ℕ → ℕ} {f : ℕ → ℕ} {s δ h : ℕ} {W : Lay} (s3 : 3 ≤ s)
    (hW : ∀ x ∈ W, x.1.length ≤ h ∧ ∀ p ∈ x.1, Moves D D' s δ h p (f p)) {e : ℕ} (se : s ≤ e) :
    (rows D e W).map (shr s δ) = rows D' (e + δ) (W.map fun x => (x.1.map f, x.2)) := by
  induction W generalizing e with
  | nil => rfl
  | cons x W ih =>
    simp only [rows, band, List.map_append, List.map_cons, List.map_map]
    rw [ih (fun y hy => hW y (List.mem_cons_of_mem _ hy)) (by omega), Nat.add_right_comm]
    congr 1
    refine List.map_congr_left fun k _ => mk_shift s3 se ?_
    obtain ⟨hl, hp⟩ := hW x List.mem_cons_self
    cases hc : x.1[k - 1]? with
    | none => left; simp [hc]
    | some p =>
      right
      refine ⟨p, f p, rfl, by simp [hc], ?_⟩
      have hk := (List.getElem?_eq_some_iff.mp hc).1
      rcases hp p (List.mem_of_getElem? hc) with m | m
      · exact Or.inl ⟨by omega, m.2⟩
      · exact Or.inr m

/-! ### Copying -/

theorem optMap_some {α β : Type} {f : α → Option β} {g : α → β} {l : List α} (h : ∀ x ∈ l, f x = some (g x)) :
    optMap f l = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp [optMap, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem copied_shift {A B X : Pat} {t : Row} {l s δ a b : ℕ} (hl : l + 2 ≤ t.length) (ha : fromEnd t (l + 2) = a)
    (a1 : 1 ≤ a) (hb : fromEnd t (l + 1) = b) (hA : A.length = a - 1) (hB : B.length = b - a)
    (hent : ∀ y ≤ b, apEntry t l y = some (sh s δ y)) (hBe : ∀ r ∈ B, ∀ y ∈ r.1, y ≤ b)
    (n2 : 2 ≤ A.length + B.length + X.length) :
    copied (A ++ B ++ X ++ [(t, l)]) = some (A ++ B ++ X ++ B.map (shr s δ)) := by
  unfold copied
  rw [if_neg (by simp; omega)]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  unfold copiedWith
  rw [if_neg (by omega), ha, hb]
  have e1 : ((A ++ B ++ X ++ [(t, l)]).drop (a - 1)).take (b - a) = B := by
    rw [← hA, ← hB]; simp [List.append_assoc]
  rw [e1, optMap_some (g := shr s δ), List.dropLast_concat]
  · rfl
  · intro r hr
    have : ap r.1 t l = some (r.1.map (sh s δ)) := by
      unfold ap
      rw [if_neg (by omega)]
      exact optMap_some fun y hy => hent y (hBe r hr y hy)
    rw [this]; rfl

theorem entry_unary {a n y : ℕ} (h : y ≤ n + 1) :
    apEntry [a, n + 1, n + 2] 1 y = some (sh a (n + 1 - a) y) := by
  have f1 : fromEnd [a, n + 1, n + 2] (1 + 1) = n + 1 := rfl
  have f2 : fromEnd [a, n + 1, n + 2] (1 + 2) = a := rfl
  unfold apEntry sh
  rw [f1, f2, if_neg (by omega), List.headD_cons]
  by_cases ya : y < a
  · rw [if_pos ya, if_pos ya]
  · rw [if_neg ya, if_neg ya, if_neg ya]
    congr 1; omega

theorem entry_ribbon {s e k y : ℕ} (h : y ≤ e) (hs : s + k < e) :
    apEntry (List.range' s (k + 1) ++ List.range' e (k + 2)) (k + 1) y = some (sh s (e - s) y) := by
  set t := List.range' s (k + 1) ++ List.range' e (k + 2) with ht
  have len : t.length = 2 * k + 3 := by simp [ht]; omega
  have g1 : ∀ i, i ≤ k → t.getD i 0 = s + i := by
    intro i hi
    rw [ht, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]; simp
  have g2 : ∀ i, i ≤ k + 1 → t.getD (k + 1 + i) 0 = e + i := by
    intro i hi
    rw [ht, List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp; omega)]; simp
  have nd : t.Nodup := by
    rw [ht, List.nodup_append]
    refine ⟨List.nodup_range', List.nodup_range', ?_⟩
    intro x hx z hz; simp only [List.mem_range'_1] at hx hz; omega
  have f1 : fromEnd t (k + 1 + 1) = e := by
    unfold fromEnd; rw [len, show 2 * k + 3 - (k + 1 + 1) = k + 1 + 0 by omega, g2 0 (by omega)]; rfl
  have f2 : fromEnd t (k + 1 + 2) = s + k := by
    unfold fromEnd; rw [len, show 2 * k + 3 - (k + 1 + 2) = k by omega, g1 k le_rfl]
  have f3 : fromEnd t 2 = e + k := by
    unfold fromEnd; rw [len, show 2 * k + 3 - 2 = k + 1 + k by omega, g2 k (by omega)]
  have hd : t.headD 0 = s := by rw [ht, List.range'_succ]; rfl
  unfold apEntry
  rw [f1, f2, f3, hd, if_neg (by omega)]
  unfold sh
  split
  · rfl
  · split
    · have hi : y - s < t.length := by omega
      have gy : t[y - s] = y := by
        have := g1 (y - s) (by omega)
        rw [List.getD_eq_getElem _ _ hi] at this; omega
      have mem : y ∈ t := by rw [← gy]; exact List.getElem_mem hi
      have ix : t.idxOf y = y - s := by
        conv_lhs => rw [← gy]
        exact nd.idxOf_getElem _ hi
      rw [if_pos mem, ix, show y - s + (k + 1) = k + 1 + (y - s) by omega, g2 _ (by omega)]
      congr 1; omega
    · congr 1; omega

end LogicUnity.CrossRepo.MatrixTape
