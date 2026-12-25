import LogicUnity.CrossRepo.RoadTwoTerm
import LogicUnity.CrossRepo.RoadPatMatHunWo

/-!
# Which two-row matrices are standard: a sufficient condition

* `Inv`: entries of a standard matrix with two rows: the depth grows by at most 1 from column to column, and the label by at most 1 from
  a column to its child. `Std.inv`.
* **`step`**: if a list `l` with `OK` is below a standard matrix `A`, then it is not above `A[n]` for some `n`.
* **`std_of_ok`**: so a list with `OK` that is not above some standard matrix is standard, by induction on the well-founded expansion.
-/

namespace LogicUnity.CrossRepo.RoadTwo

open PatMat

/-! ### Expansion as a recursion -/
section Rec
variable {a : ℕ → ℕ → ℕ} {r L m₀ : ℕ}

theorem anc1 {i j : ℕ} (h : i < j) (d : a i 0 < a j 0) (b : ∀ x, i < x → x < j → a i 0 < a x 0) : Anc a 1 i j :=
  ⟨h, d, fun x x1 x2 _ => b x x2 x1⟩

/-- The lift of the depth. -/
def lift (a : ℕ → ℕ → ℕ) (r L m₀ : ℕ) : ℕ := if m₀ = 0 then 0 else a L 0 - a r 0

theorem par_low (h : Par a m₀ r L) (hm : m₀ < 2) : r < L ∧ a r 0 < a L 0 ∧ ∀ x, r < x → x < L → a r 0 < a x 0 := by
  have h1 := h.anc.mono (show 0 + 1 ≤ m₀ + 1 by omega)
  exact ⟨h1.lt, h1.2.1, fun x h2 h3 => h1.2.2 x h3 h2 h3⟩

theorem ex_rec (h : Par a m₀ r L) (hm : m₀ < 2) {p : ℕ} (hp : L ≤ p) :
    Ex a r L m₀ p 0 = Ex a r L m₀ (p - (L - r)) 0 + lift a r L m₀ ∧ Ex a r L m₀ p 1 = Ex a r L m₀ (p - (L - r)) 1 := by
  obtain ⟨rL, h0, low⟩ := par_low h hm
  have s0 : 0 < L - r := by omega
  have hj := Nat.mod_lt (p - r) s0
  have dm := Nat.div_add_mod' (p - r) (L - r)
  have t1 : 1 ≤ (p - r) / (L - r) := (Nat.one_le_div_iff s0).2 (by omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' t1
  generalize (p - r) % (L - r) = j at hj dm
  rw [ht, Nat.add_mul, Nat.one_mul] at dm
  have e1 : p = ps r L (t + 1) j := by simp only [ps, Nat.add_mul, Nat.one_mul]; omega
  have e2 : p - (L - r) = ps r L t j := by simp only [ps]; omega
  rw [e2, e1, ex_ps hj, ex_ps hj, ex_ps hj, ex_ps hj]
  constructor
  · by_cases c : m₀ = 0
    · rw [if_neg (fun h => by have := h.1; omega), if_neg (fun h => by have := h.1; omega), lift, if_pos c]
    · have as : Asc a r m₀ 0 j := ⟨by omega, by
        rcases Nat.eq_zero_or_pos j with h | h
        · exact .inl h
        · exact .inr ⟨show r < r + j by omega, low _ (by omega) (by omega), fun x h1 h2 _ => low x h2 (by omega)⟩⟩
      rw [if_pos as, if_pos as, lift, if_neg c, Nat.add_mul, Nat.one_mul]; omega
  · rw [if_neg (fun h => by have := h.1; omega), if_neg (fun h => by have := h.1; omega)]

/-- `a` has the shape of a tree in preorder, with labels growing by at most one. -/
structure Inv (a : ℕ → ℕ → ℕ) (l : ℕ) : Prop where
  z0 : 0 < l → a 0 0 = 0
  st : ∀ j, j + 1 < l → a (j + 1) 0 ≤ a j 0 + 1
  rt : ∀ j < l, a j 0 = 0 → a j 1 = 0
  ri : ∀ i j, j < l → i < j → a i 0 < a j 0 → (∀ x, i < x → x < j → a j 0 ≤ a x 0) → a j 1 ≤ a i 1 + 1

theorem inv_ex (I : Inv a (L + 1)) (h : Par a m₀ r L) (hm : m₀ < 2) (l : ℕ) : Inv (Ex a r L m₀) l := by
  obtain ⟨rL, h0, low⟩ := par_low h hm
  have old := fun p (hp : p < L) m => ex_old (a := a) (r := r) (m₀ := m₀) hp m
  have rc := fun p (hp : L ≤ p) => ex_rec h hm hp
  have lf : a r 0 + lift a r L m₀ ≤ a L 0 := by unfold lift; split_ifs <;> omega
  have eL : Ex a r L m₀ L 0 = a r 0 + lift a r L m₀ ∧ Ex a r L m₀ L 1 = a r 1 := by
    have := rc L le_rfl
    rw [show L - (L - r) = r by omega, old r rL, old r rL] at this; exact this
  have ge : ∀ p, r < p → (p < L → a r 0 < Ex a r L m₀ p 0) ∧ a r 0 ≤ Ex a r L m₀ p 0 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      rcases Nat.lt_or_ge p L with c | c
      · rw [old p c]; have := low p hp c; exact ⟨fun _ => this, this.le⟩
      · refine ⟨fun h => by omega, ?_⟩
        rw [(rc p c).1]
        rcases Nat.eq_or_lt_of_le c with rfl | c
        · rw [show L - (L - r) = r by omega, old r rL]; omega
        · have := (ih (p - (L - r)) (by omega) (by omega)).2; omega
  have gt1 : m₀ ≠ 0 → ∀ p, r < p → a r 0 < Ex a r L m₀ p 0 := by
    intro hm1 p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      rcases Nat.lt_or_ge p L with c | c
      · exact (ge p hp).1 c
      · rw [(rc p c).1]
        rcases Nat.eq_or_lt_of_le c with rfl | c
        · rw [show L - (L - r) = r by omega, old r rL, lift, if_neg hm1]; omega
        · have := ih (p - (L - r)) (by omega) (by omega); omega
  refine ⟨fun _ => ?_, fun j _ => ?_, fun j _ => ?_, fun i j _ => ?_⟩
  · rw [old 0 (by omega)]; exact I.z0 (by omega)
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases Nat.lt_trichotomy (j + 1) L with c | c | c
      · rw [old _ c, old j (by omega)]; exact I.st j (by omega)
      · rw [c, eL.1, old j (by omega)]
        have := I.st j (by omega)
        rw [c] at this; omega
      · rw [(rc (j + 1) (by omega)).1, (rc j (by omega)).1, show j + 1 - (L - r) = j - (L - r) + 1 by omega]
        have := ih (j - (L - r)) (by omega) (by omega); omega
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases Nat.lt_or_ge j L with c | c
      · rw [old j c, old j c]; exact I.rt j (by omega)
      · rw [(rc j c).1, (rc j c).2]
        intro e; exact ih (j - (L - r)) (by omega) (by omega) (by omega)
  · induction j using Nat.strong_induction_on generalizing i with
    | _ j ih =>
      intro ij d b
      rcases Nat.lt_or_ge j L with c | c
      · rw [old j c, old i (by omega)] at *
        exact I.ri i j (by omega) ij d fun x h1 h2 => by have := b x h1 h2; rwa [old x (by omega)] at this
      rcases Nat.lt_or_ge i L with c' | c'
      swap
      · rw [(rc j c).2, (rc i c').2]
        rw [(rc j c).1, (rc i c').1] at d
        refine ih (j - (L - r)) (by omega) (i - (L - r)) (by omega) (by omega) (by omega) fun x h1 h2 => ?_
        have := b (x + (L - r)) (by omega) (by omega)
        rw [(rc j c).1, (rc (x + (L - r)) (by omega)).1, Nat.add_sub_cancel] at this; omega
      by_cases m0 : m₀ = 0
      · have l0 : lift a r L m₀ = 0 := if_pos m0
        have ir : i < r := by
          by_contra q
          have h1 : a r 0 ≤ Ex a r L m₀ i 0 := by
            rcases Nat.eq_or_lt_of_le (not_lt.1 q) with rfl | q
            · rw [old _ rL]
            · exact (ge i q).2
          rcases Nat.eq_or_lt_of_le c with rfl | c
          · rw [eL.1] at d; omega
          · have := b L c' c; rw [eL.1] at this; omega
        have := rc j c
        rw [this.2]
        rw [this.1] at d b
        refine ih (j - (L - r)) (by omega) i (by omega) (by omega) (by omega) fun x h1 h2 => ?_
        have := b x h1 (by omega); omega
      · have jL : j = L := by
          rcases Nat.eq_or_lt_of_le c with h | c
          · exact h.symm
          · have h1 := b L c' c
            rw [eL.1, (rc j c.le).1] at h1
            have := gt1 m0 (j - (L - r)) (by omega); omega
        subst jL
        have m1 : m₀ = 1 := by omega
        have e0 : lift a r j m₀ = a j 0 - a r 0 := if_neg m0
        rw [eL.2, old i c']
        rw [eL.1, old i c'] at d
        have b' : ∀ x, i < x → x < j → a j 0 ≤ a x 0 := fun x h1 h2 => by
          have := b x h1 h2; rw [eL.1, old x h2] at this; omega
        rcases Nat.lt_trichotomy i r with c1 | rfl | c1
        · have := b' r c1 rL; omega
        · omega
        · subst m1
          have an : Anc a 1 i j := anc1 ij (by omega) fun x h1 h2 => by have := b' x h1 h2; omega
          have := h.2.2 i ij c1 an
          have := h.2.1; omega

/-- The label of the 1-parent is one less. -/
theorem lab_par (I : Inv a (L + 1)) (h : Par a 1 r L) : a L 1 = a r 1 + 1 := by
  obtain ⟨rL, h0, low⟩ := par_low h (by omega)
  have ne : (Finset.Ioc r L).Nonempty := ⟨L, by simp; omega⟩
  obtain ⟨x, hx, mn⟩ := Finset.exists_min_image (Finset.Ioc r L) (fun x => a x 0) ne
  let S := (Finset.Ioc r L).filter fun y => a y 0 ≤ a x 0
  have nS : S.Nonempty := ⟨x, by simp [S]; simpa using hx⟩
  have hy := S.max'_mem nS
  have my : ∀ z ∈ S, z ≤ S.max' nS := fun z hz => S.le_max' z hz
  generalize S.max' nS = y at hy my
  simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hy my hx mn
  have lo : a r 0 < a y 0 := by
    rcases Nat.eq_or_lt_of_le hy.1.2 with e | e
    · rw [e]; exact h0
    · exact low y hy.1.1 e
  have h1 := I.ri r y (by omega) hy.1.1 lo fun z z1 z2 => hy.2.trans (mn z ⟨z1, by omega⟩)
  have h2 : a L 1 ≤ a y 1 := by
    rcases Nat.eq_or_lt_of_le hy.1.2 with e | e
    · rw [e]
    · have gt : ∀ z, y < z → z ≤ L → a y 0 < a z 0 := fun z z1 z2 => by
        by_contra c
        have := my z ⟨⟨by omega, z2⟩, by omega⟩; omega
      exact h.2.2 y e hy.1.1 (anc1 e (gt L e le_rfl) fun z z1 z2 => gt z z1 z2.le)
  have := h.2.1; omega

/-- The depth of the 0-parent is one less. -/
theorem dep_par (I : Inv a (L + 1)) (h : Par a 0 r L) : a L 0 = a r 0 + 1 := by
  obtain ⟨rL, h0, low⟩ := par_low h (by omega)
  have h1 := I.st r (by omega)
  rcases Nat.eq_or_lt_of_le (show r + 1 ≤ L by omega) with e | e
  · rw [e] at h1; omega
  · have := h.2.2 (r + 1) e (by omega) e; omega

theorem lab_zero (I : Inv a (L + 1)) (h : ∀ i, ¬ Par a 1 i L) : a L 1 = 0 := by
  by_contra c
  have hL : a L 0 ≠ 0 := fun e => c (I.rt L (by omega) e)
  -- the last column of depth 0
  let S := (Finset.range L).filter fun y => a y 0 = 0
  have L0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · exact absurd (I.z0 (by omega)) hL
    · exact h
  have nS : S.Nonempty := ⟨0, by simp [S, L0, I.z0]⟩
  have hy := S.max'_mem nS
  have my : ∀ z ∈ S, z ≤ S.max' nS := fun z hz => S.le_max' z hz
  generalize S.max' nS = y at hy my
  simp only [S, Finset.mem_filter, Finset.mem_range] at hy my
  have an : Anc a 1 y L := anc1 hy.1 (by omega) fun z z1 z2 => by
    by_contra q
    have := my z ⟨z2, by omega⟩; omega
  have ly := I.rt y (by omega) hy.2
  -- the last ancestor with a smaller label
  let S' := (Finset.range L).filter fun y => Anc a 1 y L ∧ a y 1 < a L 1
  have nS' : S'.Nonempty := ⟨y, by simp only [S', Finset.mem_filter, Finset.mem_range]; exact ⟨hy.1, an, by omega⟩⟩
  have hz := S'.max'_mem nS'
  have mz : ∀ z ∈ S', z ≤ S'.max' nS' := fun z hz => S'.le_max' z hz
  generalize S'.max' nS' = v at hz mz
  simp only [S', Finset.mem_filter, Finset.mem_range] at hz mz
  exact h v ⟨hz.2.1, hz.2.2, fun x x1 x2 x3 => by
    by_contra q
    have := mz x ⟨x1, x3, by omega⟩; omega⟩

theorem dep_zero (I : Inv a (L + 1)) (h : ∀ i, ¬ Par a 0 i L) : a L 0 = 0 := by
  by_contra c
  have L0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · exact absurd (I.z0 (by omega)) c
    · exact h
  let S := (Finset.range L).filter fun y => a y 0 < a L 0
  have nS : S.Nonempty := ⟨0, by have := I.z0 (by omega); simp [S, L0]; omega⟩
  have hy := S.max'_mem nS
  have my : ∀ z ∈ S, z ≤ S.max' nS := fun z hz => S.le_max' z hz
  generalize S.max' nS = y at hy my
  simp only [S, Finset.mem_filter, Finset.mem_range] at hy my
  exact h y ⟨hy.1, hy.2, fun x x1 x2 _ => by
    by_contra q
    have := my x ⟨x1, by omega⟩; omega⟩

end Rec

theorem Inv.congr {a b : ℕ → ℕ → ℕ} {l : ℕ} (I : Inv a l) (h : ∀ p < l, ∀ m < 2, b p m = a p m) : Inv b l where
  z0 h0 := by rw [h 0 h0 0 (by omega)]; exact I.z0 h0
  st j hj := by rw [h _ hj 0 (by omega), h j (by omega) 0 (by omega)]; exact I.st j hj
  rt j hj := by rw [h j hj 0 (by omega), h j hj 1 (by omega)]; exact I.rt j hj
  ri i j hj ij := by
    rw [h j hj 0 (by omega), h i (by omega) 0 (by omega), h j hj 1 (by omega), h i (by omega) 1 (by omega)]
    exact fun d b' => I.ri i j hj ij d fun x h1 h2 => by have := b' x h1 h2; rwa [h x (by omega) 0 (by omega)] at this

theorem Inv.less {a : ℕ → ℕ → ℕ} {l l' : ℕ} (I : Inv a l) (h : l' ≤ l) : Inv a l' :=
  ⟨fun h0 => I.z0 (by omega), fun j hj => I.st j (by omega), fun j hj => I.rt j (by omega), fun i j hj => I.ri i j (by omega)⟩

theorem std_inv {A : Mx 2} (h : Std 2 A) : Inv (ent A) A.length := by
  induction h with
  | chain k =>
    have e : ∀ p < k + 1, ∀ m < 2, ent (chain 2 k) p m = p := fun p hp m hm => by rw [ent_chain, if_pos ⟨by omega, hm⟩]
    rw [length_chain]
    refine Inv.congr (a := fun p _ => p) ⟨fun _ => rfl, fun _ _ => le_rfl, fun _ _ h => h, fun i j _ ij _ b => ?_⟩ e
    by_contra c
    have := b (i + 1) (by omega) (by omega); omega
  | @expand A n _ ih =>
    by_cases h0 : A = []
    · subst h0; rw [expand_nil]; exact ih
    have l0 := List.length_pos_iff.2 h0
    have e : A.length = A.length - 1 + 1 := by omega
    rcases c : root (ent A) (A.length - 1) 2 with _ | q
    · have : (expand A n).length = A.length - 1 := by rw [expand_none c]; simp
      rw [this]
      exact (ih.less (by omega)).congr fun p hp m _ => by rw [ent_expand_none c, if_pos hp]
    · obtain ⟨h1, h2, h3, -⟩ := root_some c
      rw [e] at ih
      exact (inv_ex ih h3 h1 _).congr fun p hp m _ => by
        rw [ent_expand_some c, if_pos (by rwa [length_expand_some c] at hp)]

/-! ### Columns by index -/

abbrev X (l : List Col) (p : ℕ) : Col := l.getD p (co 0 0)

theorem X_get {l : List Col} {p : ℕ} (h : p < l.length) : X l p = l[p] := List.getD_eq_getElem _ _ h

theorem lt_cases {l l' : List Col} (h : l < l') : (l.length < l'.length ∧ ∀ p < l.length, X l p = X l' p) ∨
    ∃ p, p < l.length ∧ p < l'.length ∧ (∀ q < p, X l q = X l' q) ∧ X l p < X l' p := by
  rcases List.lt_iff_exists.1 h with ⟨e, h⟩ | ⟨p, h1, h2, h3, h4⟩
  · refine .inl ⟨h, fun p hp => ?_⟩
    rw [X_get hp, X_get (hp.trans h), List.getElem_of_eq e hp, List.getElem_take]
  · exact .inr ⟨p, h1, h2, fun q hq => by rw [X_get (hq.trans h1), X_get (hq.trans h2)]; exact h3 q hq, by rwa [X_get h1, X_get h2]⟩

theorem of_idx {l l' : List Col} {p : ℕ} (h1 : p < l.length) (h2 : p < l'.length) (h : ∀ q < p, X l q = X l' q) (h' : X l p < X l' p) : l < l' :=
  List.lt_iff_exists.2 (.inr ⟨p, h1, h2, fun q hq => by have := h q hq; rwa [X_get (hq.trans h1), X_get (hq.trans h2)] at this,
    by rwa [X_get h1, X_get h2] at h'⟩)

theorem X_drop (l : List Col) (r i : ℕ) : X (l.drop r) i = X l (r + i) := by simp [X, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem X_sh {l : List Col} {i : ℕ} (s : ℕ) (h : i < l.length) : X (sh s l) i = co (dp (X l i) + s) (lb (X l i)) := by
  rw [X_get (by simpa [sh] using h), X_get h]; simp [sh]

theorem ok_idx {l : List Col} (ok : OK l) {r L : ℕ} (rL : r < L) (hL : L < l.length) (h1 : ∀ q, r < q → q < L → dp (X l r) < dp (X l q))
    (h2 : dp (X l L) = dp (X l r) ∨ dp (X l r) < dp (X l L) ∧ lb (X l L) = lb (X l r) ∧ ∀ q, r < q → q < L → dp (X l q) < dp (X l L) →
      (∀ z, q < z → z < L → dp (X l q) < dp (X l z)) → lb (X l r) < lb (X l q)) :
    l.drop L ≤ sh (dp (X l L) - dp (X l r)) (l.drop r) := by
  have hr : r < l.length := rL.trans hL
  have e1 : l.drop r = X l r :: l.drop (r + 1) := by rw [X_get hr]; exact List.drop_eq_getElem_cons hr
  have e2 : l.drop L = X l L :: l.drop (L + 1) := by rw [X_get hL]; exact List.drop_eq_getElem_cons hL
  let B := (l.drop (r + 1)).take (L - r - 1)
  have e3 : l.drop (r + 1) = B ++ l.drop L := by
    conv_lhs => rw [← List.take_append_drop (L - r - 1) (l.drop (r + 1)), List.drop_drop]
    rw [show r + 1 + (L - r - 1) = L by omega]
  have hB : ∀ i c, B[i]? = some c → i < L - r - 1 ∧ X l (r + 1 + i) = c := fun i c h => by
    have hi : i < L - r - 1 := by
      by_contra q
      rw [show B = _ from rfl, List.getElem?_take, if_neg q] at h; cases h
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop] at h
    exact ⟨hi, by simp [X, List.getD_eq_getElem?_getD, h]⟩
  have ok' : OK (l.take r ++ X l r :: l.drop (r + 1)) := by rw [← e1, List.take_append_drop]; exact ok
  have := ok'.at B (X l L) (l.drop (L + 1)) (by rw [← e2]; exact e3) ⟨fun q hq => ?_, ?_⟩
  · rwa [← e1, ← e2] at this
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
    obtain ⟨h3, rfl⟩ := hB i q hi
    exact h1 _ (by omega) (by omega)
  · refine h2.imp id fun ⟨a, b, c⟩ => ⟨a, b, fun B₁ q B₂ eq d z' => ?_⟩
    have len : B.length = L - r - 1 := by simp [B]; omega
    rw [eq] at len
    simp only [List.length_append, List.length_cons] at len
    obtain ⟨h3, h4⟩ := hB B₁.length q (by rw [eq]; simp)
    rw [← h4] at d z' ⊢
    refine c _ (by omega) (by omega) d fun z z1 z2 => ?_
    refine z' _ (List.mem_iff_getElem?.2 ⟨z - (r + 1 + B₁.length) - 1, ?_⟩)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt z1
    have hj : j < B₂.length := by omega
    rw [show r + 1 + B₁.length + j + 1 - (r + 1 + B₁.length) - 1 = j by omega, List.getElem?_eq_getElem hj]
    have := (hB (B₁.length + (j + 1)) B₂[j] (by rw [eq, List.getElem?_append_right (by omega)]; simp [List.getElem?_eq_getElem hj])).2
    rw [← this]; congr 2; omega

/-! ### Matrices as lists -/

def ls (A : Mx 2) : List Col := A.map fun c => co (c 0) (c 1)
@[simp] theorem ls_length (A : Mx 2) : (ls A).length = A.length := by simp [ls]
theorem X_ls (A : Mx 2) (p : ℕ) : X (ls A) p = co (ent A p 0) (ent A p 1) := by
  rcases Nat.lt_or_ge p A.length with h | h
  · have h0 := ent_eq h (0 : Fin 2)
    have h1 := ent_eq h (1 : Fin 2)
    change ent A p 0 = _ at h0
    change ent A p 1 = _ at h1
    rw [X_get (by simpa using h), h0, h1]; simp [ls]
  · rw [ent_far A h, ent_far A h]; exact List.getD_eq_default _ _ (by simpa using h)

theorem ls_inj {A B : Mx 2} (h : ls A = ls B) : A = B := by
  refine List.map_injective_iff.2 (fun c c' e => ?_) h
  have e' := congrArg ofLex e
  simp only [co, ofLex_toLex, Prod.mk.injEq] at e'
  funext i; fin_cases i <;> [exact e'.1; exact e'.2]

theorem map_lt {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictMono f) {l l' : List α} (h : l < l') : l.map f < l'.map f := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => exact absurd h (lt_irrefl _)
    | cons b l' => exact List.nil_lt_cons _ _
  | cons a l ih => cases l' with
    | nil => exact absurd h (List.not_lt_nil _)
    | cons b l' =>
      rcases List.cons_lt_cons_iff.1 h with h1 | ⟨rfl, h1⟩
      · exact List.cons_lt_cons_iff.2 (.inl (hf h1))
      · exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, ih h1⟩)

theorem lt_ls {A B : Mx 2} (h : Lt A B) : ls A < ls B := by
  have := map_lt (f := fun c : Lex (Fin 2 → ℕ) => co (ofLex c 0) (ofLex c 1)) (fun c c' h => ?_) (lt_lex h)
  · simpa [lx, ls, Function.comp_def] using this
  · obtain ⟨i, h1, h2⟩ := h
    fin_cases i
    · exact co_lt.2 (.inl h2)
    · exact co_lt.2 (.inr ⟨h1 0 (by decide), h2⟩)

theorem lt_of_ls {A B : Mx 2} (hA : Std 2 A) (hB : Std 2 B) (h : ls A < ls B) : Lt A B := by
  rcases std_total hA hB with c | rfl | c
  · exact c
  · exact absurd h (lt_irrefl _)
  · exact absurd (lt_ls c) h.asymm

/-! ### The step -/

/-- **What satisfies `OK` and is below `A` is not above all `A[n]`.** -/
theorem step {A : Mx 2} (hA : Std 2 A) {l : List Col} (ok : OK l) (h : l < ls A) : ∃ n, l ≤ ls (expand A n) := by
  by_contra all
  push Not at all
  have l0 : 0 < A.length := by
    by_contra c
    rw [List.length_eq_zero_iff.1 (by omega : A.length = 0)] at h
    exact absurd h (List.not_lt_nil _)
  obtain ⟨L, hL⟩ : ∃ L, A.length = L + 1 := ⟨A.length - 1, by omega⟩
  have I := std_inv hA
  rw [hL] at I
  have hE := all l.length
  have hL' : A.length - 1 = L := by omega
  rcases c : root (ent A) (A.length - 1) 2 with _ | ⟨m₀, r⟩
  · have np := root_none c
    rw [hL'] at np
    have a0 := dep_zero I (np 0 (by omega))
    have a1 := lab_zero I (np 1 (by omega))
    have el : (expand A l.length).length = L := by rw [expand_none c]; simp [hL]
    have eq : ∀ p < L, X (ls (expand A l.length)) p = X (ls A) p := fun p hp => by
      rw [X_ls, X_ls, ent_expand_none c, ent_expand_none c, if_pos (by omega), if_pos (by omega)]
    rcases lt_cases h with ⟨h1, h2⟩ | ⟨p, h1, h2, h3, h4⟩
    · rw [ls_length, hL] at h1
      rcases lt_cases hE with ⟨g1, -⟩ | ⟨q, g1, g2, -, g4⟩
      · rw [ls_length, el] at g1; omega
      · rw [eq q (by omega), h2 q g2] at g4; exact lt_irrefl _ g4
    · rw [ls_length, hL] at h2
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
      · rcases lt_cases hE with ⟨-, g1⟩ | ⟨q, g1, g2, g3, g4⟩
        · rw [← g1 p (by rw [ls_length, el]; exact h2), eq p h2] at h4; exact lt_irrefl _ h4
        · rw [ls_length, el] at g1
          rw [eq q g1] at g4
          rcases Nat.lt_trichotomy p q with d | rfl | d
          · rw [← g3 p d, eq p h2] at h4; exact lt_irrefl _ h4
          · exact lt_asymm h4 g4
          · rw [h3 q d] at g4; exact lt_irrefl _ g4
      · rw [X_ls, a0, a1, col_lt] at h4
        have z1 : dp (co 0 0) = 0 := rfl
        have z2 : lb (co 0 0) = 0 := rfl
        omega
  · obtain ⟨hm, h2, pr, no⟩ := root_some c
    simp only at hm h2 pr no
    rw [hL'] at h2 pr no
    obtain ⟨-, d0, low⟩ := par_low pr hm
    set a := ent A with ha
    have el : (expand A l.length).length = r + (l.length + 1) * (L - r) := by rw [length_expand_some c, hL']
    have big : l.length < r + (l.length + 1) * (L - r) := by
      have := Nat.mul_le_mul_left (l.length + 1) (show 1 ≤ L - r by omega); omega
    have eX : ∀ p ≤ l.length, X (ls (expand A l.length)) p = co (Ex a r L m₀ p 0) (Ex a r L m₀ p 1) := fun p hp => by
      rw [X_ls, ent_expand_some c, ent_expand_some c, hL']; dsimp only; rw [if_pos (by omega), if_pos (by omega)]
    rcases lt_cases hE with ⟨g1, -⟩ | ⟨p, -, g2, g3, g4⟩
    · rw [ls_length, el] at g1; omega
    have g3' : ∀ q < p, X l q = co (Ex a r L m₀ q 0) (Ex a r L m₀ q 1) := fun q hq => by rw [← g3 q hq, eX q (by omega)]
    rw [eX p g2.le] at g4
    have pL : L ≤ p := by
      by_contra q
      refine lt_asymm h (of_idx (p := p) (by rw [ls_length]; omega) g2 (fun q hq => ?_) ?_)
      · rw [g3' q hq, X_ls, ex_old (by omega), ex_old (by omega)]
      · rwa [ex_old (by omega), ex_old (by omega), ← X_ls] at g4
    have old : ∀ q < L, X l q = co (a q 0) (a q 1) := fun q hq => by rw [g3' q (by omega), ex_old hq, ex_old hq]
    have lL : X l L < co (a L 0) (a L 1) := by
      rcases lt_cases h with ⟨g1, -⟩ | ⟨p', h1, h2', -, h4⟩
      · rw [ls_length] at g1; omega
      · rw [ls_length, hL] at h2'
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2' with h2' | rfl
        · rw [old p' h2', X_ls] at h4; exact absurd h4 (lt_irrefl _)
        · rwa [X_ls] at h4
    have eL := ex_rec pr hm le_rfl
    rw [show L - (L - r) = r by omega, ex_old h2, ex_old h2] at eL
    -- the column `L` of `l`
    have cL : dp (X l L) = a r 0 + lift a r L m₀ ∧ (m₀ = 1 → L < p) := by
      rcases Nat.eq_or_lt_of_le pL with rfl | q
      · rw [eL.1, eL.2, col_lt] at g4
        rw [col_lt] at lL
        have z1 : ∀ u v, dp (co u v) = u := fun _ _ => rfl
        have z2 : ∀ u v, lb (co u v) = v := fun _ _ => rfl
        simp only [z1, z2] at g4 lL
        have : m₀ = 0 ∨ m₀ = 1 := by omega
        rcases this with rfl | rfl
        · have l0 : lift a r L 0 = 0 := rfl
          have e1 := dep_par I pr
          have e2 := lab_zero I (no 1 (by omega) (by omega))
          rw [l0] at g4 ⊢; omega
        · have l0 : lift a r L 1 = a L 0 - a r 0 := rfl
          have e2 := lab_par I pr
          rw [l0] at g4; omega
      · rw [g3' L q, eL.1]; exact ⟨rfl, fun _ => q⟩
    have cr : X l r = co (a r 0) (a r 1) := old r h2
    have D : dp (X l L) - dp (X l r) = lift a r L m₀ := by
      rw [cL.1, cr]; show a r 0 + _ - a r 0 = _; omega
    have key := ok_idx ok h2 (by omega) (fun q q1 q2 => by rw [cr, old q q2]; exact low q q1 q2) (by
      have : m₀ = 0 ∨ m₀ = 1 := by omega
      rcases this with rfl | rfl
      · left; rw [cL.1, cr]; rfl
      · right
        have l0 : lift a r L 1 = a L 0 - a r 0 := rfl
        have dL : dp (X l L) = a L 0 := by rw [cL.1, l0]; omega
        refine ⟨by rw [dL, cr]; exact d0, by rw [g3' L (cL.2 rfl), eL.2, cr]; rfl, fun q q1 q2 q3 q4 => ?_⟩
        rw [dL, old q q2] at q3
        rw [cr, old q q2]
        have an : Anc a 1 q L := anc1 q2 q3 fun x x1 x2 => by have := q4 x x1 x2; rwa [old q q2, old x x2] at this
        have e1 := pr.2.2 q q2 q1 an
        have e2 := pr.2.1
        show a r 1 < a q 1; omega)
    rw [D] at key
    refine absurd key (not_le.2 (of_idx (p := p - L) ?_ ?_ (fun q hq => ?_) ?_))
    · simp [sh]; omega
    · simp; omega
    · rw [X_sh _ (by simp; omega), X_drop, X_drop, g3' (r + q) (by omega), g3' (L + q) (by omega)]
      have := ex_rec pr hm (show L ≤ L + q by omega)
      rw [show L + q - (L - r) = r + q by omega] at this
      rw [this.1, this.2]; rfl
    · rw [X_sh _ (by simp; omega), X_drop, X_drop, g3' (r + (p - L)) (by omega), show L + (p - L) = p by omega]
      have := ex_rec pr hm pL
      rw [show p - (L - r) = r + (p - L) by omega] at this
      rwa [this.1, this.2] at g4

/-- **A list with `OK` that is not above some standard matrix is a standard matrix.** -/
theorem std_of_ok {l : List Col} (ok : OK l) (A : Mx 2) : Std 2 A → l ≤ ls A → ∃ B, Std 2 B ∧ ls B = l := by
  induction A using (lt_wf 2).induction with
  | _ A ih =>
    intro hA h
    rcases h.eq_or_lt with rfl | h
    · exact ⟨A, hA, rfl⟩
    obtain ⟨n, hn⟩ := step hA ok h
    have ne : A ≠ [] := by rintro rfl; exact absurd h (List.not_lt_nil _)
    exact ih _ (Relation.TransGen.single ⟨ne, n, rfl⟩) (.expand n hA) hn

#print axioms std_inv
#print axioms step
#print axioms std_of_ok

end LogicUnity.CrossRepo.RoadTwo
