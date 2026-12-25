import CommonTrace
import LogicUnity.CrossRepo.QiUnprovable

/-! Not part of our library: this file needs modules of an outside project (hzyhhzy, laver-table-results, `first-row-unprovability`, commit
e293216d), which are only in the sandbox on the T14.

The expansion of matrices as that project defines it (lists of lists, rows of zeros at the bottom cut off) and ours (`PatMat.expand`, columns
`Fin N → ℕ`) are the same operation: `Same.expand`. So a certificate in the sense of that project is one in ours: `certified`. -/
namespace QiOutside

open LogicUnity.CrossRepo LogicUnity.CrossRepo.PatMat LaverZ2Shared Relation

/-- The entry, 0 outside. -/
def val (a : BMS.BMSArray) (p m : ℕ) : ℕ := (a.getD p []).getD m 0

/-- The same matrix, up to rows of zeros at the bottom. -/
structure Same {N : ℕ} (a : BMS.BMSArray) (A : Mx N) (h : ℕ) : Prop where
  le : h ≤ N
  len : a.length = A.length
  high : ∀ p < a.length, (a.getD p []).length = h
  val : ∀ p < a.length, ∀ m, val a p m = ent A p m

theorem greatest_some {n p : ℕ} {f : ℕ → Bool} :
    BMS.greatestBelow? n f = some p ↔ p < n ∧ f p = true ∧ ∀ x, p < x → x < n → f x = false := by
  induction n with
  | zero => simp [BMS.greatestBelow?]
  | succ n ih =>
    rw [BMS.greatestBelow?]
    split_ifs with h
    · constructor
      · rintro e; cases e; exact ⟨by omega, h, fun x _ _ => by omega⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_ge p n with l | l
        · rw [h3 n l (by omega)] at h; simp at h
        · rw [show p = n by omega]
    · rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, h2, fun x hx hn => ?_⟩
        rcases Nat.lt_or_ge x n with l | l
        · exact h3 x hx l
        · rw [show x = n by omega]; simpa using h
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2, fun x hx hn => h3 x hx (by omega)⟩
        rcases Nat.lt_or_ge p n with l | l
        · exact l
        · rw [show p = n by omega] at h2; exact absurd h2 h

theorem greatest_none {n : ℕ} {f : ℕ → Bool} : BMS.greatestBelow? n f = none ↔ ∀ x < n, f x = false := by
  constructor
  · intro h x hx
    by_contra no
    induction n with
    | zero => omega
    | succ n ih =>
      rw [BMS.greatestBelow?] at h
      split_ifs at h with c
      refine ih h ?_
      rcases Nat.lt_or_ge x n with l | l
      · exact l
      · rw [show x = n by omega] at no; exact absurd (by simpa using no) c
  · intro h
    cases e : BMS.greatestBelow? n f with
    | none => rfl
    | some p => obtain ⟨h1, h2, _⟩ := greatest_some.1 e; rw [h p h1] at h2; simp at h2

theorem mem_chain {F : ℕ → Option ℕ} (dec : ∀ c p, F c = some p → p < c) : ∀ fuel c x, c ≤ fuel →
    (x ∈ BMS.ancestorChain F c fuel ↔ TransGen (fun p c => F c = some p) x c) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c x hc
    simp only [BMS.ancestorChain, List.not_mem_nil, false_iff]
    intro h
    have : ∃ p, F c = some p := by cases h with | single h => exact ⟨_, h⟩ | tail _ h => exact ⟨_, h⟩
    obtain ⟨p, hp⟩ := this
    have := dec _ _ hp; omega
  | succ fuel ih =>
    intro c x hc
    rw [BMS.ancestorChain]
    cases e : F c with
    | none =>
      simp only [List.not_mem_nil, false_iff]
      intro h
      cases h with
      | single h => rw [e] at h; simp at h
      | tail _ h => rw [e] at h; simp at h
    | some p =>
      have := dec _ _ e
      simp only [List.mem_cons, ih p x (by omega)]
      constructor
      · rintro (rfl | h)
        · exact .single e
        · exact h.tail e
      · intro h
        cases h with
        | single h => rw [e] at h; cases h; exact .inl rfl
        | tail h1 h => rw [e] at h; cases h; exact .inr h1

variable {N : ℕ} {a : BMS.BMSArray} {A : Mx N} {h : ℕ}

theorem Same.entry (S : Same a A h) {p m : ℕ} (hp : p < a.length) : BMS.entry? a p m = if m < h then some (ent A p m) else none := by
  have e1 := S.high p hp
  have e2 := S.val p hp m
  simp only [QiOutside.val, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at e1 e2
  simp only [BMS.entry?, List.getElem?_eq_getElem hp, Option.bind_some]
  split_ifs with hm
  · rw [List.getElem?_eq_getElem (by omega)] at e2 ⊢
    simpa using e2
  · exact List.getElem?_eq_none (by omega)

theorem Same.zero (S : Same a A h) {p m : ℕ} (hp : p < a.length) (hm : h ≤ m) : ent A p m = 0 := by
  have := S.val p hp m
  rw [← this, QiOutside.val, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [S.high p hp]; exact hm)]; rfl

/-- Their parent is ours. -/
theorem Same.parent (S : Same a A h) : ∀ (r : ℕ) {t p : ℕ}, t < a.length → (BMS.parent r a t = some p ↔ r < h ∧ Par (ent A) r p t) := by
  intro r
  induction r with
  | zero =>
    intro t p ht
    rw [BMS.parent, if_pos ht, greatest_some]
    have key : ∀ x < t, (match BMS.entry? a x 0, BMS.entry? a t 0 with | some l, some r => decide (l < r) | _, _ => false) = true ↔
        0 < h ∧ ent A x 0 < ent A t 0 := by
      intro x hx
      rw [S.entry (by omega), S.entry ht]
      split_ifs with c <;> simp [c]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h2 := (key p h1).1 h2
      refine ⟨h2.1, h1, h2.2, fun x hx hp _ => ?_⟩
      by_contra no
      exact absurd ((h3 x hp hx).symm.trans ((key x hx).2 ⟨h2.1, by omega⟩)) (by decide)
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h1, (key p h1).2 ⟨h0, h2⟩, fun x hp hx => ?_⟩
      have := h3 x hx hp hx
      refine Bool.eq_false_iff.2 fun no => ?_
      have := ((key x hx).1 no).2; omega
  | succ r ih =>
    intro t p ht
    have dec : ∀ c p, BMS.parent r a c = some p → p < c := by
      intro c p e
      have hc : c < a.length := by
        by_contra no
        cases r <;> rw [BMS.parent, if_neg no] at e <;> simp at e
      exact ((ih hc).1 e).2.1.lt
    have anc : ∀ x, r < h → ((BMS.ancestorChain (BMS.parent r a) t t).contains x = true ↔ Anc (ent A) (r + 1) x t) := by
      intro x hr
      rw [List.contains_iff_mem, mem_chain dec t t x le_rfl, anc_iff_transGen]
      constructor
      · intro g
        have : ∀ c, c < a.length → TransGen (fun p c => BMS.parent r a c = some p) x c → TransGen (Par (ent A) r) x c := by
          intro c hc g
          induction g with
          | single e => exact .single ((ih hc).1 e).2
          | tail _ e ih2 => exact .tail (ih2 (by have := dec _ _ e; omega)) ((ih hc).1 e).2
        exact this t ht g
      · intro g
        have : ∀ c, c < a.length → TransGen (Par (ent A) r) x c → TransGen (fun p c => BMS.parent r a c = some p) x c := by
          intro c hc g
          induction g with
          | single e => exact .single ((ih hc).2 ⟨hr, e⟩)
          | tail _ e ih2 => exact .tail (ih2 (by have := e.1.lt; omega)) ((ih hc).2 ⟨hr, e⟩)
        exact this t ht g
    rw [BMS.parent, if_pos ht]
    simp only
    rw [greatest_some]
    have key : ∀ x < t, ((BMS.ancestorChain (BMS.parent r a) t t).contains x &&
        (match BMS.entry? a x (r + 1), BMS.entry? a t (r + 1) with | some l, some r => decide (l < r) | _, _ => false)) = true ↔
        r + 1 < h ∧ Anc (ent A) (r + 1) x t ∧ ent A x (r + 1) < ent A t (r + 1) := by
      intro x hx
      rw [S.entry (by omega), S.entry ht, Bool.and_eq_true]
      split_ifs with c
      · rw [anc x (by omega)]; simp [c]
      · simp [c]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h2 := (key p h1).1 h2
      refine ⟨h2.1, h2.2.1, h2.2.2, fun x hx hp ha => ?_⟩
      by_contra no
      exact absurd ((h3 x hp hx).symm.trans ((key x hx).2 ⟨h2.1, ha, by omega⟩)) (by decide)
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h1.lt, (key p h1.lt).2 ⟨h0, h1, h2⟩, fun x hp hx => ?_⟩
      refine Bool.eq_false_iff.2 fun no => ?_
      have := (key x hx).1 no
      have := h3 x hx hp this.2.1; omega

theorem Same.isAncestor (S : Same a A h) {r x t : ℕ} (hr : r < h) (ht : t < a.length) :
    BMS.isAncestor a r x t = true ↔ Anc (ent A) (r + 1) x t := by
  have dec : ∀ c p, BMS.parent r a c = some p → p < c := by
    intro c p e
    have hc : c < a.length := by
      by_contra no
      cases r <;> rw [BMS.parent, if_neg no] at e <;> simp at e
    exact ((S.parent r hc).1 e).2.1.lt
  rw [BMS.isAncestor, List.contains_iff_mem, mem_chain dec t t x le_rfl, anc_iff_transGen]
  constructor
  · intro g
    have : ∀ c, c < a.length → TransGen (fun p c => BMS.parent r a c = some p) x c → TransGen (Par (ent A) r) x c := by
      intro c hc g
      induction g with
      | single e => exact .single ((S.parent r hc).1 e).2
      | tail _ e ih2 => exact .tail (ih2 (by have := dec _ _ e; omega)) ((S.parent r hc).1 e).2
    exact this t ht g
  · intro g
    have : ∀ c, c < a.length → TransGen (Par (ent A) r) x c → TransGen (fun p c => BMS.parent r a c = some p) x c := by
      intro c hc g
      induction g with
      | single e => exact .single ((S.parent r hc).2 ⟨hr, e⟩)
      | tail _ e ih2 => exact .tail (ih2 (by have := e.1.lt; omega)) ((S.parent r hc).2 ⟨hr, e⟩)
    exact this t ht g

/-- Their bad root is ours. -/
theorem Same.root (S : Same a A h) {L : ℕ} (hL : a.length = L + 1) :
    (BMS.maximalParentRow a = none ∧ root (ent A) L N = none) ∨
    ∃ m₀ r, BMS.maximalParentRow a = some m₀ ∧ BMS.parent m₀ a L = some r ∧ root (ent A) L N = some (m₀, r) ∧ m₀ < h ∧ r < L := by
  have hh : (a[L]?.map List.length).getD 0 = h := by
    have := S.high L (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getElem?_eq_getElem (by omega)]; simpa using this
  have low : ∀ {m i}, Par (ent A) m i L → m < h := fun {m i} p => by
    by_contra no
    have := p.2.1; rw [S.zero (p := L) (by omega) (by omega)] at this; omega
  have mp : BMS.maximalParentRow a = BMS.greatestBelow? h fun r => (BMS.parent r a L).isSome := by
    rw [BMS.maximalParentRow, hL]; simp only [hh]
  rw [mp]
  cases e : PatMat.root (ent A) L N with
  | none =>
    refine .inl ⟨greatest_none.2 fun x hx => ?_, rfl⟩
    cases e2 : BMS.parent x a L with
    | none => rfl
    | some i => exact absurd ((S.parent x (by omega)).1 e2).2 (root_none e x (by have := S.le; omega) i)
  | some q =>
    obtain ⟨m₀, r⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := root_some e
    simp only at h1 h2 h3 h4
    have p := (S.parent m₀ (by omega)).2 ⟨low h3, h3⟩
    refine .inr ⟨m₀, r, greatest_some.2 ⟨low h3, by rw [p]; rfl, fun x hx hh => ?_⟩, p, rfl, low h3, h2⟩
    cases e2 : BMS.parent x a L with
    | none => rfl
    | some i => exact absurd ((S.parent x (by omega)).1 e2).2 (h4 x hx (by have := S.le; omega) i)

theorem flat_get {α : Type*} {F : ℕ → List α} {d : ℕ} (hd : 0 < d) (hF : ∀ t, (F t).length = d) (n : ℕ) :
    ((List.range n).flatMap F).length = n * d ∧ ∀ p < n * d, ((List.range n).flatMap F)[p]? = (F (p / d))[p % d]? := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨l, ih⟩ := ih
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by rw [List.length_append, l, hF]; ring, fun p hp => ?_⟩
    rcases Nat.lt_or_ge p (n * d) with c | c
    · rw [List.getElem?_append_left (by omega), ih p c]
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le c
      have hq : q < d := by rw [Nat.succ_mul] at hp; omega
      rw [List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_div_right _ _ hd,
        Nat.div_eq_of_lt hq, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem trim (c : List ℕ) {k : ℕ} (hk : BMS.supportHeight c ≤ k) (m : ℕ) : (c.take k).getD m 0 = c.getD m 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs with hm
  · rfl
  · cases e : c[m]? with
    | none => rfl
    | some v =>
      by_cases v0 : v = 0
      · simp [v0]
      · have := BMS.row_lt_supportHeight_of_getElem?_eq_some c m v e v0; omega

theorem support_le (a : BMS.BMSArray) {c : List ℕ} (hc : c ∈ a) : BMS.supportHeight c ≤ BMS.trimHeight a := by
  have mono : ∀ (l : BMS.BMSArray) (x : ℕ), x ≤ l.foldl (fun r c => max r (BMS.supportHeight c)) x := by
    intro l
    induction l with
    | nil => exact fun _ => le_rfl
    | cons b l ih => exact fun x => (le_max_left _ _).trans (ih _)
  have : ∀ (l : BMS.BMSArray) (x : ℕ), c ∈ l → BMS.supportHeight c ≤ l.foldl (fun r c => max r (BMS.supportHeight c)) x := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons b l ih =>
      intro x h
      rcases List.mem_cons.1 h with rfl | h
      · exact (le_max_right _ _).trans (mono l _)
      · exact ih _ h
  exact this a 0 hc

theorem Same.trim (S : Same a A h) : ∃ h', Same (BMS.trimZeroRows a) A h' := by
  have get : ∀ p < a.length, (BMS.trimZeroRows a).getD p [] = (a.getD p []).take (BMS.trimHeight a) := fun p hp => by
    simp [BMS.trimZeroRows, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  have len : (BMS.trimZeroRows a).length = a.length := by simp [BMS.trimZeroRows]
  refine ⟨min (BMS.trimHeight a) h, (min_le_right _ _).trans S.le, len.trans S.len, fun p hp => ?_, fun p hp m => ?_⟩
  · rw [len] at hp; rw [get p hp, List.length_take, S.high p hp]
  · rw [len] at hp
    rw [QiOutside.val, get p hp, QiOutside.trim _ (support_le a (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp)), ← S.val p hp m]; rfl

theorem ent_dropLast {A : Mx N} {p m : ℕ} (hp : p < A.length - 1) : ent A.dropLast p m = ent A p m := by
  unfold ent; split_ifs with hm
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_dropLast, if_pos hp]
  · rfl

theorem ent_map {n p m : ℕ} (hp : p < n) (hm : m < N) (F : ℕ → ℕ → ℕ) :
    ent ((List.range n).map fun p (m : Fin N) => F p m) p m = F p m := by
  simp [ent, hm, List.getD_eq_getElem?_getD, hp]

/-- **One expansion.** -/
theorem Same.expand (S : Same a A h) (ne : a ≠ []) (n : ℕ) : ∃ h', Same (BMS.expand a n) (PatMat.expand A n) h' := by
  obtain ⟨L, hL⟩ : ∃ L, a.length = L + 1 := ⟨a.length - 1, by have := List.length_pos_iff.2 ne; omega⟩
  have AL : A.length - 1 = L := by rw [← S.len, hL]; rfl
  suffices h : Same (BMS.expandRaw a n) (PatMat.expand A n) h from h.trim
  have raw : BMS.expandRaw a n = match BMS.maximalParentRow a with
      | none => a.take L
      | some m₀ => match BMS.parent m₀ a L with
        | none => a.take L
        | some c => a.take c ++ (List.range (n + 1)).flatMap fun t =>
            BMS.copyBlock a (BMS.slice a c (L - c)) m₀ c t (a[L]?.getD []) := by
    rw [BMS.expandRaw, hL]; rfl
  rw [raw, PatMat.expand, AL]
  rcases S.root hL with ⟨e1, e2⟩ | ⟨m₀, r, e1, e2, e3, mh, rL⟩
  · rw [e1, e2]
    have lt : (a.take L).length = L := by rw [List.length_take]; omega
    have get : ∀ p < L, (a.take L).getD p [] = a.getD p [] := fun p hp => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hp, ← List.getD_eq_getElem?_getD]
    refine ⟨S.le, by simp [lt, AL], fun p hp => ?_, fun p hp m => ?_⟩
    · rw [lt] at hp; rw [get p hp]; exact S.high p (by omega)
    · rw [lt] at hp
      show ((a.take L).getD p []).getD m 0 = _
      rw [get p hp, ent_dropLast (by omega)]; exact S.val p (by omega) m
  · rw [e1, e3]
    simp only [e2]
    set d := L - r with hd
    have d0 : 0 < d := by omega
    set block := BMS.slice a r d
    have bl : block.length = d := by simp [block, BMS.slice]; omega
    have bg : ∀ j < d, block[j]? = a[r + j]? := fun j hj => by
      simp [block, BMS.slice, hj, List.getElem?_drop]
    set F := fun t => BMS.copyBlock a block m₀ r t (a[L]?.getD []) with hF
    have Fl : ∀ t, (F t).length = d := fun t => by simp [F, BMS.copyBlock, bl]
    obtain ⟨fl, fg⟩ := flat_get d0 Fl (n + 1)
    have tl : (a.take r).length = r := by rw [List.length_take]; omega
    have col : ∀ t j, j < d → ((F t).getD j []).length = h ∧ ∀ m, ((F t).getD j []).getD m 0 =
        ent A (r + j) m + if m < m₀ ∧ (j = 0 ∨ Anc (ent A) (m + 1) r (r + j)) then t * (ent A L m - ent A r m) else 0 := by
      intro t j hj
      have rj : r + j < a.length := by omega
      have hc : (F t).getD j [] = (a[r + j]).mapIdx fun row value =>
          if BMS.ascending a m₀ r j row then
            match (block.head?.getD [])[row]?, (a[L]?.getD [])[row]? with
            | some f, some l => value + t * (l - f)
            | _, _ => value
          else value := by
        simp only [F, BMS.copyBlock, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, bg j hj, List.getElem?_eq_getElem rj,
          Option.map_some, Option.getD_some]
        rfl
      have hr := S.high (r + j) rj
      have hv := S.val (r + j) rj
      simp only [QiOutside.val, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem rj, Option.getD_some] at hr hv
      refine ⟨by rw [hc, List.length_mapIdx, hr], fun m => ?_⟩
      rw [hc, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
      rcases Nat.lt_or_ge m h with hm | hm
      · have first : (block.head?.getD [])[m]? = some (ent A r m) := by
          have := S.entry (p := r) (m := m) (by omega)
          rw [if_pos hm] at this
          rw [List.head?_eq_getElem?, bg 0 d0, Nat.add_zero, List.getElem?_eq_getElem (show r < a.length by omega)]
          simpa [BMS.entry?, List.getElem?_eq_getElem (show r < a.length by omega)] using this
        have last : (a[L]?.getD [])[m]? = some (ent A L m) := by
          have := S.entry (p := L) (m := m) (by omega)
          rw [if_pos hm] at this
          rw [List.getElem?_eq_getElem (show L < a.length by omega)]
          simpa [BMS.entry?, List.getElem?_eq_getElem (show L < a.length by omega)] using this
        have own := hv m
        rw [List.getElem?_eq_getElem (show m < (a[r + j]).length by omega)] at own ⊢
        simp only [Option.getD_some] at own
        simp only [Option.map_some, Option.getD_some, first, last, own]
        have asc : BMS.ascending a m₀ r j m = true ↔ m < m₀ ∧ (j = 0 ∨ Anc (ent A) (m + 1) r (r + j)) := by
          simp only [BMS.ascending, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, S.isAncestor hm rj]
        by_cases c : BMS.ascending a m₀ r j m = true
        · rw [if_pos c, if_pos (asc.1 c)]
        · rw [if_neg c, if_neg (fun x => c (asc.2 x))]; rfl
      · rw [List.getElem?_eq_none (show (a[r + j]).length ≤ m by omega), if_neg (by omega), S.zero rj hm]; rfl
    have total : (a.take r ++ (List.range (n + 1)).flatMap F).length = r + (n + 1) * d := by rw [List.length_append, tl, fl]
    have get : ∀ p, r ≤ p → p < r + (n + 1) * d →
        (a.take r ++ (List.range (n + 1)).flatMap F).getD p [] = (F ((p - r) / d)).getD ((p - r) % d) [] := fun p h1 h2 => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), tl, fg _ (by omega), ← List.getD_eq_getElem?_getD]
    have getl : ∀ p < r, (a.take r ++ (List.range (n + 1)).flatMap F).getD p [] = a.getD p [] := fun p hp => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_take, if_pos hp, ← List.getD_eq_getElem?_getD]
    refine ⟨S.le, by simp [total], fun p hp => ?_, fun p hp m => ?_⟩
    · rw [total] at hp
      rcases Nat.lt_or_ge p r with c | c
      · rw [getl p c]; exact S.high p (by omega)
      · rw [get p c hp]; exact (col _ _ (Nat.mod_lt _ d0)).1
    · rw [total] at hp
      show (List.getD _ p []).getD m 0 = _
      have right : ent ((List.range (r + (n + 1) * d)).map fun p (m : Fin N) => Ex (ent A) r L m₀ p m) p m = Ex (ent A) r L m₀ p m := by
        rcases Nat.lt_or_ge m N with hm | hm
        · exact ent_map hp hm _
        · have z : ∀ q, ent A q m = 0 := fun q => by simp [ent, Nat.not_lt.2 hm]
          rw [ent, dif_neg (by omega), Ex]
          split_ifs with c1 c2 <;> simp [z]
      rw [right, Ex]
      rcases Nat.lt_or_ge p r with c | c
      · rw [if_pos c, getl p c]; exact S.val p (by omega) m
      · rw [if_neg (by omega), get p c hp, (col _ _ (Nat.mod_lt _ d0)).2 m]

theorem Same.ne (S : Same a A h) (ne : a ≠ []) : A ≠ [] := by
  rintro rfl; exact ne (List.length_eq_zero_iff.1 S.len)

theorem Same.block {K : ℕ} {b : BMS.BMSArray} (B : Block K a b) : ∀ {A : Mx N} {h : ℕ}, Same a A h →
    ∃ (B : Mx N) (h' : ℕ), Same b B h' ∧ QiUnprovable.BlockN K A B := by
  induction B with
  | one a i ne iK =>
    intro A h S
    obtain ⟨h', S'⟩ := S.expand ne i
    exact ⟨_, h', S', .single ⟨S.ne ne, i, iK, rfl⟩⟩
  | trans _ _ ih1 ih2 =>
    intro A h S
    obtain ⟨B, _, S1, B1⟩ := ih1 S
    obtain ⟨C, h2, S2, B2⟩ := ih2 S1
    exact ⟨C, h2, S2, B1.trans B2⟩

theorem Same.walk {n L : ℕ} (S : Same a A h) {q : BMS.BMSArray × ℕ} (W : Walk (a, n) q L) :
    ∃ (B : Mx N) (h' : ℕ), Same q.1 B h' ∧ QiUnprovable.WalkN A n B q.2 L := by
  induction W with
  | start => exact ⟨A, h, S, .start⟩
  | extend _ B h1 h2 h3 ih =>
    obtain ⟨C, _, S1, W1⟩ := ih
    obtain ⟨D, h', S2, B2⟩ := Same.block B S1
    exact ⟨D, h', S2, .extend W1 B2 h1 h2 h3⟩

theorem seed_same (H : ℕ) : Same (BMS.seed H) (PatMat.chain H 1) H := by
  refine ⟨le_rfl, rfl, fun p hp => ?_, fun p hp m => ?_⟩
  · have : p = 0 ∨ p = 1 := by simp [BMS.seed] at hp; omega
    rcases this with rfl | rfl <;> simp [BMS.seed]
  · have : p = 0 ∨ p = 1 := by simp [BMS.seed] at hp; omega
    rcases this with rfl | rfl <;> by_cases hm : m < H <;>
      simp [BMS.seed, QiOutside.val, ent, PatMat.chain, hm, List.range_succ]

/-- **A certificate of theirs is one of ours.** -/
theorem certified {R : ℕ → ℕ → Prop} {u : ℕ → ℕ} (h : LaverZ2Shared.Certified R u) : QiUnprovable.CertifiedN R u := by
  obtain ⟨V, d, C, h⟩ := h
  obtain ⟨h', S⟩ := (seed_same (V + 3)).expand (by simp [BMS.seed]) (d + 1)
  refine ⟨V + 3, PatMat.expand (PatMat.chain (V + 3) 1) (d + 1), C, fun n hn a L h1 h2 => ?_⟩
  obtain ⟨b, y, W⟩ := h n hn a L h1 h2
  obtain ⟨B, _, _, W⟩ := S.walk W
  exact ⟨B, y, W⟩

end QiOutside

#print axioms QiOutside.certified
