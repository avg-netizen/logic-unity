import LogicUnity.CrossRepo.FiniteArityVeblenCode

/-! # The comparison `less` of `FiniteArityVeblenCode` is a strict linear order, by syntax

`FiniteArityVeblenCode.less_spec` proves `less` correct through `Ordinal` values. Here
irreflexivity, asymmetry, trichotomy and transitivity of `less` on `valid` codes are proved
by induction on the size of the codes alone: no `eval`, no ordinal. This is the form an
RCA₀ reading of the lower bounds needs.

The atom–atom clause of `less` is first put into a uniform shape (`char_lt`, `char_gt`):
pad both coordinate lists with leading zeros to a common length `N`; at the first index
`k` where they differ, if the left entry is `less` the right one, `A < B` iff every left
coordinate after `k`, and the left argument, is below `B`; otherwise `A < B` iff `A` is
below or equal to some right coordinate after `k` or the right argument. The exact test
`efun` drops out on valid codes, because a component of a valid code is below it. -/
namespace LogicUnity.CrossRepo.FiniteArityVeblenOrder

open LogicUnity.CrossRepo.FiniteArityVeblenCode

/-! ## Unfolding -/

theorem less_zero_right (a : Code) : less a .zero = false := by
  cases a <;> simp [less]

theorem less_zero_left {a : Code} (h : a ≠ .zero) : less .zero a = true := by
  cases a with
  | zero => exact (h rfl).elim
  | atom => simp [less]
  | node => simp [less]

theorem less_atom_same (M : List Code) (y x : Code) :
    less (.atom M y) (.atom M x) = less y x := by
  rw [less, if_pos rfl]

theorem less_node_atom (e r : Code) (n : ℕ) (l : List Code) (x : Code) :
    less (.node e n r) (.atom l x) = less e (.atom l x) := by
  rw [less]

theorem less_atom_node (l : List Code) (x e r : Code) (c : ℕ) :
    less (.atom l x) (.node e c r) = true ↔
      less (.atom l x) e = true ∨ (Code.atom l x = e ∧ (1 < c ∨ (1 = c ∧ r ≠ .zero))) := by
  rw [less]; simp

theorem less_node_node (e r f s : Code) (n m : ℕ) :
    less (.node e n r) (.node f m s) = true ↔
      less e f = true ∨ (e = f ∧ (n < m ∨ (n = m ∧ less r s = true))) := by
  rw [less]; simp

/-- Irreflexivity, on all codes. -/
theorem less_irrefl : ∀ a : Code, less a a = false
  | .zero => by simp [less]
  | .atom M y => by rw [less_atom_same]; exact less_irrefl y
  | .node e n r => by
    have h1 := less_irrefl e
    have h2 := less_irrefl r
    rw [less]; simp [h1, h2]

/-! ## Validity -/

theorem valid_atom {l : List Code} {x : Code} :
    valid (.atom l x) = true ↔ (∀ c ∈ l, valid c = true) ∧ valid x = true ∧ headOK l ∧
      (∀ c ∈ l, less c (.atom l x) = true) ∧ less x (.atom l x) = true := by
  rw [valid]
  simp only [Bool.and_eq_true, List.all_eq_true, headOKb_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨fun c hc => h1 ⟨c, hc⟩ (by simp), h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨fun c _ => h1 c.1 c.2, h2⟩, h3⟩, h4⟩, h5⟩

theorem valid_node {e r : Code} {n : ℕ} :
    valid (.node e n r) = true ↔ valid e = true ∧ valid r = true ∧ 0 < n ∧
      less r (power e) = true ∧ ¬(e.IsAtom ∧ n = 1 ∧ r = .zero) := by
  rw [valid]
  have a : (e.isAtom && decide (n = 1 ∧ r = .zero)) = true ↔ e.IsAtom ∧ n = 1 ∧ r = .zero := by
    simp only [Bool.and_eq_true, isAtom_iff, decide_eq_true_eq]
  have no : (e.isAtom && decide (n = 1 ∧ r = .zero)) = false ↔ ¬(e.IsAtom ∧ n = 1 ∧ r = .zero) :=
    Bool.eq_false_iff.trans a.not
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', no]
  tauto

theorem valid_zero : valid .zero = true := by simp [valid]

/-! ## The raw atom–atom clause -/

section raw
variable {M L : List Code} {y x : Code}

theorem less_atom_short (hML : M ≠ L) (h : M.length < L.length) :
    less (.atom M y) (.atom L x) = true ↔
      (∀ m ∈ M, less m (.atom L x) = true) ∧ less y (.atom L x) = true := by
  have hc : cut M L = 0 := by simp [cut, h.ne]
  rw [less, if_neg hML, if_pos (by simp [h]), hc, List.drop_zero]
  simp [List.all_eq_true]

theorem less_atom_long (h : L.length < M.length) :
    less (.atom M y) (.atom L x) = true ↔
      (∃ d ∈ L, less (.atom M y) d = true) ∨ less (.atom M y) x = true ∨
        ((.atom M y ∈ L ∨ x = .atom M y) ∧ efun (.atom M y) L x = false) := by
  have hML : M ≠ L := fun e => by subst e; omega
  have hc : cut M L = 0 := by simp [cut, h.ne']
  have n1 : ¬ M.length < L.length := by omega
  have n2 : M.length ≠ L.length := by omega
  rw [less, if_neg hML, if_neg (by simp [n1, n2]), hc, List.drop_zero]
  simp [List.any_eq_true, or_assoc]

theorem less_atom_same_len (hl : M.length = L.length) {i : ℕ} (hi : firstDiff M L = some i)
    (h1 : i < M.length) (h2 : i < L.length) :
    (less M[i] L[i] = true → (less (.atom M y) (.atom L x) = true ↔
      (∀ m ∈ M.drop (i+1), less m (.atom L x) = true) ∧ less y (.atom L x) = true)) ∧
    (less M[i] L[i] = false → (less (.atom M y) (.atom L x) = true ↔
      (∃ d ∈ L.drop (i+1), less (.atom M y) d = true) ∨ less (.atom M y) x = true ∨
        ((.atom M y ∈ L.drop (i+1) ∨ x = .atom M y) ∧
          efun (.atom M y) (L.drop (i+1)) x = false))) := by
  obtain ⟨_, _, _, hne⟩ := firstDiff_some hi
  have hML : M ≠ L := fun e => by subst e; exact hne rfl
  have hc : cut M L = i + 1 := by simp [cut, hl, hi]
  constructor
  · intro lt
    rw [less, if_neg hML]
    simp [hi, hl, h2, lt, hc, List.all_eq_true]
  · intro nlt
    rw [less, if_neg hML]
    simp [hi, hl, h2, nlt, hc, List.any_eq_true, or_assoc]

end raw


/-! ## The padded frame -/

/-- Pad a coordinate list with leading zeros to length `N`. -/
def pad (N : ℕ) (M : List Code) : List Code := List.replicate (N - M.length) .zero ++ M

/-- Entry `t` of a list, `zero` out of range. -/
def gp (P : List Code) (t : ℕ) : Code := P.getD t .zero

/-- `k` is the first index below `N` at which `P` and `Q` differ. -/
def FD (N : ℕ) (P Q : List Code) (k : ℕ) : Prop :=
  k < N ∧ (∀ t < k, gp P t = gp Q t) ∧ gp P k ≠ gp Q k

theorem pad_length {N : ℕ} {M : List Code} (h : M.length ≤ N) : (pad N M).length = N := by
  simp [pad]; omega

theorem gp_pad_lt {N t : ℕ} {M : List Code} (h : t < N - M.length) : gp (pad N M) t = .zero := by
  unfold gp pad
  rw [List.getD_append _ _ _ _ (by simpa using h)]
  simp [h]

theorem gp_pad_ge {N t : ℕ} {M : List Code} (h : N - M.length ≤ t) :
    gp (pad N M) t = gp M (t - (N - M.length)) := by
  unfold gp pad
  rw [List.getD_append_right _ _ _ _ (by simpa using h)]
  simp

theorem gp_mem {M : List Code} {j : ℕ} (h : j < M.length) : gp M j ∈ M := by
  unfold gp
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem fd_unique {N : ℕ} {P Q : List Code} {k k' : ℕ} (h : FD N P Q k) (h' : FD N P Q k') :
    k = k' := by
  rcases lt_trichotomy k k' with lt | eq | gt
  · exact (h.2.2 (h'.2.1 k lt)).elim
  · exact eq
  · exact (h'.2.2 (h.2.1 k' gt)).elim

theorem fd_symm {N : ℕ} {P Q : List Code} {k : ℕ} (h : FD N P Q k) : FD N Q P k :=
  ⟨h.1, fun t ht => (h.2.1 t ht).symm, fun e => h.2.2 e.symm⟩

theorem mem_drop_iff {P : List Code} {k : ℕ} {c : Code} :
    c ∈ P.drop (k+1) ↔ ∃ t, k < t ∧ t < P.length ∧ gp P t = c := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_drop] at hi
    refine ⟨k + 1 + i, by omega, by omega, ?_⟩
    unfold gp
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_drop]
  · rintro ⟨t, kt, tl, rfl⟩
    refine ⟨t - (k+1), by simp; omega, ?_⟩
    unfold gp
    rw [List.getD_eq_getElem _ _ tl, List.getElem_drop]
    congr 1; omega

theorem exists_fd {N : ℕ} {P Q : List Code} (hP : P.length = N) (hQ : Q.length = N) (ne : P ≠ Q) :
    ∃ k, FD N P Q k := by
  classical
  have ex : ∃ t, t < N ∧ gp P t ≠ gp Q t := by
    by_contra h
    push Not at h
    apply ne
    apply List.ext_getElem (hP.trans hQ.symm)
    intro t h1 h2
    have := h t (hP ▸ h1)
    unfold gp at this
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, fun t ht => ?_, (Nat.find_spec ex).2⟩
  by_contra h
  exact Nat.find_min ex ht ⟨ht.trans (Nat.find_spec ex).1, h⟩

theorem head_ne {L : List Code} (h : headOK L) (pos : 0 < L.length) : gp L 0 ≠ .zero := by
  cases L with
  | nil => exact h.elim
  | cons a L => exact h

/-- Padded lists with nonzero heads are equal only if the lists are. -/
theorem pad_inj {N : ℕ} {M L : List Code} (hM : headOK M) (hL : headOK L)
    (h1 : M.length ≤ N) (h2 : L.length ≤ N) (e : pad N M = pad N L) : M = L := by
  have lenM : 0 < M.length := by cases M with | nil => exact hM.elim | cons => simp
  have lenL : 0 < L.length := by cases L with | nil => exact hL.elim | cons => simp
  rcases lt_trichotomy M.length L.length with lt | eq | gt
  · exfalso
    have a := gp_pad_lt (N := N) (M := M) (t := N - L.length) (by omega)
    have b := gp_pad_ge (N := N) (M := L) (t := N - L.length) le_rfl
    rw [Nat.sub_self] at b
    rw [e, b] at a
    exact head_ne hL lenL a
  · unfold pad at e
    rw [eq] at e
    exact List.append_cancel_left e
  · exfalso
    have a := gp_pad_lt (N := N) (M := L) (t := N - M.length) (by omega)
    have b := gp_pad_ge (N := N) (M := M) (t := N - M.length) le_rfl
    rw [Nat.sub_self] at b
    rw [← e, b] at a
    exact head_ne hM lenM a

theorem pad_drop_short {N k : ℕ} {M : List Code} (h : k + 1 ≤ N - M.length) :
    (pad N M).drop (k+1) = List.replicate (N - M.length - (k+1)) .zero ++ M := by
  unfold pad
  rw [List.drop_append_of_le_length (by simpa using h), List.drop_replicate]

theorem pad_drop_eq {N i : ℕ} {M : List Code} :
    (pad N M).drop (N - M.length + i + 1) = M.drop (i+1) := by
  unfold pad
  have : N - M.length + i + 1 = (List.replicate (N - M.length) Code.zero).length + (i+1) := by
    simp; omega
  rw [this, List.drop_append]
  simp

/-! ## The uniform characterization of the atom–atom clause -/

theorem r3_reduce {A B x : Code} {D D' : List Code} (hA : A ≠ .zero)
    (hD : ∀ d ∈ D', d ∈ D ∨ d = .zero) (hD' : ∀ d ∈ D, d ∈ D')
    (vB : ∀ d ∈ D, less d B = true) (vx : less x B = true)
    (raw : less A B = true ↔ (∃ d ∈ D, less A d = true) ∨ less A x = true ∨
      ((A ∈ D ∨ x = A) ∧ efun A D x = false)) :
    less A B = true ↔ (∃ d ∈ D', less A d = true ∨ d = A) ∨ less A x = true ∨ x = A := by
  constructor
  · intro h
    rcases raw.1 h with ⟨d, hd, lt⟩ | lt | ⟨hm | hx, -⟩
    · exact Or.inl ⟨d, hD' d hd, Or.inl lt⟩
    · exact Or.inr (Or.inl lt)
    · exact Or.inl ⟨A, hD' A hm, Or.inr rfl⟩
    · exact Or.inr (Or.inr hx)
  · rintro (⟨d, hd, lt | rfl⟩ | lt | rfl)
    · rcases hD d hd with hd | rfl
      · exact raw.2 (Or.inl ⟨d, hd, lt⟩)
      · rw [less_zero_right] at lt; exact absurd lt (by simp)
    · rcases hD d hd with hd | rfl
      · exact vB d hd
      · exact (hA rfl).elim
    · exact raw.2 (Or.inr (Or.inl lt))
    · exact vx

section char
variable {N : ℕ} {M L : List Code} {y x : Code}

theorem mem_rep_append {n : ℕ} {D : List Code} {d : Code} (h : d ∈ List.replicate n .zero ++ D) :
    d ∈ D ∨ d = .zero := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inr (List.mem_replicate.1 h).2
  · exact Or.inl h

theorem all_rep_append {n : ℕ} {D : List Code} {B : Code} (hB : B ≠ .zero) :
    (∀ m ∈ List.replicate n .zero ++ D, less m B = true) ↔ ∀ m ∈ D, less m B = true := by
  constructor
  · intro h m hm; exact h m (List.mem_append_right _ hm)
  · intro h m hm
    rcases mem_rep_append hm with hm | rfl
    · exact h m hm
    · exact less_zero_left hB

/-- **The uniform shape of the atom–atom clause** on valid atoms, at the first difference
`k` of the padded coordinate lists. -/
theorem char (hA : valid (.atom M y) = true) (hB : valid (.atom L x) = true)
    (hM : M.length ≤ N) (hL : L.length ≤ N) {k : ℕ} (hk : FD N (pad N M) (pad N L) k) :
    (less (gp (pad N M) k) (gp (pad N L) k) = true →
      (less (.atom M y) (.atom L x) = true ↔
        (∀ m ∈ (pad N M).drop (k+1), less m (.atom L x) = true) ∧ less y (.atom L x) = true)) ∧
    (less (gp (pad N M) k) (gp (pad N L) k) = false →
      (less (.atom M y) (.atom L x) = true ↔
        (∃ d ∈ (pad N L).drop (k+1), less (.atom M y) d = true ∨ d = .atom M y) ∨
          less (.atom M y) x = true ∨ x = .atom M y)) := by
  obtain ⟨-, -, hdM, -, -⟩ := valid_atom.1 hA
  obtain ⟨-, -, hdL, vL, vx⟩ := valid_atom.1 hB
  have lenM : 0 < M.length := by cases M with | nil => exact hdM.elim | cons => simp
  have lenL : 0 < L.length := by cases L with | nil => exact hdL.elim | cons => simp
  have Bnz : Code.atom L x ≠ .zero := by simp
  have Anz : Code.atom M y ≠ .zero := by simp
  rcases lt_trichotomy M.length L.length with lt | eq | gt
  · -- the left list is shorter
    have hML : M ≠ L := fun e => by subst e; omega
    have fd0 : FD N (pad N M) (pad N L) (N - L.length) := by
      refine ⟨by omega, fun t ht => ?_, ?_⟩
      · rw [gp_pad_lt (by omega), gp_pad_lt (by omega)]
      · rw [gp_pad_lt (by omega), gp_pad_ge le_rfl, Nat.sub_self]
        exact (head_ne hdL lenL).symm
    obtain rfl := fd_unique hk fd0
    have ltk : less (gp (pad N M) (N - L.length)) (gp (pad N L) (N - L.length)) = true := by
      rw [gp_pad_lt (by omega), gp_pad_ge le_rfl, Nat.sub_self]
      exact less_zero_left (head_ne hdL lenL)
    refine ⟨fun _ => ?_, fun h => by rw [ltk] at h; exact absurd h (by simp)⟩
    rw [less_atom_short hML lt, pad_drop_short (by omega), all_rep_append Bnz]
  · -- equal lengths
    have hML : M ≠ L := by
      rintro rfl
      exact hk.2.2 rfl
    obtain ⟨i, hi⟩ : ∃ i, firstDiff M L = some i := by
      cases h : firstDiff M L with
      | none => exact (hML (firstDiff_none eq h)).elim
      | some i => exact ⟨i, rfl⟩
    obtain ⟨h1, h2, htake, hne⟩ := firstDiff_some hi
    have gM : gp (pad N M) (N - M.length + i) = M[i] := by
      rw [gp_pad_ge (by omega)]
      unfold gp
      rw [List.getD_eq_getElem _ _ (by omega)]
      congr 1; omega
    have gL : gp (pad N L) (N - M.length + i) = L[i] := by
      rw [gp_pad_ge (by omega)]
      unfold gp
      rw [List.getD_eq_getElem _ _ (by omega)]
      congr 1; omega
    have fd0 : FD N (pad N M) (pad N L) (N - M.length + i) := by
      refine ⟨by omega, fun t ht => ?_, by rw [gM, gL]; exact hne⟩
      by_cases ts : t < N - M.length
      · rw [gp_pad_lt ts, gp_pad_lt (by omega)]
      · rw [gp_pad_ge (by omega), gp_pad_ge (by omega), eq]
        have hj : t - (N - L.length) < i := by omega
        unfold gp
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have := congrArg (fun l => l[t - (N - L.length)]?) htake
        simp only [List.getElem?_take, hj, if_true] at this
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
    obtain rfl := fd_unique hk fd0
    have raw := less_atom_same_len (y := y) (x := x) eq hi h1 h2
    rw [gM, gL]
    have dM : (pad N M).drop (N - M.length + i + 1) = M.drop (i+1) := pad_drop_eq
    have dL : (pad N L).drop (N - M.length + i + 1) = L.drop (i+1) := by
      rw [eq]; exact pad_drop_eq
    rw [dM, dL]
    refine ⟨raw.1, fun nlt => ?_⟩
    exact r3_reduce Anz (fun d hd => Or.inl hd) (fun d hd => hd)
      (fun d hd => vL d (List.mem_of_mem_drop hd)) vx (raw.2 nlt)
  · -- the left list is longer
    have fd0 : FD N (pad N M) (pad N L) (N - M.length) := by
      refine ⟨by omega, fun t ht => ?_, ?_⟩
      · rw [gp_pad_lt (by omega), gp_pad_lt (by omega)]
      · rw [gp_pad_lt (M := L) (by omega), gp_pad_ge le_rfl, Nat.sub_self]
        exact head_ne hdM lenM
    obtain rfl := fd_unique hk fd0
    have nk : less (gp (pad N M) (N - M.length)) (gp (pad N L) (N - M.length)) = false := by
      rw [gp_pad_lt (M := L) (by omega)]
      exact less_zero_right _
    refine ⟨fun h => by rw [nk] at h; exact absurd h (by simp), fun _ => ?_⟩
    rw [pad_drop_short (by omega)]
    exact r3_reduce Anz (fun d hd => mem_rep_append hd) (fun d hd => List.mem_append_right _ hd)
      vL vx (less_atom_long gt)

end char

/-! ## Components of padded lists -/

theorem gp_cases (P : List Code) (t : ℕ) : gp P t = .zero ∨ gp P t ∈ P := by
  by_cases h : t < P.length
  · exact Or.inr (gp_mem h)
  · left; unfold gp; rw [List.getD_eq_default _ _ (by omega)]

theorem pad_mem {N : ℕ} {M : List Code} {c : Code} (h : c ∈ pad N M) : c = .zero ∨ c ∈ M := by
  rcases mem_rep_append h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem gp_pad_cases (N : ℕ) (M : List Code) (t : ℕ) : gp (pad N M) t = .zero ∨ gp (pad N M) t ∈ M := by
  rcases gp_cases (pad N M) t with h | h
  · exact Or.inl h
  · exact pad_mem h

theorem drop_pad_cases {N k : ℕ} {M : List Code} {c : Code} (h : c ∈ (pad N M).drop k) :
    c = .zero ∨ c ∈ M := pad_mem (List.mem_of_mem_drop h)

theorem size_comp {M : List Code} {y c : Code} (h : c = .zero ∨ c ∈ M) :
    sizeOf c < sizeOf (Code.atom M y) := by
  rcases h with rfl | h
  · simp only [Code.zero.sizeOf_spec, Code.atom.sizeOf_spec]
    have : 0 < sizeOf M := by cases M <;> simp
    omega
  · have := List.sizeOf_lt_of_mem h
    simp only [Code.atom.sizeOf_spec]
    omega

theorem valid_comp {M : List Code} {c : Code} (hM : ∀ m ∈ M, valid m = true) (h : c = .zero ∨ c ∈ M) :
    valid c = true := by
  rcases h with rfl | h
  · exact valid_zero
  · exact hM c h

theorem size_arg (M : List Code) (y : Code) : sizeOf y < sizeOf (Code.atom M y) := by
  simp only [Code.atom.sizeOf_spec]; omega

/-! ## Asymmetry and trichotomy -/

/-- The property proved by induction: asymmetry and trichotomy at a pair. -/
def AT (a b : Code) : Prop :=
  (less a b = true → less b a = false) ∧ (less a b = true ∨ a = b ∨ less b a = true)

theorem AT.swap {a b : Code} (h : AT a b) : AT b a := by
  refine ⟨fun hba => ?_, ?_⟩
  · by_contra hab
    have hab' : less a b = true := by simpa using hab
    rw [h.1 hab'] at hba; exact absurd hba (by simp)
  · rcases h.2 with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h

theorem atom_core {S N : ℕ} {M L : List Code} {y x : Code}
    (IH : ∀ c d : Code, sizeOf c + sizeOf d < S → valid c = true → valid d = true → AT c d)
    (hS : sizeOf (Code.atom M y) + sizeOf (Code.atom L x) ≤ S)
    (hA : valid (.atom M y) = true) (hB : valid (.atom L x) = true)
    (hM : M.length ≤ N) (hL : L.length ≤ N) {k : ℕ} (hk : FD N (pad N M) (pad N L) k)
    (hlt : less (gp (pad N M) k) (gp (pad N L) k) = true) :
    AT (.atom M y) (.atom L x) := by
  obtain ⟨vM, vy, -, -, -⟩ := valid_atom.1 hA
  obtain ⟨vL, vx, -, -, -⟩ := valid_atom.1 hB
  have ck := gp_pad_cases N M k
  have dk := gp_pad_cases N L k
  have ATk := IH _ _ (by have := size_comp (y := y) ck; have := size_comp (y := x) dk; omega)
    (valid_comp vM ck) (valid_comp vL dk)
  have ngt : less (gp (pad N L) k) (gp (pad N M) k) = false := ATk.1 hlt
  have cAB := (char hA hB hM hL hk).1 hlt
  have cBA := (char hB hA hL hM (fd_symm hk)).2 ngt
  -- components of `A` against `B`
  have ATm : ∀ m ∈ (pad N M).drop (k+1), AT m (.atom L x) := fun m hm =>
    IH _ _ (by have := size_comp (y := y) (drop_pad_cases hm); omega)
      (valid_comp vM (drop_pad_cases hm)) hB
  have ATy : AT y (.atom L x) := IH _ _ (by have := size_arg M y; omega) vy hB
  have asymBA : less (.atom L x) (.atom M y) = true → less (.atom M y) (.atom L x) = false := by
    intro hBA
    by_contra hAB
    have hAB' : less (.atom M y) (.atom L x) = true := by simpa using hAB
    obtain ⟨am, ay⟩ := cAB.1 hAB'
    rcases cBA.1 hBA with ⟨d, hd, lt | rfl⟩ | lt | rfl
    · rw [(ATm d hd).1 (am d hd)] at lt; exact absurd lt (by simp)
    · have := am _ hd; rw [less_irrefl] at this; exact absurd this (by simp)
    · rw [ATy.1 ay] at lt; exact absurd lt (by simp)
    · rw [less_irrefl] at ay; exact absurd ay (by simp)
  refine ⟨fun hAB => ?_, ?_⟩
  · by_contra hBA
    exact absurd (asymBA (by simpa using hBA)) (by simp [hAB])
  · by_cases hAB : less (.atom M y) (.atom L x) = true
    · exact Or.inl hAB
    · right; right
      apply cBA.2
      have : ¬ ((∀ m ∈ (pad N M).drop (k+1), less m (.atom L x) = true) ∧
          less y (.atom L x) = true) := fun h => hAB (cAB.2 h)
      by_cases allm : ∀ m ∈ (pad N M).drop (k+1), less m (.atom L x) = true
      · have ny : ¬ less y (.atom L x) = true := fun h => this ⟨allm, h⟩
        rcases ATy.2 with h | h | h
        · exact (ny h).elim
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · push Not at allm
        obtain ⟨m, hm, nm⟩ := allm
        rcases (ATm m hm).2 with h | h | h
        · exact (nm h).elim
        · exact Or.inl ⟨m, hm, Or.inr h⟩
        · exact Or.inl ⟨m, hm, Or.inl h⟩

theorem at_main : ∀ (S : ℕ) (a b : Code), sizeOf a + sizeOf b < S → valid a = true →
    valid b = true → AT a b := by
  intro S
  induction S with
  | zero => intro a b h; omega
  | succ S ih =>
    intro a b hS va vb
    have IH : ∀ c d : Code, sizeOf c + sizeOf d < sizeOf a + sizeOf b → valid c = true →
        valid d = true → AT c d := fun c d h => ih c d (by omega)
    cases a with
    | zero =>
      cases b with
      | zero => exact ⟨fun h => by simp [less] at h, Or.inr (Or.inl rfl)⟩
      | atom L x =>
        exact ⟨fun _ => less_zero_right _, Or.inl (less_zero_left (by simp))⟩
      | node f m s =>
        exact ⟨fun _ => less_zero_right _, Or.inl (less_zero_left (by simp))⟩
    | atom M y =>
      cases b with
      | zero =>
        exact ⟨fun h => by rw [less_zero_right] at h; exact absurd h (by simp),
          Or.inr (Or.inr (less_zero_left (by simp)))⟩
      | atom L x =>
        obtain ⟨vM, vy, hdM, -, -⟩ := valid_atom.1 va
        obtain ⟨vL, vx, hdL, -, -⟩ := valid_atom.1 vb
        by_cases hML : M = L
        · subst hML
          have h := IH y x (by simp only [Code.atom.sizeOf_spec]; omega) vy vx
          rw [AT, less_atom_same, less_atom_same]
          refine ⟨h.1, ?_⟩
          rcases h.2 with h | rfl | h
          · exact Or.inl h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h)
        · set N := max M.length L.length
          have hM : M.length ≤ N := le_max_left _ _
          have hL : L.length ≤ N := le_max_right _ _
          obtain ⟨k, hk⟩ := exists_fd (pad_length hM) (pad_length hL)
            (fun e => hML (pad_inj hdM hdL hM hL e))
          have ck := gp_pad_cases N M k
          have dk := gp_pad_cases N L k
          have ATk := IH _ _ (by have := size_comp (y := y) ck; have := size_comp (y := x) dk; omega)
            (valid_comp vM ck) (valid_comp vL dk)
          rcases ATk.2 with h | h | h
          · exact atom_core IH le_rfl va vb hM hL hk h
          · exact (hk.2.2 h).elim
          · exact (atom_core (fun c d h' => IH c d (by omega)) (by omega) vb va hL hM
              (fd_symm hk) h).swap
      | node f m s =>
        obtain ⟨vf, -, m0, -, nofm⟩ := valid_node.1 vb
        have h := IH (.atom M y) f (by simp only [Code.node.sizeOf_spec]; omega) va vf
        refine ⟨fun hab => ?_, ?_⟩
        · rw [less_node_atom]
          rcases (less_atom_node _ _ _ _ _).1 hab with h' | ⟨rfl, -⟩
          · exact h.1 h'
          · exact less_irrefl _
        · rcases h.2 with h' | rfl | h'
          · exact Or.inl ((less_atom_node _ _ _ _ _).2 (Or.inl h'))
          · left
            refine (less_atom_node _ _ _ _ _).2 (Or.inr ⟨rfl, ?_⟩)
            by_cases m1 : m = 1
            · subst m1
              have : s ≠ .zero := fun hs => nofm ⟨trivial, rfl, hs⟩
              exact Or.inr ⟨rfl, this⟩
            · exact Or.inl (by omega)
          · right; right; rw [less_node_atom]; exact h'
    | node e n r =>
      obtain ⟨ve, vr, n0, -, noen⟩ := valid_node.1 va
      cases b with
      | zero =>
        exact ⟨fun h => by rw [less_zero_right] at h; exact absurd h (by simp),
          Or.inr (Or.inr (less_zero_left (by simp)))⟩
      | atom L x =>
        have h := IH e (.atom L x) (by simp only [Code.node.sizeOf_spec]; omega) ve vb
        refine ⟨fun hab => ?_, ?_⟩
        · rw [less_node_atom] at hab
          have h1 := h.1 hab
          by_contra hba
          rcases (less_atom_node _ _ _ _ _).1 (by simpa using hba) with h' | ⟨rfl, -⟩
          · rw [h1] at h'; exact absurd h' (by simp)
          · rw [less_irrefl] at hab; exact absurd hab (by simp)
        · rcases h.2 with h' | rfl | h'
          · left; rw [less_node_atom]; exact h'
          · right; right
            refine (less_atom_node _ _ _ _ _).2 (Or.inr ⟨rfl, ?_⟩)
            by_cases n1 : n = 1
            · subst n1
              have : r ≠ .zero := fun hr => noen ⟨trivial, rfl, hr⟩
              exact Or.inr ⟨rfl, this⟩
            · exact Or.inl (by omega)
          · right; right; exact (less_atom_node _ _ _ _ _).2 (Or.inl h')
      | node f m s =>
        obtain ⟨vf, vs, -, -, -⟩ := valid_node.1 vb
        have he := IH e f (by simp only [Code.node.sizeOf_spec]; omega) ve vf
        have hr := IH r s (by simp only [Code.node.sizeOf_spec]; omega) vr vs
        refine ⟨fun hab => ?_, ?_⟩
        · by_contra hba
          rcases (less_node_node _ _ _ _ _ _).1 hab with h1 | ⟨rfl, h1⟩ <;>
            rcases (less_node_node _ _ _ _ _ _).1 (by simpa using hba) with h2 | ⟨e2, h2⟩
          · rw [he.1 h1] at h2; exact absurd h2 (by simp)
          · subst e2; rw [less_irrefl] at h1; exact absurd h1 (by simp)
          · rw [less_irrefl] at h2; exact absurd h2 (by simp)
          · rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
            · omega
            · omega
            · omega
            · rw [hr.1 h1] at h2; exact absurd h2 (by simp)
        · rcases he.2 with h | rfl | h
          · exact Or.inl ((less_node_node _ _ _ _ _ _).2 (Or.inl h))
          · rcases lt_trichotomy n m with h | rfl | h
            · exact Or.inl ((less_node_node _ _ _ _ _ _).2 (Or.inr ⟨rfl, Or.inl h⟩))
            · rcases hr.2 with h | rfl | h
              · exact Or.inl ((less_node_node _ _ _ _ _ _).2 (Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ((less_node_node _ _ _ _ _ _).2 (Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩)))
            · exact Or.inr (Or.inr ((less_node_node _ _ _ _ _ _).2 (Or.inr ⟨rfl, Or.inl h⟩)))
          · exact Or.inr (Or.inr ((less_node_node _ _ _ _ _ _).2 (Or.inl h)))

/-- **Asymmetry**, by syntax. -/
theorem less_asymm {a b : Code} (va : valid a = true) (vb : valid b = true)
    (h : less a b = true) : less b a = false :=
  (at_main _ a b (Nat.lt_succ_self _) va vb).1 h

/-- **Trichotomy**, by syntax. -/
theorem less_trichotomy {a b : Code} (va : valid a = true) (vb : valid b = true) :
    less a b = true ∨ a = b ∨ less b a = true :=
  (at_main _ a b (Nat.lt_succ_self _) va vb).2

/-! ## Transitivity -/

theorem ne_of_less' {a b : Code} (h : less a b = true) : a ≠ b := by
  rintro rfl; rw [less_irrefl] at h; exact absurd h (by simp)

theorem rev_of_false {a b : Code} (va : valid a = true) (vb : valid b = true) (ne : a ≠ b)
    (h : less a b = false) : less b a = true := by
  rcases less_trichotomy va vb with h' | h' | h'
  · rw [h] at h'; exact absurd h' (by simp)
  · exact (ne h').elim
  · exact h'

theorem no_le {b d : Code} (vb : valid b = true) (vd : valid d = true) (hdb : less d b = true)
    (h : less b d = true ∨ d = b) : False := by
  rcases h with h | rfl
  · rw [less_asymm vd vb hdb] at h; exact absurd h (by simp)
  · rw [less_irrefl] at hdb; exact absurd hdb (by simp)

theorem cvalid {N : ℕ} {M : List Code} (vM : ∀ m ∈ M, valid m = true) (t : ℕ) :
    valid (gp (pad N M) t) = true := valid_comp vM (gp_pad_cases N M t)

theorem csize {N : ℕ} {M : List Code} {y : Code} (t : ℕ) :
    sizeOf (gp (pad N M) t) < sizeOf (Code.atom M y) := size_comp (gp_pad_cases N M t)

theorem dvalid {N k : ℕ} {M : List Code} {c : Code} (vM : ∀ m ∈ M, valid m = true)
    (h : c ∈ (pad N M).drop k) : valid c = true := valid_comp vM (drop_pad_cases h)

theorem dsize {N k : ℕ} {M : List Code} {y c : Code} (h : c ∈ (pad N M).drop k) :
    sizeOf c < sizeOf (Code.atom M y) := size_comp (drop_pad_cases h)

theorem drop_of_idx {P : List Code} {k t : ℕ} (kt : k < t) (tl : t < P.length) :
    gp P t ∈ P.drop (k+1) := mem_drop_iff.2 ⟨t, kt, tl, rfl⟩

/-- Transitivity for all triples of smaller total size. -/
abbrev IHT (S : ℕ) : Prop := ∀ a b c : Code, sizeOf a + sizeOf b + sizeOf c < S → valid a = true →
  valid b = true → valid c = true → less a b = true → less b c = true → less a c = true

section atoms
variable {S N : ℕ} {MA MB MC : List Code} {y x w : Code}

local notation "PA" => pad N MA
local notation "PB" => pad N MB
local notation "PC" => pad N MC
local notation "AA" => Code.atom MA y
local notation "BB" => Code.atom MB x
local notation "CC" => Code.atom MC w

theorem sa : sizeOf y < sizeOf AA := size_arg MA y
theorem sb : sizeOf x < sizeOf BB := size_arg MB x
theorem sc : sizeOf w < sizeOf CC := size_arg MC w

/-- Equal coordinate lists on the left. -/
theorem tr_eqAB (IH : IHT S) (hS : sizeOf AA + sizeOf BB + sizeOf CC ≤ S)
    (vA : valid AA = true) (vB : valid BB = true) (vC : valid CC = true)
    (hA : MA.length ≤ N) (hC : MC.length ≤ N) (e : MA = MB)
    (lAB : less AA BB = true) (lBC : less BB CC = true) : less AA CC = true := by
  subst e
  obtain ⟨-, vy, hdA, -, -⟩ := valid_atom.1 vA
  obtain ⟨-, vx, -, -, -⟩ := valid_atom.1 vB
  obtain ⟨vMC, vw, hdC, -, -⟩ := valid_atom.1 vC
  have lyx : less y x = true := by rw [← less_atom_same MA y x]; exact lAB
  have s1 := sa (MA := MA) (y := y); have s2 := sb (MB := MA) (x := x); have s3 := sc (MC := MC) (w := w)
  by_cases eC : MA = MC
  · subst eC
    rw [less_atom_same] at lBC ⊢
    exact IH y x w (by omega) vy vx vw lyx lBC
  · obtain ⟨j, hj⟩ := exists_fd (pad_length hA) (pad_length hC)
      (fun e => eC (pad_inj hdA hdC hA hC e))
    have cB := char (y := x) (x := w) vB vC hA hC hj
    have cA := char (y := y) (x := w) vA vC hA hC hj
    cases bj : less (gp (pad N MA) j) (gp PC j)
    · rw [cA.2 bj]
      rcases (cB.2 bj).1 lBC with ⟨d, hd, h | rfl⟩ | h | rfl
      · have := dsize (y := w) hd
        exact Or.inl ⟨d, hd, Or.inl (IH _ _ _ (by omega) vA vB (dvalid vMC hd) lAB h)⟩
      · exact Or.inl ⟨_, hd, Or.inl lAB⟩
      · exact Or.inr (Or.inl (IH _ _ _ (by omega) vA vB vw lAB h))
      · exact Or.inr (Or.inl lAB)
    · rw [cA.1 bj]
      obtain ⟨allm, xC⟩ := (cB.1 bj).1 lBC
      exact ⟨allm, IH _ _ _ (by omega) vy vx vC lyx xC⟩

/-- Equal coordinate lists on the right. -/
theorem tr_eqBC (IH : IHT S) (hS : sizeOf AA + sizeOf BB + sizeOf CC ≤ S)
    (vA : valid AA = true) (vB : valid BB = true) (vC : valid CC = true)
    (hA : MA.length ≤ N) (hB : MB.length ≤ N) (eAB : MA ≠ MB) (e : MB = MC)
    (lAB : less AA BB = true) (lBC : less BB CC = true) : less AA CC = true := by
  subst e
  obtain ⟨vMA, vy, hdA, -, -⟩ := valid_atom.1 vA
  obtain ⟨vMB, vx, hdB, -, -⟩ := valid_atom.1 vB
  obtain ⟨-, vw, -, -, -⟩ := valid_atom.1 vC
  have lxw : less x w = true := by rw [← less_atom_same MB x w]; exact lBC
  have s1 := sa (MA := MA) (y := y); have s2 := sb (MB := MB) (x := x); have s3 := sc (MC := MB) (w := w)
  obtain ⟨i, hi⟩ := exists_fd (pad_length hA) (pad_length hB)
    (fun e => eAB (pad_inj hdA hdB hA hB e))
  have cB := char (y := y) (x := x) vA vB hA hB hi
  have cC := char (y := y) (x := w) vA vC hA hB hi
  cases bi : less (gp PA i) (gp PB i)
  · rw [cC.2 bi]
    rcases (cB.2 bi).1 lAB with ⟨d, hd, h⟩ | h | rfl
    · exact Or.inl ⟨d, hd, h⟩
    · exact Or.inr (Or.inl (IH _ _ _ (by omega) vA vx vw h lxw))
    · exact Or.inr (Or.inl lxw)
  · rw [cC.1 bi]
    obtain ⟨allm, yB⟩ := (cB.1 bi).1 lAB
    refine ⟨fun m hm => ?_, IH _ _ _ (by omega) vy vB vC yB lBC⟩
    have := dsize (y := y) hm
    exact IH _ _ _ (by omega) (dvalid vMA hm) vB vC (allm m hm) lBC

/-- Both first differences favour the right: `PA ◁ PB ◁ PC`. -/
theorem tr_3a (IH : IHT S) (hS : sizeOf AA + sizeOf BB + sizeOf CC ≤ S)
    (vA : valid AA = true) (vB : valid BB = true) (vC : valid CC = true)
    (hA : MA.length ≤ N) (hB : MB.length ≤ N) (hC : MC.length ≤ N) {i j : ℕ}
    (hi : FD N PA PB i) (bi : less (gp PA i) (gp PB i) = true)
    (hj : FD N PB PC j) (bj : less (gp PB j) (gp PC j) = true)
    (lAB : less AA BB = true) (lBC : less BB CC = true) : less AA CC = true := by
  obtain ⟨vMA, vy, -, -, -⟩ := valid_atom.1 vA
  obtain ⟨vMB, vx, -, -, -⟩ := valid_atom.1 vB
  obtain ⟨vMC, vw, -, -, -⟩ := valid_atom.1 vC
  have s1 := sa (MA := MA) (y := y); have s2 := sb (MB := MB) (x := x); have s3 := sc (MC := MC) (w := w)
  obtain ⟨allA, yB⟩ := ((char vA vB hA hB hi).1 bi).1 lAB
  obtain ⟨allB, -⟩ := ((char vB vC hB hC hj).1 bj).1 lBC
  obtain ⟨k, hk, bk, kmin⟩ : ∃ k, FD N PA PC k ∧ less (gp PA k) (gp PC k) = true ∧
      ((k = i ∧ i ≤ j) ∨ (k = j ∧ j < i)) := by
    rcases lt_trichotomy i j with ij | rfl | ji
    · refine ⟨i, ⟨hi.1, fun s hs => (hi.2.1 s hs).trans (hj.2.1 s (by omega)), ?_⟩, ?_,
        Or.inl ⟨rfl, ij.le⟩⟩
      · rw [← hj.2.1 i ij]; exact hi.2.2
      · rw [← hj.2.1 i ij]; exact bi
    · have := csize (N := N) (M := MA) (y := y) i
      have := csize (N := N) (M := MB) (y := x) i
      have := csize (N := N) (M := MC) (y := w) i
      have b := IH _ _ _ (by omega) (cvalid vMA i) (cvalid vMB i) (cvalid vMC i) bi bj
      exact ⟨i, ⟨hi.1, fun s hs => (hi.2.1 s hs).trans (hj.2.1 s hs), ne_of_less' b⟩, b,
        Or.inl ⟨rfl, le_rfl⟩⟩
    · refine ⟨j, ⟨hj.1, fun s hs => (hi.2.1 s (by omega)).trans (hj.2.1 s hs), ?_⟩, ?_,
        Or.inr ⟨rfl, ji⟩⟩
      · rw [hi.2.1 j ji]; exact hj.2.2
      · rw [hi.2.1 j ji]; exact bj
  rw [(char vA vC hA hC hk).1 bk]
  refine ⟨fun m hm => ?_, IH _ _ _ (by omega) vy vB vC yB lBC⟩
  obtain ⟨t, kt, tN, rfl⟩ := mem_drop_iff.1 hm
  have tN' : t < N := by rwa [pad_length hA] at tN
  have := csize (N := N) (M := MA) (y := y) t
  have := csize (N := N) (M := MB) (y := x) t
  rcases lt_trichotomy t i with ti | rfl | it
  · have jt : j < t := by rcases kmin with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    rw [hi.2.1 t ti]
    exact allB _ (drop_of_idx jt (by rw [pad_length hB]; exact tN'))
  · have jt : j < t := by rcases kmin with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    have qC := allB _ (drop_of_idx jt (by rw [pad_length hB]; exact tN'))
    exact IH _ _ _ (by omega) (cvalid vMA t) (cvalid vMB t) vC bi qC
  · have := allA _ (drop_of_idx it tN)
    exact IH _ _ _ (by omega) (cvalid vMA t) vB vC this lBC

/-- `PA ◁ PB`, `PC ◁ PB`. -/
theorem tr_3b (IH : IHT S) (hS : sizeOf AA + sizeOf BB + sizeOf CC ≤ S)
    (vA : valid AA = true) (vB : valid BB = true) (vC : valid CC = true)
    (hA : MA.length ≤ N) (hB : MB.length ≤ N) (hC : MC.length ≤ N) {i j : ℕ}
    (hi : FD N PA PB i) (bi : less (gp PA i) (gp PB i) = true)
    (hj : FD N PB PC j) (bj : less (gp PB j) (gp PC j) = false)
    (lAB : less AA BB = true) (lBC : less BB CC = true) : less AA CC = true := by
  obtain ⟨vMA, vy, hdA, -, -⟩ := valid_atom.1 vA
  obtain ⟨vMB, vx, -, -, -⟩ := valid_atom.1 vB
  obtain ⟨vMC, vw, hdC, -, -⟩ := valid_atom.1 vC
  have s1 := sa (MA := MA) (y := y); have s2 := sb (MB := MB) (x := x); have s3 := sc (MC := MC) (w := w)
  obtain ⟨allA, yB⟩ := ((char vA vB hA hB hi).1 bi).1 lAB
  have hBC := ((char vB vC hB hC hj).2 bj).1 lBC
  have lAd : ∀ d, valid d = true → sizeOf d < sizeOf CC → (less BB d = true ∨ d = BB) →
      less AA d = true := by
    rintro d vd sd (h | rfl)
    · exact IH _ _ _ (by omega) vA vB vd lAB h
    · exact lAB
  by_cases eAC : MA = MC
  · subst eAC
    have ij : i = j := fd_unique hi (fd_symm hj)
    subst ij
    rw [less_atom_same]
    rcases hBC with ⟨d, hd, h⟩ | h | rfl
    · exact (no_le vB (dvalid vMA hd) (allA d hd) h).elim
    · exact IH _ _ _ (by omega) vy vB vw yB h
    · exact yB
  obtain ⟨k, hk⟩ := exists_fd (pad_length hA) (pad_length hC)
    (fun e => eAC (pad_inj hdA hdC hA hC e))
  have cAC := char (y := y) (x := w) vA vC hA hC hk
  cases bk : less (gp PA k) (gp PC k)
  · have rk : less (gp PC k) (gp PA k) = true := rev_of_false (cvalid vMA k) (cvalid vMC k) hk.2.2 bk
    rw [cAC.2 bk]
    rcases hBC with ⟨d, hd, h⟩ | h | rfl
    · obtain ⟨t, jt, tN, rfl⟩ := mem_drop_iff.1 hd
      have tN' : t < N := by rwa [pad_length hC] at tN
      have kt : k < t := by
        rcases lt_trichotomy i j with ij | rfl | ji
        · exfalso
          have fd : FD N PA PC i := ⟨hi.1, fun s hs => (hi.2.1 s hs).trans (hj.2.1 s (by omega)),
            by rw [← hj.2.1 i ij]; exact hi.2.2⟩
          have hki := fd_unique hk fd
          rw [hki, ← hj.2.1 i ij, bi] at bk
          exact absurd bk (by simp)
        · by_contra tk
          push Not at tk
          have pB := allA _ (drop_of_idx jt (by rw [pad_length hA]; exact tN'))
          rcases tk.lt_or_eq with tk | rfl
          · rw [hk.2.1 t tk] at pB
            exact no_le vB (cvalid vMC t) pB h
          · have := csize (N := N) (M := MA) (y := y) t
            have := csize (N := N) (M := MC) (y := w) t
            have := IH _ _ _ (by omega) (cvalid vMC t) (cvalid vMA t) vB rk pB
            exact no_le vB (cvalid vMC t) this h
        · have fd : FD N PA PC j := ⟨hj.1, fun s hs => (hi.2.1 s (by omega)).trans (hj.2.1 s hs),
            by rw [hi.2.1 j ji]; exact hj.2.2⟩
          have := fd_unique hk fd
          omega
      exact Or.inl ⟨_, drop_of_idx kt tN, Or.inl (lAd _ (cvalid vMC t) (csize t) h)⟩
    · exact Or.inr (Or.inl (lAd w vw (size_arg MC w) (Or.inl h)))
    · exact Or.inr (Or.inl lAB)
  · rw [cAC.1 bk]
    have ik : i ≤ k := by
      by_contra ki
      push Not at ki
      have e := hi.2.1 k ki
      rcases lt_trichotomy k j with kj | rfl | jk
      · exact hk.2.2 (e.trans (hj.2.1 k kj))
      · rw [e, bj] at bk; exact absurd bk (by simp)
      · exact hj.2.2 ((hi.2.1 j (by omega)).symm.trans (hk.2.1 j jk))
    refine ⟨fun m hm => ?_, IH _ _ _ (by omega) vy vB vC yB lBC⟩
    obtain ⟨t, kt, tN, rfl⟩ := mem_drop_iff.1 hm
    have mB := allA _ (drop_of_idx (by omega : i < t) tN)
    have := csize (N := N) (M := MA) (y := y) t
    exact IH _ _ _ (by omega) (cvalid vMA t) vB vC mB lBC

/-- `PB ◁ PA`, `PB ◁ PC`. -/
theorem tr_3c (IH : IHT S) (hS : sizeOf AA + sizeOf BB + sizeOf CC ≤ S)
    (vA : valid AA = true) (vB : valid BB = true) (vC : valid CC = true)
    (hA : MA.length ≤ N) (hB : MB.length ≤ N) (hC : MC.length ≤ N) {i j : ℕ}
    (hi : FD N PA PB i) (bi : less (gp PA i) (gp PB i) = false)
    (hj : FD N PB PC j) (bj : less (gp PB j) (gp PC j) = true)
    (lAB : less AA BB = true) (lBC : less BB CC = true) : less AA CC = true := by
  obtain ⟨vMA, vy, -, -, -⟩ := valid_atom.1 vA
  obtain ⟨vMB, vx, -, -, -⟩ := valid_atom.1 vB
  obtain ⟨vMC, vw, -, -, -⟩ := valid_atom.1 vC
  have s1 := sa (MA := MA) (y := y); have s2 := sb (MB := MB) (x := x); have s3 := sc (MC := MC) (w := w)
  obtain ⟨allB, xC⟩ := ((char vB vC hB hC hj).1 bj).1 lBC
  rcases ((char vA vB hA hB hi).2 bi).1 lAB with ⟨d, hd, hAd⟩ | h | h
  · obtain ⟨t, it, tN, rfl⟩ := mem_drop_iff.1 hd
    have tN' : t < N := by rwa [pad_length hB] at tN
    have := csize (N := N) (M := MB) (y := x) t
    have := csize (N := N) (M := MC) (y := w) t
    by_cases jt : j < t
    · have dC := allB _ (drop_of_idx jt tN)
      rcases hAd with h | h
      · exact IH _ _ _ (by omega) vA (cvalid vMB t) vC h dC
      · rw [h] at dC; exact dC
    · push Not at jt
      have ij : i < j := by omega
      have fd : FD N PA PC i := ⟨hi.1, fun s hs => (hi.2.1 s hs).trans (hj.2.1 s (by omega)),
        by rw [← hj.2.1 i ij]; exact hi.2.2⟩
      have bk : less (gp PA i) (gp PC i) = false := by rw [← hj.2.1 i ij]; exact bi
      rw [((char vA vC hA hC fd).2 bk)]
      left
      rcases jt.lt_or_eq with tj | rfl
      · refine ⟨gp PB t, ?_, hAd⟩
        rw [hj.2.1 t tj]
        exact drop_of_idx it (by rw [pad_length hC]; exact tN')
      · refine ⟨gp PC t, drop_of_idx it (by rw [pad_length hC]; exact tN'), Or.inl ?_⟩
        rcases hAd with h | h
        · exact IH _ _ _ (by omega) vA (cvalid vMB t) (cvalid vMC t) h bj
        · rw [← h]; exact bj
  · exact IH _ _ _ (by omega) vA vx vC h xC
  · rw [← h]; exact xC

/-- `PB ◁ PA`, `PC ◁ PB`. -/
theorem tr_3d (IH : IHT S) (hS : sizeOf AA + sizeOf BB + sizeOf CC ≤ S)
    (vA : valid AA = true) (vB : valid BB = true) (vC : valid CC = true)
    (hA : MA.length ≤ N) (hB : MB.length ≤ N) (hC : MC.length ≤ N) {i j : ℕ}
    (hi : FD N PA PB i) (bi : less (gp PA i) (gp PB i) = false)
    (hj : FD N PB PC j) (bj : less (gp PB j) (gp PC j) = false)
    (lAB : less AA BB = true) (lBC : less BB CC = true) : less AA CC = true := by
  obtain ⟨vMA, vy, -, -, -⟩ := valid_atom.1 vA
  obtain ⟨vMB, vx, -, -, -⟩ := valid_atom.1 vB
  obtain ⟨vMC, vw, -, -, -⟩ := valid_atom.1 vC
  have s1 := sa (MA := MA) (y := y); have s2 := sb (MB := MB) (x := x); have s3 := sc (MC := MC) (w := w)
  have ri : less (gp PB i) (gp PA i) = true := rev_of_false (cvalid vMA i) (cvalid vMB i) hi.2.2 bi
  have rj : less (gp PC j) (gp PB j) = true := rev_of_false (cvalid vMB j) (cvalid vMC j) hj.2.2 bj
  have hBC := ((char vB vC hB hC hj).2 bj).1 lBC
  obtain ⟨k, hk, bk, kj⟩ : ∃ k, FD N PA PC k ∧ less (gp PA k) (gp PC k) = false ∧ k ≤ j := by
    rcases lt_trichotomy i j with ij | rfl | ji
    · refine ⟨i, ⟨hi.1, fun s hs => (hi.2.1 s hs).trans (hj.2.1 s (by omega)), ?_⟩, ?_, ij.le⟩
      · rw [← hj.2.1 i ij]; exact hi.2.2
      · rw [← hj.2.1 i ij]; exact bi
    · have := csize (N := N) (M := MA) (y := y) i
      have := csize (N := N) (M := MB) (y := x) i
      have := csize (N := N) (M := MC) (y := w) i
      have b := IH _ _ _ (by omega) (cvalid vMC i) (cvalid vMB i) (cvalid vMA i) rj ri
      exact ⟨i, ⟨hi.1, fun s hs => (hi.2.1 s hs).trans (hj.2.1 s hs), (ne_of_less' b).symm⟩,
        less_asymm (cvalid vMC i) (cvalid vMA i) b, le_rfl⟩
    · refine ⟨j, ⟨hj.1, fun s hs => (hi.2.1 s (by omega)).trans (hj.2.1 s hs), ?_⟩, ?_, le_rfl⟩
      · rw [hi.2.1 j ji]; exact hj.2.2
      · rw [hi.2.1 j ji]; exact bj
  rw [(char vA vC hA hC hk).2 bk]
  rcases hBC with ⟨d, hd, h⟩ | h | h
  · obtain ⟨t, jt, tN, rfl⟩ := mem_drop_iff.1 hd
    have := csize (N := N) (M := MC) (y := w) t
    refine Or.inl ⟨_, drop_of_idx (by omega : k < t) tN, Or.inl ?_⟩
    rcases h with h | h
    · exact IH _ _ _ (by omega) vA vB (cvalid vMC t) lAB h
    · rw [h]; exact lAB
  · exact Or.inr (Or.inl (IH _ _ _ (by omega) vA vB vw lAB h))
  · rw [h]; exact Or.inr (Or.inl lAB)

/-- Transitivity on three atoms. -/
theorem tr_atoms (IH : IHT S) (hS : sizeOf AA + sizeOf BB + sizeOf CC ≤ S)
    (vA : valid AA = true) (vB : valid BB = true) (vC : valid CC = true)
    (lAB : less AA BB = true) (lBC : less BB CC = true) : less AA CC = true := by
  have hA : MA.length ≤ max (max MA.length MB.length) MC.length := by omega
  have hB : MB.length ≤ max (max MA.length MB.length) MC.length := by omega
  have hC : MC.length ≤ max (max MA.length MB.length) MC.length := by omega
  obtain ⟨-, -, hdA, -, -⟩ := valid_atom.1 vA
  obtain ⟨-, -, hdB, -, -⟩ := valid_atom.1 vB
  obtain ⟨-, -, hdC, -, -⟩ := valid_atom.1 vC
  by_cases eAB : MA = MB
  · exact tr_eqAB IH hS vA vB vC hA hC eAB lAB lBC
  by_cases eBC : MB = MC
  · exact tr_eqBC IH hS vA vB vC hA hB eAB eBC lAB lBC
  obtain ⟨i, hi⟩ := exists_fd (pad_length hA) (pad_length hB)
    (fun e => eAB (pad_inj hdA hdB hA hB e))
  obtain ⟨j, hj⟩ := exists_fd (pad_length hB) (pad_length hC)
    (fun e => eBC (pad_inj hdB hdC hB hC e))
  cases bi : less (gp (pad _ MA) i) (gp (pad _ MB) i) <;>
    cases bj : less (gp (pad _ MB) j) (gp (pad _ MC) j)
  · exact tr_3d IH hS vA vB vC hA hB hC hi bi hj bj lAB lBC
  · exact tr_3c IH hS vA vB vC hA hB hC hi bi hj bj lAB lBC
  · exact tr_3b IH hS vA vB vC hA hB hC hi bi hj bj lAB lBC
  · exact tr_3a IH hS vA vB vC hA hB hC hi bi hj bj lAB lBC

end atoms

theorem trans_main : ∀ (S : ℕ) (a b c : Code), sizeOf a + sizeOf b + sizeOf c < S →
    valid a = true → valid b = true → valid c = true →
    less a b = true → less b c = true → less a c = true := by
  intro S
  induction S with
  | zero => intro a b c h; omega
  | succ S ih =>
    intro a b c hS va vb vc lab lbc
    have IH : IHT (sizeOf a + sizeOf b + sizeOf c) := fun a' b' c' h => ih a' b' c' (by omega)
    rcases c with _ | ⟨K, w⟩ | ⟨g, p, u⟩
    · rw [less_zero_right] at lbc; exact absurd lbc (by simp)
    all_goals rcases b with _ | ⟨L, x⟩ | ⟨f, m, s⟩
    all_goals try (rw [less_zero_right] at lab; exact absurd lab (by simp))
    all_goals rcases a with _ | ⟨M, y⟩ | ⟨e, n, r⟩
    all_goals try (exact less_zero_left (by simp))
    -- c atom, b atom, a atom
    · exact tr_atoms IH le_rfl va vb vc lab lbc
    -- c atom, b atom, a node
    · obtain ⟨ve, -, -, -, -⟩ := valid_node.1 va
      rw [less_node_atom] at lab ⊢
      exact IH _ _ _ (by simp only [Code.node.sizeOf_spec]; omega) ve vb vc lab lbc
    -- c atom, b node, a atom
    · obtain ⟨vf, -, -, -, -⟩ := valid_node.1 vb
      rw [less_node_atom] at lbc
      rcases (less_atom_node _ _ _ _ _).1 lab with h | ⟨h, -⟩
      · exact IH _ _ _ (by simp only [Code.node.sizeOf_spec]; omega) va vf vc h lbc
      · rw [h]; exact lbc
    -- c atom, b node, a node
    · obtain ⟨ve, -, -, -, -⟩ := valid_node.1 va
      obtain ⟨vf, -, -, -, -⟩ := valid_node.1 vb
      rw [less_node_atom] at lbc ⊢
      rcases (less_node_node _ _ _ _ _ _).1 lab with h | ⟨rfl, -⟩
      · exact IH _ _ _ (by simp only [Code.node.sizeOf_spec]; omega) ve vf vc h lbc
      · exact lbc
    -- c node, b atom, a atom
    · obtain ⟨vg, -, -, -, -⟩ := valid_node.1 vc
      refine (less_atom_node _ _ _ _ _).2 (Or.inl ?_)
      rcases (less_atom_node _ _ _ _ _).1 lbc with h | ⟨h, -⟩
      · exact IH _ _ _ (by simp only [Code.node.sizeOf_spec]; omega) va vb vg lab h
      · rw [← h]; exact lab
    -- c node, b atom, a node
    · obtain ⟨ve, -, -, -, -⟩ := valid_node.1 va
      obtain ⟨vg, -, -, -, -⟩ := valid_node.1 vc
      rw [less_node_atom] at lab
      refine (less_node_node _ _ _ _ _ _).2 (Or.inl ?_)
      rcases (less_atom_node _ _ _ _ _).1 lbc with h | ⟨h, -⟩
      · exact IH _ _ _ (by simp only [Code.node.sizeOf_spec]; omega) ve vb vg lab h
      · rw [← h]; exact lab
    -- c node, b node, a atom
    · obtain ⟨vf, -, -, -, -⟩ := valid_node.1 vb
      obtain ⟨vg, -, -, -, -⟩ := valid_node.1 vc
      rw [less_atom_node]
      rcases (less_atom_node _ _ _ _ _).1 lab with h1 | ⟨rfl, h1⟩ <;>
        rcases (less_node_node _ _ _ _ _ _).1 lbc with h2 | ⟨rfl, h2⟩
      · exact Or.inl (IH _ _ _ (by simp only [Code.node.sizeOf_spec]; omega) va vf vg h1 h2)
      · exact Or.inl h1
      · exact Or.inl h2
      · right
        refine ⟨rfl, ?_⟩
        rcases h2 with h2 | ⟨rfl, h2⟩
        · left; omega
        · rcases h1 with h1 | ⟨rfl, h1⟩
          · exact Or.inl h1
          · refine Or.inr ⟨rfl, ?_⟩
            rintro rfl
            rw [less_zero_right] at h2; exact absurd h2 (by simp)
    -- c node, b node, a node
    · obtain ⟨ve, vr, -, -, -⟩ := valid_node.1 va
      obtain ⟨vf, vs, -, -, -⟩ := valid_node.1 vb
      obtain ⟨vg, vu, -, -, -⟩ := valid_node.1 vc
      rw [less_node_node]
      rcases (less_node_node _ _ _ _ _ _).1 lab with h1 | ⟨rfl, h1⟩ <;>
        rcases (less_node_node _ _ _ _ _ _).1 lbc with h2 | ⟨rfl, h2⟩
      · exact Or.inl (IH _ _ _ (by simp only [Code.node.sizeOf_spec]; omega) ve vf vg h1 h2)
      · exact Or.inl h1
      · exact Or.inl h2
      · right
        refine ⟨rfl, ?_⟩
        rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
        · left; omega
        · left; omega
        · left; omega
        · right
          exact ⟨rfl, IH _ _ _ (by simp only [Code.node.sizeOf_spec]; omega) vr vs vu h1 h2⟩

/-- **Transitivity**, by syntax. -/
theorem less_trans {a b c : Code} (va : valid a = true) (vb : valid b = true) (vc : valid c = true)
    (hab : less a b = true) (hbc : less b c = true) : less a c = true :=
  trans_main _ a b c (Nat.lt_succ_self _) va vb vc hab hbc

/-- **`less` is a strict linear order on valid codes**, proved by induction on syntax. -/
theorem less_linear :
    (∀ a : Code, less a a = false) ∧
    (∀ a b c : Code, valid a = true → valid b = true → valid c = true →
      less a b = true → less b c = true → less a c = true) ∧
    (∀ a b : Code, valid a = true → valid b = true →
      less a b = true ∨ a = b ∨ less b a = true) :=
  ⟨less_irrefl, fun _ _ _ va vb vc => less_trans va vb vc,
    fun _ _ va vb => less_trichotomy va vb⟩

/-- The valid codes with `less`, as a Mathlib strict linear order. -/
instance : IsStrictTotalOrder {c : Code // valid c = true} (fun a b => less a.1 b.1 = true) where
  irrefl a := by simp [less_irrefl]
  trans a b c := less_trans a.2 b.2 c.2
  trichotomous a b := by
    intro h1 h2
    rcases less_trichotomy a.2 b.2 with h | h | h
    · exact (h1 h).elim
    · exact Subtype.ext h
    · exact (h2 h).elim

end LogicUnity.CrossRepo.FiniteArityVeblenOrder

#print axioms LogicUnity.CrossRepo.FiniteArityVeblenOrder.less_irrefl
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenOrder.less_asymm
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenOrder.less_trichotomy
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenOrder.less_trans
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenOrder.less_linear
