import LogicUnity.CrossRepo.TransfiniteVeblenCode

/-! # The comparison `less` of `TransfiniteVeblenCode` is a strict linear order, by syntax

`TransfiniteVeblenCode.less_spec` proves `less` correct through `Ordinal` values (`eval`).
Here irreflexivity, asymmetry, trichotomy, transitivity, and `cmp` laws for `less` on `valid`
codes (below `L(1)`, A-R1024) are proved purely by induction on the size of the codes:
no `eval`, no `Ordinal`, no `Cardinal`. This closes the RCA₀-style syntax-only linearity
open item of A-R1024 and Component 10 (analogous to `FiniteArityVeblenOrder` below `S`).

The 7 branches of the atom–atom clause of `less` are unified via the common-prefix length
`cpl K L`, the lexicographic Klammersymbol order `ksLt K L`, and the cut index `cutK K L`
(`cpl K L + 1` on same-position coefficient differences, `cpl K L` otherwise). On `valid`
codes the exact test `efun` drops out automatically from `valid_atom`'s component-bound
clauses (`less e.2 (.atom L x) = true` and `less x (.atom L x) = true`), yielding uniform
characterizations `char_lt` and `char_gt`. -/
namespace LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder

open LogicUnity.CrossRepo.TransfiniteVeblenCode

/-! ## 1. Unfolding and irreflexivity -/

theorem less_zero_right (a : Code) : less a .zero = false := by
  cases a <;> simp [less]

theorem less_zero_left {a : Code} (h : a ≠ .zero) : less .zero a = true := by
  cases a with
  | zero => exact (h rfl).elim
  | atom => simp [less]
  | node => simp [less]

theorem less_atom_same (K : List (Code × Code)) (y x : Code) :
    less (.atom K y) (.atom K x) = less y x :=
  less_same y x

theorem less_node_atom (e r : Code) (n : ℕ) (L : List (Code × Code)) (x : Code) :
    less (.node e n r) (.atom L x) = less e (.atom L x) := by
  rw [less]

theorem less_atom_node (K : List (Code × Code)) (y e r : Code) (c : ℕ) :
    less (.atom K y) (.node e c r) = true ↔
      less (.atom K y) e = true ∨ (Code.atom K y = e ∧ (1 < c ∨ (1 = c ∧ r ≠ .zero))) := by
  rw [less]; simp

theorem less_node_node (e r f s : Code) (n m : ℕ) :
    less (.node e n r) (.node f m s) = true ↔
      less e f = true ∨ (e = f ∧ (n < m ∨ (n = m ∧ less r s = true))) := by
  rw [less]; simp

/-- Irreflexivity, on all codes. -/
theorem less_irrefl : ∀ a : Code, less a a = false
  | .zero => by simp [less]
  | .atom K y => by rw [less_atom_same]; exact less_irrefl y
  | .node e n r => by
    have h1 := less_irrefl e
    have h2 := less_irrefl r
    rw [less]; simp [h1, h2]

theorem ne_of_less {a b : Code} (h : less a b = true) : a ≠ b := by
  rintro rfl; rw [less_irrefl] at h; exact Bool.false_ne_true h

/-! ## 2. Validity and size helpers -/

theorem valid_zero : valid .zero = true := by
  simp [valid]

theorem valid_atom {K : List (Code × Code)} {x : Code} :
    valid (.atom K x) = true ↔
      (∀ e ∈ K, valid e.1 = true ∧ valid e.2 = true) ∧
      valid x = true ∧
      K ≠ [] ∧
      (∀ e ∈ K, e.2 ≠ .zero) ∧
      decb K = true ∧
      (∀ e ∈ K, less e.2 (.atom K x) = true) ∧
      less x (.atom K x) = true := by
  rw [valid]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.isEmpty_eq_false_iff,
    decide_eq_false_iff_not, List.mem_attach, true_implies, Subtype.forall]
  tauto

theorem valid_node {e r : Code} {n : ℕ} :
    valid (.node e n r) = true ↔
      valid e = true ∧ valid r = true ∧ 0 < n ∧
      less r (power e) = true ∧ ¬(e.IsAtom ∧ n = 1 ∧ r = .zero) := by
  rw [valid]
  have a : (e.isAtom && decide (n = 1 ∧ r = .zero)) = true ↔ e.IsAtom ∧ n = 1 ∧ r = .zero := by
    simp only [Bool.and_eq_true, isAtom_iff, decide_eq_true_eq]
  have no : (e.isAtom && decide (n = 1 ∧ r = .zero)) = false ↔ ¬(e.IsAtom ∧ n = 1 ∧ r = .zero) :=
    Bool.eq_false_iff.trans a.not
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', no]
  tauto

theorem sz_atom_arg (K : List (Code × Code)) (y : Code) :
    sizeOf y < sizeOf (Code.atom K y) := by
  simp only [Code.atom.sizeOf_spec]; omega

theorem sz_atom_fst {K : List (Code × Code)} {e : Code × Code} (he : e ∈ K) (y : Code) :
    sizeOf e.1 < sizeOf (Code.atom K y) := by
  have := sz_mem_fst he
  simp only [Code.atom.sizeOf_spec]; omega

theorem sz_atom_snd {K : List (Code × Code)} {e : Code × Code} (he : e ∈ K) (y : Code) :
    sizeOf e.2 < sizeOf (Code.atom K y) := by
  have := sz_mem_snd he
  simp only [Code.atom.sizeOf_spec]; omega

theorem sz_node_exp (e r : Code) (n : ℕ) : sizeOf e < sizeOf (Code.node e n r) := by
  simp only [Code.node.sizeOf_spec]; omega

theorem sz_node_rem (e r : Code) (n : ℕ) : sizeOf r < sizeOf (Code.node e n r) := by
  simp only [Code.node.sizeOf_spec]; omega

/-! ## 3. Common prefix `cpl`, Klammersymbol order `ksLt`, and cut index `cutK` -/

theorem cpl_symm : ∀ (K L : List (Code × Code)), cpl K L = cpl L K
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | e :: K, d :: L => by
    simp only [cpl]
    by_cases h : e = d
    · subst h; simp [cpl_symm K L]
    · have h' : d ≠ e := fun h' => h h'.symm
      simp [h, h']

theorem cpl_getElem_eq {K L : List (Code × Code)} {i : ℕ}
    (hi : i < cpl K L) (hK : i < K.length) (hL : i < L.length) : K[i] = L[i] := by
  have ht := (cpl_spec K L).1
  have h1 : (K.take (cpl K L))[i]'(by simp; omega) = K[i] := List.getElem_take
  have h2 : (L.take (cpl K L))[i]'(by simp; omega) = L[i] := List.getElem_take
  rw [← h1, ← h2]
  simp only [ht]

theorem cpl_ge_min : ∀ (K L M : List (Code × Code)), min (cpl K L) (cpl L M) ≤ cpl K M
  | [], _, _ => by simp [cpl]
  | _, [], _ => by simp [cpl]
  | _, _, [] => by simp [cpl]
  | a :: K, b :: L, c :: M => by
    simp only [cpl]
    by_cases h1 : a = b
    · subst h1
      by_cases h2 : a = c
      · subst h2
        simp only [↓reduceIte]
        have ih := cpl_ge_min K L M
        omega
      · simp [h2]
    · simp [h1]

theorem cpl_eq_left_of_lt {K L M : List (Code × Code)} (h : cpl K L < cpl L M) :
    cpl K M = cpl K L := by
  have h1 : cpl K L ≤ cpl K M := by
    have := cpl_ge_min K L M; omega
  have h2 : cpl K M ≤ cpl K L := by
    have := cpl_ge_min K M L
    rw [cpl_symm M L] at this
    omega
  omega

theorem cpl_eq_right_of_lt {K L M : List (Code × Code)} (h : cpl L M < cpl K L) :
    cpl K M = cpl L M := by
  have h1 : cpl L M ≤ cpl K M := by
    have := cpl_ge_min K L M; omega
  have h2 : cpl K M ≤ cpl L M := by
    have := cpl_ge_min L K M
    rw [cpl_symm L K] at this
    omega
  omega

/-- Strict lexicographic order on Klammersymbol entries `(position, coefficient)`. -/
def entryLt (e d : Code × Code) : Prop :=
  less e.1 d.1 = true ∨ (e.1 = d.1 ∧ less e.2 d.2 = true)

/-- Strict lexicographic order on Klammersymbol lists. -/
def ksLt (K L : List (Code × Code)) : Prop :=
  (∃ (h1 : cpl K L < K.length) (h2 : cpl K L < L.length), entryLt K[cpl K L] L[cpl K L]) ∨
    (K.length ≤ cpl K L ∧ cpl K L < L.length)

/-- Index where the tail after the first difference starts. -/
def cutK (K L : List (Code × Code)) : ℕ :=
  if h : cpl K L < K.length ∧ cpl K L < L.length then
    if K[cpl K L].1 = L[cpl K L].1 then cpl K L + 1 else cpl K L
  else cpl K L

theorem cutK_symm (K L : List (Code × Code)) : cutK K L = cutK L K := by
  unfold cutK
  have hs := cpl_symm K L
  by_cases h : cpl K L < K.length ∧ cpl K L < L.length
  · have h' : cpl L K < L.length ∧ cpl L K < K.length := by rw [← hs]; exact ⟨h.2, h.1⟩
    rw [dif_pos h, dif_pos h']
    have heq : (K[cpl K L]'h.1).1 = (L[cpl K L]'h.2).1 ↔ (L[cpl L K]'h'.1).1 = (K[cpl L K]'h'.2).1 := by
      simp only [hs, eq_comm]
    by_cases hp : (K[cpl K L]'h.1).1 = (L[cpl K L]'h.2).1
    · rw [if_pos hp, if_pos (heq.1 hp), hs]
    · rw [if_neg hp, if_neg (fun hp' => hp (heq.2 hp')), hs]
  · have h' : ¬ (cpl L K < L.length ∧ cpl L K < K.length) := by
      rw [← hs]; exact fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    rw [dif_neg h, dif_neg h', hs]

theorem ksLt_ne {K L : List (Code × Code)} (h : ksLt K L) : K ≠ L := by
  rintro rfl
  rcases h with ⟨h1, _, _⟩ | ⟨h1, h2⟩
  · exact cpl_ne K K h1 h1 rfl
  · omega

theorem mem_drop_iff {K : List (Code × Code)} {k : ℕ} {e : Code × Code} :
    e ∈ K.drop k ↔ ∃ (i : ℕ) (hi : i < K.length), k ≤ i ∧ K[i] = e := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.length_drop] at hj
    refine ⟨k + j, by omega, by omega, ?_⟩
    rw [List.getElem_drop]
  · rintro ⟨i, hi, ki, rfl⟩
    refine ⟨i - k, by simp; omega, ?_⟩
    rw [List.getElem_drop]
    congr 1; omega

/-! ## 4. Uniform atom–atom characterizations `char_lt` and `char_gt` -/

theorem s1_iff {K L : List (Code × Code)} {y x : Code} {k : ℕ} :
    s1 K L y x k = true ↔
      (∀ e ∈ K.drop k, less e.2 (.atom L x) = true) ∧ less y (.atom L x) = true := by
  unfold s1
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]

/-- On a `valid` right-hand atom, `efun` drops out of `s3`: any equality `d.2 = A` or `x = A`
already implies `less A B = true` by `valid_atom`. -/
theorem s3_iff_of_valid {K L : List (Code × Code)} {y x : Code} {k : ℕ}
    (vB : valid (.atom L x) = true)
    (hs3 : less (.atom K y) (.atom L x) = s3 K L y x k) :
    less (.atom K y) (.atom L x) = true ↔
      (∃ d ∈ L.drop k, less (.atom K y) d.2 = true ∨ d.2 = .atom K y) ∨
      (less (.atom K y) x = true ∨ x = .atom K y) := by
  obtain ⟨-, -, -, -, -, cL, xL⟩ := valid_atom.1 vB
  constructor
  · intro h
    rw [hs3, s3] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_attach,
      true_and, Subtype.exists, decide_eq_true_eq] at h
    rcases h with (⟨d, hd, hlt⟩ | hlt) | ⟨⟨d, hd, heq⟩ | heq, -⟩
    · exact Or.inl ⟨d, hd, Or.inl hlt⟩
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl ⟨d, hd, Or.inr heq⟩
    · exact Or.inr (Or.inr heq)
  · rintro (⟨d, hd, hlt | heq⟩ | (hlt | heq))
    · rw [hs3, s3]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact Or.inl (Or.inl ⟨d, hd, hlt⟩)
    · have := cL d (List.mem_of_mem_drop hd)
      rwa [heq] at this
    · rw [hs3, s3]
      simp only [Bool.or_eq_true]
      exact Or.inl (Or.inr hlt)
    · rw [← heq]; exact xL

/-- Uniform left-smaller atom–atom characterization (`ksLt K L`). -/
theorem char_lt {K L : List (Code × Code)} {y x : Code} (h : ksLt K L) :
    less (.atom K y) (.atom L x) = true ↔
      (∀ e ∈ K.drop (cutK K L), less e.2 (.atom L x) = true) ∧ less y (.atom L x) = true := by
  have hKL : K ≠ L := ksLt_ne h
  rcases h with ⟨h1, h2, hlt | ⟨hp, hc⟩⟩ | ⟨h1, h2⟩
  · have hp : (K[cpl K L]'h1).1 ≠ (L[cpl K L]'h2).1 := ne_of_less hlt
    have hcut : cutK K L = cpl K L := by unfold cutK; rw [dif_pos ⟨h1, h2⟩, if_neg hp]
    rw [hcut, less_pos_lt hKL ⟨h1, h2⟩ hp hlt, s1_iff]
  · have hcut : cutK K L = cpl K L + 1 := by unfold cutK; rw [dif_pos ⟨h1, h2⟩, if_pos hp]
    rw [hcut, less_samepos_lt hKL ⟨h1, h2⟩ hp hc, s1_iff]
  · have hnot : ¬ (cpl K L < K.length ∧ cpl K L < L.length) := fun ⟨hK, _⟩ => by omega
    have hcut : cutK K L = cpl K L := by unfold cutK; rw [dif_neg hnot]
    rw [hcut, less_left_short hKL hnot h2, List.drop_of_length_le h1]
    simp

/-- Uniform right-smaller atom–atom characterization (`ksLt L K`), given asymmetry on the
first differing entry. -/
theorem char_gt {K L : List (Code × Code)} {y x : Code}
    (vB : valid (.atom L x) = true) (h : ksLt L K)
    (hasymm : ∀ (h1 : cpl K L < K.length) (h2 : cpl K L < L.length),
      (less L[cpl K L].1 K[cpl K L].1 = true → less K[cpl K L].1 L[cpl K L].1 = false) ∧
      (less L[cpl K L].2 K[cpl K L].2 = true → less K[cpl K L].2 L[cpl K L].2 = false)) :
    less (.atom K y) (.atom L x) = true ↔
      (∃ d ∈ L.drop (cutK K L), less (.atom K y) d.2 = true ∨ d.2 = .atom K y) ∨
      (less (.atom K y) x = true ∨ x = .atom K y) := by
  have hKL : K ≠ L := (ksLt_ne h).symm
  have hs := cpl_symm K L
  rcases h with ⟨hL, hK, hlt | ⟨hp, hc⟩⟩ | ⟨hL, hK⟩
  · have h1 : cpl K L < K.length := by rw [hs]; exact hK
    have h2 : cpl K L < L.length := by rw [hs]; exact hL
    have hlt' : less (L[cpl K L]'h2).1 (K[cpl K L]'h1).1 = true := by simpa only [hs] using hlt
    have hp : (K[cpl K L]'h1).1 ≠ (L[cpl K L]'h2).1 := (ne_of_less hlt').symm
    have nlt : ¬ less (K[cpl K L]'h1).1 (L[cpl K L]'h2).1 = true := by
      rw [(hasymm h1 h2).1 hlt']; exact Bool.false_ne_true
    have hcut : cutK K L = cpl K L := by unfold cutK; rw [dif_pos ⟨h1, h2⟩, if_neg hp]
    rw [hcut]
    exact s3_iff_of_valid vB (less_pos_gt hKL ⟨h1, h2⟩ hp nlt)
  · have h1 : cpl K L < K.length := by rw [hs]; exact hK
    have h2 : cpl K L < L.length := by rw [hs]; exact hL
    have hp' : (K[cpl K L]'h1).1 = (L[cpl K L]'h2).1 := by simpa only [hs] using hp.symm
    have hc' : less (L[cpl K L]'h2).2 (K[cpl K L]'h1).2 = true := by simpa only [hs] using hc
    have nlt : ¬ less (K[cpl K L]'h1).2 (L[cpl K L]'h2).2 = true := by
      rw [(hasymm h1 h2).2 hc']; exact Bool.false_ne_true
    have hcut : cutK K L = cpl K L + 1 := by unfold cutK; rw [dif_pos ⟨h1, h2⟩, if_pos hp']
    rw [hcut]
    exact s3_iff_of_valid vB (less_samepos_gt hKL ⟨h1, h2⟩ hp' nlt)
  · have hL' : L.length ≤ cpl K L := by rw [hs]; exact hL
    have hnot : ¬ (cpl K L < K.length ∧ cpl K L < L.length) := fun ⟨_, h⟩ => by omega
    have hnL : ¬ cpl K L < L.length := by omega
    have hcut : cutK K L = cpl K L := by unfold cutK; rw [dif_neg hnot]
    rw [hcut, List.drop_of_length_le hL', less_right_short hKL hnot hnL]
    obtain ⟨-, -, -, -, -, -, xL⟩ := valid_atom.1 vB
    constructor
    · intro hl; exact Or.inr (Or.inl hl)
    · rintro (⟨d, hd, _⟩ | (hl | rfl))
      · exact absurd hd List.not_mem_nil
      · exact hl
      · exfalso
        rw [less_right_short hKL hnot hnL, less_irrefl] at xL
        exact Bool.false_ne_true xL

/-! ## 5. Asymmetry and trichotomy -/

/-- Asymmetry and trichotomy for a pair of codes. -/
def AT (a b : Code) : Prop :=
  (less a b = true → less b a = false) ∧ (less a b = true ∨ a = b ∨ less b a = true)

theorem AT.swap {a b : Code} (h : AT a b) : AT b a := by
  refine ⟨fun hba => ?_, ?_⟩
  · cases hab : less a b with
    | false => rfl
    | true => rw [h.1 hab] at hba; exact absurd hba Bool.false_ne_true
  · rcases h.2 with h1 | rfl | h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h1

theorem atom_at_core {S : ℕ} {K L : List (Code × Code)} {y x : Code}
    (IH : ∀ c d : Code, sizeOf c + sizeOf d < S → valid c = true → valid d = true → AT c d)
    (hS : sizeOf (Code.atom K y) + sizeOf (Code.atom L x) ≤ S)
    (vA : valid (.atom K y) = true) (vB : valid (.atom L x) = true)
    (hKL : ksLt K L) : AT (.atom K y) (.atom L x) := by
  obtain ⟨vK, vy, -, -, -, -, -⟩ := valid_atom.1 vA
  obtain ⟨vL, -, -, -, -, -, -⟩ := valid_atom.1 vB
  have hlt := char_lt (y := y) (x := x) hKL
  have hgt := char_gt (K := L) (L := K) (y := x) (x := y) vA hKL (fun h1 h2 => by
    have mL : L[cpl L K] ∈ L := List.getElem_mem h1
    have mK : K[cpl L K] ∈ K := List.getElem_mem h2
    have s1L := sz_atom_fst mL x; have s2L := sz_atom_snd mL x
    have s1K := sz_atom_fst mK y; have s2K := sz_atom_snd mK y
    exact ⟨(IH _ _ (by omega) (vK _ mK).1 (vL _ mL).1).1,
      (IH _ _ (by omega) (vK _ mK).2 (vL _ mL).2).1⟩)
  rw [cutK_symm L K] at hgt
  refine ⟨fun hab => ?_, ?_⟩
  · obtain ⟨hdrop, hyB⟩ := hlt.1 hab
    cases hba : less (.atom L x) (.atom K y) with
    | false => rfl
    | true =>
      exfalso
      rcases hgt.1 hba with ⟨e, he, h1 | h1⟩ | (h1 | h1)
      · have me : e ∈ K := List.mem_of_mem_drop he
        have se := sz_atom_snd me y
        have heB := hdrop e he
        rw [(IH e.2 (.atom L x) (by omega) (vK e me).2 vB).1 heB] at h1
        exact Bool.false_ne_true h1
      · have heB := hdrop e he
        rw [h1, less_irrefl] at heB
        exact Bool.false_ne_true heB
      · have sy := sz_atom_arg K y
        rw [(IH y (.atom L x) (by omega) vy vB).1 hyB] at h1
        exact Bool.false_ne_true h1
      · rw [h1, less_irrefl] at hyB
        exact Bool.false_ne_true hyB
  · cases hab : less (.atom K y) (.atom L x) with
    | true => exact Or.inl rfl
    | false =>
      right; right
      apply hgt.2
      by_cases hyB : less y (.atom L x) = true
      · left
        have hall : ¬ ((K.drop (cutK K L)).all (fun e => less e.2 (.atom L x)) = true) := by
          intro h
          have : less (.atom K y) (.atom L x) = true :=
            hlt.2 ⟨List.all_eq_true.1 h, hyB⟩
          rw [hab] at this; exact Bool.false_ne_true this
        have hex : (K.drop (cutK K L)).any (fun e => !less e.2 (.atom L x)) = true := by
          cases hallb : (K.drop (cutK K L)).all (fun e => less e.2 (.atom L x)) with
          | true => exact (hall hallb).elim
          | false =>
            rw [List.all_eq_false] at hallb
            obtain ⟨e, he, hne⟩ := hallb
            exact List.any_eq_true.2 ⟨e, he, by simp [hne]⟩
        obtain ⟨e, he, hne⟩ := List.any_eq_true.1 hex
        have me : e ∈ K := List.mem_of_mem_drop he
        have se := sz_atom_snd me y
        have hfalse : less e.2 (.atom L x) = false := by simpa using hne
        refine ⟨e, he, ?_⟩
        rcases (IH e.2 (.atom L x) (by omega) (vK e me).2 vB).2 with h1 | h1 | h1
        · rw [hfalse] at h1; exact absurd h1 Bool.false_ne_true
        · exact Or.inr h1
        · exact Or.inl h1
      · right
        have sy := sz_atom_arg K y
        rcases (IH y (.atom L x) (by omega) vy vB).2 with h1 | h1 | h1
        · exact (hyB h1).elim
        · exact Or.inr h1
        · exact Or.inl h1

theorem at_main : ∀ (S : ℕ) (a b : Code), sizeOf a + sizeOf b < S →
    valid a = true → valid b = true → AT a b := by
  intro S
  induction S with
  | zero => intro a b h; omega
  | succ S ih =>
    intro a b hS va vb
    have IH : ∀ c d : Code, sizeOf c + sizeOf d < sizeOf a + sizeOf b →
        valid c = true → valid d = true → AT c d := fun c d h => ih c d (by omega)
    cases a with
    | zero =>
      cases b with
      | zero => exact ⟨fun h => by simp [less] at h, Or.inr (Or.inl rfl)⟩
      | atom L x => exact ⟨fun _ => less_zero_right _, Or.inl (less_zero_left (by simp))⟩
      | node f m s => exact ⟨fun _ => less_zero_right _, Or.inl (less_zero_left (by simp))⟩
    | atom K y =>
      cases b with
      | zero =>
        exact ⟨fun h => by rw [less_zero_right] at h; exact absurd h Bool.false_ne_true,
          Or.inr (Or.inr (less_zero_left (by simp)))⟩
      | atom L x =>
        obtain ⟨vK, vy, -, -, -, -, -⟩ := valid_atom.1 va
        obtain ⟨vL, vx, -, -, -, -, -⟩ := valid_atom.1 vb
        by_cases hKL : K = L
        · subst hKL
          have h := IH y x (by have := sz_atom_arg K y; have := sz_atom_arg K x; omega) vy vx
          rw [AT, less_atom_same, less_atom_same]
          refine ⟨h.1, ?_⟩
          rcases h.2 with h1 | rfl | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h1)
        · by_cases hlen : cpl K L < K.length ∧ cpl K L < L.length
          · have mK : K[cpl K L] ∈ K := List.getElem_mem hlen.1
            have mL : L[cpl K L] ∈ L := List.getElem_mem hlen.2
            have hne := cpl_ne K L hlen.1 hlen.2
            have s1K := sz_atom_fst mK y; have s1L := sz_atom_fst mL x
            have s2K := sz_atom_snd mK y; have s2L := sz_atom_snd mL x
            have AT1 := IH _ _ (by omega) (vK _ mK).1 (vL _ mL).1
            rcases AT1.2 with hp | hp | hp
            · exact atom_at_core IH le_rfl va vb (Or.inl ⟨hlen.1, hlen.2, Or.inl hp⟩)
            · have AT2 := IH _ _ (by omega) (vK _ mK).2 (vL _ mL).2
              rcases AT2.2 with hc | hc | hc
              · exact atom_at_core IH le_rfl va vb (Or.inl ⟨hlen.1, hlen.2, Or.inr ⟨hp, hc⟩⟩)
              · exact (hne (Prod.ext hp hc)).elim
              · have hs := cpl_symm K L
                have hLK : ksLt L K := Or.inl ⟨by rw [← hs]; exact hlen.2, by rw [← hs]; exact hlen.1,
                  Or.inr ⟨by simpa only [hs] using hp.symm, by simpa only [hs] using hc⟩⟩
                exact (atom_at_core (fun c d h => IH c d (by omega)) (by omega) vb va hLK).swap
            · have hs := cpl_symm K L
              have hLK : ksLt L K := Or.inl ⟨by rw [← hs]; exact hlen.2, by rw [← hs]; exact hlen.1,
                Or.inl (by simpa only [hs] using hp)⟩
              exact (atom_at_core (fun c d h => IH c d (by omega)) (by omega) vb va hLK).swap
          · by_cases hL : cpl K L < L.length
            · have hK : K.length ≤ cpl K L := by
                have := (cpl_spec K L).2.1; omega
              exact atom_at_core IH le_rfl va vb (Or.inr ⟨hK, hL⟩)
            · have hL' : L.length ≤ cpl K L := by omega
              have hK : cpl K L < K.length := by
                by_contra hK'
                exact hKL (eq_of_cpl (by omega) hL')
              have hs := cpl_symm K L
              have hLK : ksLt L K := Or.inr ⟨by rw [← hs]; exact hL', by rw [← hs]; exact hK⟩
              exact (atom_at_core (fun c d h => IH c d (by omega)) (by omega) vb va hLK).swap
      | node f m s =>
        obtain ⟨vf, -, m0, -, nofm⟩ := valid_node.1 vb
        have h := IH (.atom K y) f (by have := sz_node_exp f s m; omega) va vf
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
        exact ⟨fun h => by rw [less_zero_right] at h; exact absurd h Bool.false_ne_true,
          Or.inr (Or.inr (less_zero_left (by simp)))⟩
      | atom L x =>
        have h := IH e (.atom L x) (by have := sz_node_exp e r n; omega) ve vb
        refine ⟨fun hab => ?_, ?_⟩
        · rw [less_node_atom] at hab
          have h1 := h.1 hab
          cases hba : less (.atom L x) (.node e n r) with
          | false => rfl
          | true =>
            rcases (less_atom_node _ _ _ _ _).1 hba with h' | ⟨rfl, -⟩
            · rw [h1] at h'; exact absurd h' Bool.false_ne_true
            · rw [less_irrefl] at hab; exact absurd hab Bool.false_ne_true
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
        have he := IH e f (by have := sz_node_exp e r n; have := sz_node_exp f s m; omega) ve vf
        have hr := IH r s (by have := sz_node_rem e r n; have := sz_node_rem f s m; omega) vr vs
        refine ⟨fun hab => ?_, ?_⟩
        · cases hba : less (.node f m s) (.node e n r) with
          | false => rfl
          | true =>
            exfalso
            rcases (less_node_node _ _ _ _ _ _).1 hab with h1 | ⟨rfl, h1⟩ <;>
              rcases (less_node_node _ _ _ _ _ _).1 hba with h2 | ⟨e2, h2⟩
            · rw [he.1 h1] at h2; exact Bool.false_ne_true h2
            · subst e2; rw [less_irrefl] at h1; exact Bool.false_ne_true h1
            · rw [less_irrefl] at h2; exact Bool.false_ne_true h2
            · rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
              · omega
              · omega
              · omega
              · rw [hr.1 h1] at h2; exact Bool.false_ne_true h2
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

theorem no_le {b d : Code} (vb : valid b = true) (vd : valid d = true)
    (hdb : less d b = true) (h : less b d = true ∨ d = b) : False := by
  rcases h with h | rfl
  · rw [less_asymm vd vb hdb] at h; exact Bool.false_ne_true h
  · rw [less_irrefl] at hdb; exact Bool.false_ne_true hdb

/-- Right-smaller atom–atom characterization (`ksLt L K`) using `less_asymm`. -/
theorem char_gt' {K L : List (Code × Code)} {y x : Code}
    (vA : valid (.atom K y) = true) (vB : valid (.atom L x) = true) (h : ksLt L K) :
    less (.atom K y) (.atom L x) = true ↔
      (∃ d ∈ L.drop (cutK K L), less (.atom K y) d.2 = true ∨ d.2 = .atom K y) ∨
      (less (.atom K y) x = true ∨ x = .atom K y) := by
  obtain ⟨vK, -, -, -, -, -, -⟩ := valid_atom.1 vA
  obtain ⟨vL, -, -, -, -, -, -⟩ := valid_atom.1 vB
  exact char_gt vB h (fun h1 h2 =>
    ⟨less_asymm (vL _ (List.getElem_mem h2)).1 (vK _ (List.getElem_mem h1)).1,
     less_asymm (vL _ (List.getElem_mem h2)).2 (vK _ (List.getElem_mem h1)).2⟩)

theorem entryLt_asymm {e d : Code × Code}
    (ve : valid e.1 = true ∧ valid e.2 = true) (vd : valid d.1 = true ∧ valid d.2 = true)
    (h1 : entryLt e d) (h2 : entryLt d e) : False := by
  rcases h1 with h1 | ⟨hp, hc⟩ <;> rcases h2 with h2 | ⟨hp2, hc2⟩
  · rw [less_asymm ve.1 vd.1 h1] at h2; exact Bool.false_ne_true h2
  · rw [hp2, less_irrefl] at h1; exact Bool.false_ne_true h1
  · rw [hp, less_irrefl] at h2; exact Bool.false_ne_true h2
  · rw [less_asymm ve.2 vd.2 hc] at hc2; exact Bool.false_ne_true hc2

theorem ksLt_asymm {K L : List (Code × Code)}
    (vK : ∀ e ∈ K, valid e.1 = true ∧ valid e.2 = true)
    (vL : ∀ d ∈ L, valid d.1 = true ∧ valid d.2 = true)
    (h1 : ksLt K L) (h2 : ksLt L K) : False := by
  have hs := cpl_symm K L
  rcases h1 with ⟨h1K, h1L, he1⟩ | ⟨h1K, h1L⟩ <;> rcases h2 with ⟨h2L, h2K, he2⟩ | ⟨h2L, h2K⟩
  · have he2' : entryLt (L[cpl K L]'h1L) (K[cpl K L]'h1K) := by simpa only [hs] using he2
    exact entryLt_asymm (vK _ (List.getElem_mem h1K)) (vL _ (List.getElem_mem h1L)) he1 he2'
  · omega
  · omega
  · omega

theorem ksLt_trichotomy {K L : List (Code × Code)}
    (vK : ∀ e ∈ K, valid e.1 = true ∧ valid e.2 = true)
    (vL : ∀ d ∈ L, valid d.1 = true ∧ valid d.2 = true) :
    ksLt K L ∨ K = L ∨ ksLt L K := by
  by_cases hKL : K = L
  · exact Or.inr (Or.inl hKL)
  · by_cases hlen : cpl K L < K.length ∧ cpl K L < L.length
    · have mK : K[cpl K L] ∈ K := List.getElem_mem hlen.1
      have mL : L[cpl K L] ∈ L := List.getElem_mem hlen.2
      have hne := cpl_ne K L hlen.1 hlen.2
      have hs := cpl_symm K L
      rcases less_trichotomy (vK _ mK).1 (vL _ mL).1 with hp | hp | hp
      · exact Or.inl (Or.inl ⟨hlen.1, hlen.2, Or.inl hp⟩)
      · rcases less_trichotomy (vK _ mK).2 (vL _ mL).2 with hc | hc | hc
        · exact Or.inl (Or.inl ⟨hlen.1, hlen.2, Or.inr ⟨hp, hc⟩⟩)
        · exact (hne (Prod.ext hp hc)).elim
        · exact Or.inr (Or.inr (Or.inl ⟨by rw [← hs]; exact hlen.2, by rw [← hs]; exact hlen.1,
            Or.inr ⟨by simpa only [hs] using hp.symm, by simpa only [hs] using hc⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [← hs]; exact hlen.2, by rw [← hs]; exact hlen.1,
          Or.inl (by simpa only [hs] using hp)⟩))
    · by_cases hL : cpl K L < L.length
      · exact Or.inl (Or.inr ⟨by have := (cpl_spec K L).2.1; omega, hL⟩)
      · have hL' : L.length ≤ cpl K L := by omega
        have hK : cpl K L < K.length := by
          by_contra hK'
          exact hKL (eq_of_cpl (by omega) hL')
        have hs := cpl_symm K L
        exact Or.inr (Or.inr (Or.inr ⟨by rw [← hs]; exact hL', by rw [← hs]; exact hK⟩))

/-! ## 6. Transitivity -/

theorem cutK_ge_cpl (K L : List (Code × Code)) : cpl K L ≤ cutK K L := by
  unfold cutK
  split_ifs <;> omega

theorem cutK_le_cpl_succ (K L : List (Code × Code)) : cutK K L ≤ cpl K L + 1 := by
  unfold cutK
  split_ifs <;> omega

theorem entryLt_trans {e d f : Code × Code}
    (ht1 : less e.1 d.1 = true → less d.1 f.1 = true → less e.1 f.1 = true)
    (ht2 : less e.2 d.2 = true → less d.2 f.2 = true → less e.2 f.2 = true)
    (h1 : entryLt e d) (h2 : entryLt d f) : entryLt e f := by
  rcases h1 with h1 | ⟨hp1, hc1⟩ <;> rcases h2 with h2 | ⟨hp2, hc2⟩
  · exact Or.inl (ht1 h1 h2)
  · exact Or.inl (hp2 ▸ h1)
  · exact Or.inl (hp1 ▸ h2)
  · exact Or.inr ⟨hp1.trans hp2, ht2 hc1 hc2⟩

theorem ksLt_trans {S : ℕ} {K L M : List (Code × Code)} {y x z : Code}
    (IH : ∀ a b c : Code, sizeOf a + sizeOf b + sizeOf c < S →
      valid a = true → valid b = true → valid c = true →
      less a b = true → less b c = true → less a c = true)
    (hS : sizeOf (Code.atom K y) + sizeOf (Code.atom L x) + sizeOf (Code.atom M z) ≤ S)
    (vK : ∀ e ∈ K, valid e.1 = true ∧ valid e.2 = true)
    (vL : ∀ d ∈ L, valid d.1 = true ∧ valid d.2 = true)
    (vM : ∀ f ∈ M, valid f.1 = true ∧ valid f.2 = true)
    (hKL : ksLt K L) (hLM : ksLt L M) : ksLt K M := by
  set n1 := cpl K L
  set n2 := cpl L M
  have s1 := cpl_spec K L
  have s2 := cpl_spec L M
  rcases lt_trichotomy n1 n2 with h12 | h12 | h21
  · have hKM : cpl K M = n1 := cpl_eq_left_of_lt h12
    have hM1 : n1 < M.length := by omega
    have hL1 : n1 < L.length := by omega
    have eqLM : L[n1]'hL1 = M[n1]'hM1 := cpl_getElem_eq h12 hL1 hM1
    rcases hKL with ⟨hK1, _, he⟩ | ⟨hK1, _⟩
    · refine Or.inl ⟨by rw [hKM]; exact hK1, by rw [hKM]; exact hM1, ?_⟩
      simpa only [hKM, ← eqLM] using he
    · exact Or.inr ⟨by rw [hKM]; exact hK1, by rw [hKM]; exact hM1⟩
  · have hKM_ge : n1 ≤ cpl K M := by have := cpl_ge_min K L M; omega
    rcases hKL with ⟨hK1, hL1, he1⟩ | ⟨hK1, hL1⟩
    · rcases hLM with ⟨hL2, hM2, he2⟩ | ⟨hL2, _⟩
      · have hM1 : n1 < M.length := by omega
        have mK : K[n1] ∈ K := List.getElem_mem hK1
        have mL : L[n1] ∈ L := List.getElem_mem hL1
        have mM : M[n1] ∈ M := List.getElem_mem hM1
        have sz1K := sz_atom_fst mK y; have sz2K := sz_atom_snd mK y
        have sz1L := sz_atom_fst mL x; have sz2L := sz_atom_snd mL x
        have sz1M := sz_atom_fst mM z; have sz2M := sz_atom_snd mM z
        have he2' : entryLt (L[n1]'hL1) (M[n1]'hM1) := by
          have h21' : cpl L M = n1 := h12.symm
          simpa only [h21'] using he2
        have he13 : entryLt (K[n1]'hK1) (M[n1]'hM1) :=
          entryLt_trans
            (IH _ _ _ (by omega) (vK _ mK).1 (vL _ mL).1 (vM _ mM).1)
            (IH _ _ _ (by omega) (vK _ mK).2 (vL _ mL).2 (vM _ mM).2)
            he1 he2'
        have hKM_eq : cpl K M = n1 := by
          by_contra hne
          have hgt : n1 < cpl K M := by omega
          have heq := cpl_getElem_eq hgt hK1 hM1
          rcases he13 with h1 | ⟨_, h2⟩
          · rw [heq, less_irrefl] at h1; exact Bool.false_ne_true h1
          · rw [heq, less_irrefl] at h2; exact Bool.false_ne_true h2
        exact Or.inl ⟨by rw [hKM_eq]; exact hK1, by rw [hKM_eq]; exact hM1,
          by simpa only [hKM_eq] using he13⟩
      · omega
    · have hM1 : n1 < M.length := by
        rcases hLM with ⟨_, hM2, _⟩ | ⟨_, hM2⟩ <;> omega
      have hKM_le : cpl K M ≤ K.length := (cpl_spec K M).2.1
      have hKM_eq : cpl K M = n1 := by omega
      exact Or.inr ⟨by rw [hKM_eq]; exact hK1, by rw [hKM_eq]; exact hM1⟩
  · have hKM : cpl K M = n2 := cpl_eq_right_of_lt h21
    have hK2 : n2 < K.length := by omega
    have hL2 : n2 < L.length := by omega
    have eqKL : K[n2]'hK2 = L[n2]'hL2 := cpl_getElem_eq h21 hK2 hL2
    rcases hLM with ⟨_, hM2, he⟩ | ⟨hL2', _⟩
    · refine Or.inl ⟨by rw [hKM]; exact hK2, by rw [hKM]; exact hM2, ?_⟩
      simpa only [hKM, eqKL] using he
    · omega

private theorem cutK_eq_left_of_lt {K L M : List (Code × Code)}
    (h12 : cpl K L < cpl L M) : cutK K M = cutK K L := by
  have h31 : cpl K M = cpl K L := cpl_eq_left_of_lt h12
  have hL1 : cpl K L < L.length := by have := (cpl_spec L M).2.1; omega
  have hM1 : cpl K L < M.length := by have := (cpl_spec L M).2.2; omega
  have eqLM := cpl_getElem_eq h12 hL1 hM1
  unfold cutK
  by_cases hK1 : cpl K L < K.length
  · rw [dif_pos ⟨by rw [h31]; exact hK1, by rw [h31]; exact hM1⟩, dif_pos ⟨hK1, hL1⟩]
    simp only [h31, ← eqLM]
  · rw [dif_neg (by rw [h31]; exact fun h => hK1 h.1), dif_neg (fun h => hK1 h.1), h31]

private theorem cutK_eq_right_of_lt {K L M : List (Code × Code)}
    (h21 : cpl L M < cpl K L) : cutK K M = cutK L M := by
  have h32 : cpl K M = cpl L M := cpl_eq_right_of_lt h21
  have hK2 : cpl L M < K.length := by have := (cpl_spec K L).2.1; omega
  have hL2 : cpl L M < L.length := by have := (cpl_spec K L).2.2; omega
  have eqKL := cpl_getElem_eq h21 hK2 hL2
  unfold cutK
  by_cases hM2 : cpl L M < M.length
  · rw [dif_pos ⟨by rw [h32]; exact hK2, by rw [h32]; exact hM2⟩, dif_pos ⟨hL2, hM2⟩]
    simp only [h32, eqKL]
  · rw [dif_neg (by rw [h32]; exact fun h => hM2 h.2), dif_neg (fun h => hM2 h.2), h32]

private theorem cutK_eq_of_lt_cpl {K L M : List (Code × Code)}
    (h12 : cpl K L = cpl L M) (hgt : cpl K L < cpl K M) : cutK K L = cutK L M := by
  have hK1 : cpl K L < K.length := by have := (cpl_spec K M).2.1; omega
  have hM1 : cpl K L < M.length := by have := (cpl_spec K M).2.2; omega
  have eqKM1 := cpl_getElem_eq hgt hK1 hM1
  unfold cutK
  by_cases hL1 : cpl K L < L.length
  · rw [dif_pos ⟨hK1, hL1⟩, dif_pos ⟨by rw [← h12]; exact hL1, by rw [← h12]; exact hM1⟩]
    simp only [← h12, eqKM1, eq_comm]
  · rw [dif_neg (fun h => hL1 h.2), dif_neg (by rw [← h12]; exact fun h => hL1 h.1), h12]

theorem tr_atoms {S : ℕ} {K L M : List (Code × Code)} {y x z : Code}
    (IH : ∀ a b c : Code, sizeOf a + sizeOf b + sizeOf c < S →
      valid a = true → valid b = true → valid c = true →
      less a b = true → less b c = true → less a c = true)
    (hS : sizeOf (Code.atom K y) + sizeOf (Code.atom L x) + sizeOf (Code.atom M z) ≤ S)
    (vA : valid (.atom K y) = true) (vB : valid (.atom L x) = true) (vC : valid (.atom M z) = true)
    (hAB : less (.atom K y) (.atom L x) = true) (hBC : less (.atom L x) (.atom M z) = true) :
    less (.atom K y) (.atom M z) = true := by
  set A := Code.atom K y
  set B := Code.atom L x
  set C := Code.atom M z
  have hSA : sizeOf A = sizeOf (Code.atom K y) := rfl
  have hSB : sizeOf B = sizeOf (Code.atom L x) := rfl
  have hSC : sizeOf C = sizeOf (Code.atom M z) := rfl
  obtain ⟨vK, vy, -, -, -, -, -⟩ := valid_atom.1 vA
  obtain ⟨vL, vx, -, -, -, -, -⟩ := valid_atom.1 vB
  obtain ⟨vM, vz, -, -, -, -, -⟩ := valid_atom.1 vC
  have sy := sz_atom_arg K y; have sx := sz_atom_arg L x; have sz := sz_atom_arg M z
  -- Helper: `less A u ∨ u = A` and `less u C` gives `less A C` when `sizeOf u < sizeOf B`.
  have le_trans_left : ∀ u, sizeOf u < sizeOf B → valid u = true →
      (less A u = true ∨ u = A) → less u C = true → less A C = true := by
    intro u su vu hAu huC
    rcases hAu with hAu | rfl
    · exact IH A u C (by omega) vA vu vC hAu huC
    · exact huC
  -- Helper: `less A B` and `less B u ∨ u = B` gives `less A u` when `sizeOf u < sizeOf C`.
  have le_trans_right : ∀ u, sizeOf u < sizeOf C → valid u = true →
      (less B u = true ∨ u = B) → less A u = true := by
    intro u su vu hBu
    rcases hBu with hBu | rfl
    · exact IH A B u (by omega) vA vB vu hAB hBu
    · exact hAB
  -- Equality cases on `K, L, M`
  by_cases hKL_eq : K = L
  · subst hKL_eq
    have hyx : less y x = true := by rwa [less_atom_same] at hAB
    rcases ksLt_trichotomy vK vM with hKM | rfl | hMK
    · obtain ⟨hdrop, hxC⟩ := (char_lt hKM).1 hBC
      exact (char_lt hKM).2 ⟨hdrop, IH y x C (by omega) vy vx vC hyx hxC⟩
    · rw [less_atom_same] at hBC ⊢
      exact IH y x z (by omega) vy vx vz hyx hBC
    · rcases (char_gt' vB vC hMK).1 hBC with ⟨f, hf, hBf⟩ | hBz
      · have mf : f ∈ M := List.mem_of_mem_drop hf
        have sf := sz_atom_snd mf z
        exact (char_gt' vA vC hMK).2 (Or.inl ⟨f, hf, Or.inl (le_trans_right f.2 sf (vM f mf).2 hBf)⟩)
      · exact (char_gt' vA vC hMK).2 (Or.inr (Or.inl (le_trans_right z sz vz hBz)))
  by_cases hLM_eq : L = M
  · subst hLM_eq
    have hxz : less x z = true := by rwa [less_atom_same] at hBC
    rcases ksLt_trichotomy vK vL with hKL | hKL | hLK
    · obtain ⟨hdrop, hyB⟩ := (char_lt hKL).1 hAB
      refine (char_lt hKL).2 ⟨fun e he => ?_, IH y B C (by omega) vy vB vC hyB hBC⟩
      have me : e ∈ K := List.mem_of_mem_drop he
      have se := sz_atom_snd me y
      exact IH e.2 B C (by omega) (vK e me).2 vB vC (hdrop e he) hBC
    · exact (hKL_eq hKL).elim
    · rcases (char_gt' vA vB hLK).1 hAB with ⟨d, hd, hAd⟩ | hAx
      · exact (char_gt' vA vC hLK).2 (Or.inl ⟨d, hd, hAd⟩)
      · have hAz : less A z = true := by
          rcases hAx with hAx | rfl
          · exact IH A x z (by omega) vA vx vz hAx hxz
          · exact hxz
        exact (char_gt' vA vC hLK).2 (Or.inr (Or.inl hAz))
  by_cases hKM_eq : K = M
  · subst hKM_eq
    rw [less_atom_same]
    rcases ksLt_trichotomy vK vL with hKL | hKL | hLK
    · obtain ⟨hdrop, hyB⟩ := (char_lt hKL).1 hAB
      rcases (char_gt' vB vC hKL).1 hBC with ⟨e, he, hBe⟩ | hBz
      · exfalso
        have me : e ∈ K := List.mem_of_mem_drop he
        rw [cutK_symm L K] at he
        exact no_le vB (vK e me).2 (hdrop e he) hBe
      · rcases hBz with hBz | rfl
        · exact IH y B z (by omega) vy vB vz hyB hBz
        · exact hyB
    · exact (hKL_eq hKL).elim
    · obtain ⟨hdrop, hxC⟩ := (char_lt hLK).1 hBC
      rcases (char_gt' vA vB hLK).1 hAB with ⟨d, hd, hAd⟩ | hAx
      · have md : d ∈ L := List.mem_of_mem_drop hd
        have sd := sz_atom_snd md x
        rw [cutK_symm K L] at hd
        have hAC := le_trans_left d.2 sd (vL d md).2 hAd (hdrop d hd)
        rwa [less_atom_same] at hAC
      · have hAC := le_trans_left x sx vx hAx hxC
        rwa [less_atom_same] at hAC
  -- Now K, L, M are pairwise distinct. Split on `ksLt` for `(K, L)` and `(L, M)`.
  rcases ksLt_trichotomy vK vL with hKL | hKL | hLK
  · -- `ksLt K L`
    rcases ksLt_trichotomy vL vM with hLM | hLM | hML
    · -- Case 1: `ksLt K L ∧ ksLt L M`
      have hKM : ksLt K M := ksLt_trans IH hS vK vL vM hKL hLM
      obtain ⟨hdropA, hyB⟩ := (char_lt hKL).1 hAB
      obtain ⟨hdropB, _⟩ := (char_lt hLM).1 hBC
      refine (char_lt hKM).2 ⟨fun e he => ?_, IH y B C (by omega) vy vB vC hyB hBC⟩
      obtain ⟨i, hiK, hci, rfl⟩ := mem_drop_iff.1 he
      by_cases hige : cutK K L ≤ i
      · have heKL : K[i] ∈ K.drop (cutK K L) := mem_drop_iff.2 ⟨i, hiK, hige, rfl⟩
        have se := sz_atom_snd (List.getElem_mem hiK) y
        exact IH K[i].2 B C (by omega) (vK _ (List.getElem_mem hiK)).2 vB vC (hdropA _ heKL) hBC
      · -- `cutK K M ≤ i < cutK K L`
        have hc1 := cutK_le_cpl_succ K L
        have hc3 := cutK_ge_cpl K M
        rcases lt_trichotomy (cpl K L) (cpl L M) with h12 | h12 | h21
        · have hcut_eq := cutK_eq_left_of_lt h12; omega
        · -- `cpl K L = cpl L M`, so `cpl K M = cpl K L`, `i = cpl K L`, `cutK K L = cpl K L + 1`, `cutK K M = cpl K L`
          have h31_ge : cpl K L ≤ cpl K M := by have := cpl_ge_min K L M; omega
          have hi_eq : i = cpl K L := by omega
          subst hi_eq
          have h31 : cpl K M = cpl K L := by omega
          have hcutKL : cutK K L = cpl K L + 1 := by omega
          have hcutKM : cutK K M = cpl K L := by omega
          have hL1 : cpl K L < L.length := by
            unfold cutK at hcutKL; split_ifs at hcutKL with h _ <;> omega
          have hpKL : (K[cpl K L]'hiK).1 = (L[cpl K L]'hL1).1 := by
            unfold cutK at hcutKL; split_ifs at hcutKL with h hp <;> first | exact hp | omega
          have hcKL : less (K[cpl K L]'hiK).2 (L[cpl K L]'hL1).2 = true := by
            rcases hKL with ⟨_, _, h1 | ⟨_, hc⟩⟩ | ⟨hK', _⟩
            · rw [hpKL, less_irrefl] at h1; exact absurd h1 Bool.false_ne_true
            · exact hc
            · omega
          have hcutLM : cutK L M = cpl K L := by
            have hM1 : cpl K L < M.length := by
              rcases hLM with ⟨_, hM', _⟩ | ⟨_, hM'⟩ <;> omega
            have hpLM : (L[cpl K L]'hL1).1 ≠ (M[cpl K L]'hM1).1 := by
              intro hp2
              have hpKM : (K[cpl K L]'hiK).1 = (M[cpl K L]'hM1).1 := hpKL.trans hp2
              have : cutK K M = cpl K L + 1 := by
                unfold cutK
                rw [dif_pos ⟨by rw [h31]; exact hiK, by rw [h31]; exact hM1⟩,
                  if_pos (by simpa only [h31] using hpKM), h31]
              omega
            unfold cutK
            rw [dif_pos ⟨by rw [← h12]; exact hL1, by rw [← h12]; exact hM1⟩,
              if_neg (by simpa only [← h12] using hpLM), ← h12]
          have hL_mem : L[cpl K L] ∈ L.drop (cutK L M) := mem_drop_iff.2 ⟨cpl K L, hL1, by omega, rfl⟩
          have hLC := hdropB _ hL_mem
          have sK := sz_atom_snd (List.getElem_mem hiK) y
          have sL := sz_atom_snd (List.getElem_mem hL1) x
          exact IH _ _ C (by omega) (vK _ (List.getElem_mem hiK)).2 (vL _ (List.getElem_mem hL1)).2 vC hcKL hLC
        · -- `cpl L M < cpl K L`, so `cutK K M = cutK L M`
          have hcut_eq := cutK_eq_right_of_lt h21
          by_cases hin1 : i < cpl K L
          · have hLi : i < L.length := by have := (cpl_spec K L).2.2; omega
            have eqKL := cpl_getElem_eq hin1 hiK hLi
            have hL_mem : L[i] ∈ L.drop (cutK L M) := mem_drop_iff.2 ⟨i, hLi, by omega, rfl⟩
            rw [eqKL]; exact hdropB _ hL_mem
          · have hi_eq : i = cpl K L := by omega
            subst hi_eq
            have hcutKL : cutK K L = cpl K L + 1 := by omega
            have hL1 : cpl K L < L.length := by
              unfold cutK at hcutKL; split_ifs at hcutKL with h _ <;> omega
            have hpKL : (K[cpl K L]'hiK).1 = (L[cpl K L]'hL1).1 := by
              unfold cutK at hcutKL; split_ifs at hcutKL with h hp <;> first | exact hp | omega
            have hcKL : less (K[cpl K L]'hiK).2 (L[cpl K L]'hL1).2 = true := by
              rcases hKL with ⟨_, _, h1 | ⟨_, hc⟩⟩ | ⟨hK', _⟩
              · rw [hpKL, less_irrefl] at h1; exact absurd h1 Bool.false_ne_true
              · exact hc
              · omega
            have hL_mem : L[cpl K L] ∈ L.drop (cutK L M) := by
              have := cutK_le_cpl_succ L M
              exact mem_drop_iff.2 ⟨cpl K L, hL1, by omega, rfl⟩
            have hLC := hdropB _ hL_mem
            have sK := sz_atom_snd (List.getElem_mem hiK) y
            have sL := sz_atom_snd (List.getElem_mem hL1) x
            exact IH _ _ C (by omega) (vK _ (List.getElem_mem hiK)).2 (vL _ (List.getElem_mem hL1)).2 vC hcKL hLC
    · exact (hLM_eq hLM).elim
    · -- Case 4: `ksLt K L ∧ ksLt M L`
      obtain ⟨hdropA, hyB⟩ := (char_lt hKL).1 hAB
      rcases ksLt_trichotomy vK vM with hKM | hKM | hMK
      · -- Subcase 4a: `ksLt K M`. Here `cutK K L ≤ cutK K M` always!
        have hcut_le : cutK K L ≤ cutK K M := by
          have hc1 := cutK_le_cpl_succ K L
          have hc3 := cutK_ge_cpl K M
          rcases lt_trichotomy (cpl K L) (cpl L M) with h12 | h12 | h21
          · have := cutK_eq_left_of_lt h12; omega
          · have h31_ge : cpl K L ≤ cpl K M := by have := cpl_ge_min K L M; omega
            by_cases h31 : cpl K M = cpl K L
            · by_contra hlt
              have hcutKL : cutK K L = cpl K L + 1 := by omega
              have hcutKM : cutK K M = cpl K L := by omega
              have hK1 : cpl K L < K.length := by
                unfold cutK at hcutKL; split_ifs at hcutKL with h _ <;> omega
              have hL1 : cpl K L < L.length := by
                unfold cutK at hcutKL; split_ifs at hcutKL with h _ <;> omega
              have hpKL : (K[cpl K L]'hK1).1 = (L[cpl K L]'hL1).1 := by
                unfold cutK at hcutKL; split_ifs at hcutKL with h hp <;> first | exact hp | omega
              rcases hKM with ⟨_, hM3, h1 | ⟨hpKM, _⟩⟩ | ⟨hK3, _⟩
              · have hM1 : cpl K L < M.length := by omega
                have h1' : less (K[cpl K L]'hK1).1 (M[cpl K L]'hM1).1 = true := by simpa only [h31] using h1
                rw [hpKL] at h1'
                have hLM : ksLt L M := Or.inl ⟨by rw [← h12]; exact hL1, by rw [← h12]; exact hM1,
                  Or.inl (by simpa only [← h12] using h1')⟩
                exact ksLt_asymm vL vM hLM hML
              · have hM1 : cpl K L < M.length := by omega
                have : cutK K M = cpl K L + 1 := by
                  unfold cutK; rw [dif_pos ⟨by rw [h31]; exact hK1, by rw [h31]; exact hM1⟩,
                    if_pos hpKM, h31]
                omega
              · omega
            · omega
          · exfalso
            have h32 : cpl K M = cpl L M := cpl_eq_right_of_lt h21
            have hK2 : cpl L M < K.length := by have := (cpl_spec K L).2.1; omega
            have hL2 : cpl L M < L.length := by have := (cpl_spec K L).2.2; omega
            have eqKL := cpl_getElem_eq h21 hK2 hL2
            have hs := cpl_symm M L
            have hMK : ksLt M K := by
              have hsKM := cpl_symm M K
              rcases hML with ⟨hM2, _, he⟩ | ⟨hM2, _⟩
              · refine Or.inl ⟨by rw [hsKM, h32, ← hs]; exact hM2,
                  by rw [hsKM, h32]; exact hK2, ?_⟩
                simpa only [hsKM, h32, hs, eqKL] using he
              · exact Or.inr ⟨by rw [hsKM, h32, ← hs]; exact hM2,
                  by rw [hsKM, h32]; exact hK2⟩
            exact ksLt_asymm vK vM hKM hMK
        refine (char_lt hKM).2 ⟨fun e he => ?_, IH y B C (by omega) vy vB vC hyB hBC⟩
        obtain ⟨i, hiK, hci, rfl⟩ := mem_drop_iff.1 he
        have heKL : K[i] ∈ K.drop (cutK K L) := mem_drop_iff.2 ⟨i, hiK, by omega, rfl⟩
        have se := sz_atom_snd (List.getElem_mem hiK) y
        exact IH K[i].2 B C (by omega) (vK _ (List.getElem_mem hiK)).2 vB vC (hdropA _ heKL) hBC
      · exact (hKM_eq hKM).elim
      · -- Subcase 4b: `ksLt M K`
        rcases (char_gt' vB vC hML).1 hBC with ⟨f, hf, hBf⟩ | hBz
        · obtain ⟨i, hiM, hci, rfl⟩ := mem_drop_iff.1 hf
          by_cases hige : cutK K M ≤ i
          · have hfKM : M[i] ∈ M.drop (cutK K M) := mem_drop_iff.2 ⟨i, hiM, hige, rfl⟩
            have sf := sz_atom_snd (List.getElem_mem hiM) z
            exact (char_gt' vA vC hMK).2 (Or.inl ⟨M[i], hfKM,
              Or.inl (le_trans_right M[i].2 sf (vM _ (List.getElem_mem hiM)).2 hBf)⟩)
          · -- `cutK L M ≤ i < cutK K M`: derive contradiction with `hBf` via `hdropA`!
            exfalso
            rcases lt_trichotomy (cpl K L) (cpl L M) with h12 | h12 | h21
            · have h31 : cpl K M = cpl K L := cpl_eq_left_of_lt h12
              have hL1 : cpl K L < L.length := by have := (cpl_spec L M).2.1; omega
              have hM1 : cpl K L < M.length := by have := (cpl_spec L M).2.2; omega
              have eqLM := cpl_getElem_eq h12 hL1 hM1
              have hKM : ksLt K M := by
                rcases hKL with ⟨hK1, _, he⟩ | ⟨hK1, _⟩
                · exact Or.inl ⟨by rw [h31]; exact hK1, by rw [h31]; exact hM1,
                    by simpa only [h31, ← eqLM] using he⟩
                · exact Or.inr ⟨by rw [h31]; exact hK1, by rw [h31]; exact hM1⟩
              exact ksLt_asymm vK vM hKM hMK
            · have h31_ge : cpl K L ≤ cpl K M := by have := cpl_ge_min K L M; omega
              have hcutKM_le := cutK_le_cpl_succ K M
              by_cases hin3 : i < cpl K M
              · have hK_i : i < K.length := by have := (cpl_spec K M).2.1; omega
                have eqKM := cpl_getElem_eq hin3 hK_i hiM
                have hgt : cpl K L < cpl K M := by have := cutK_ge_cpl L M; omega
                have hcut_eq := cutK_eq_of_lt_cpl h12 hgt
                have heKL : K[i] ∈ K.drop (cutK K L) := mem_drop_iff.2 ⟨i, hK_i, by omega, rfl⟩
                have hKB := hdropA _ heKL
                rw [eqKM] at hKB
                exact no_le vB (vM _ (List.getElem_mem hiM)).2 hKB hBf
              · -- `i = cpl K M` and `cutK K M = cpl K M + 1`
                have hi_eq : i = cpl K M := by omega
                subst hi_eq
                have hcutKM : cutK K M = cpl K M + 1 := by omega
                have hK3 : cpl K M < K.length := by
                  unfold cutK at hcutKM; split_ifs at hcutKM with h _ <;> omega
                have hpKM : (K[cpl K M]'hK3).1 = (M[cpl K M]'hiM).1 := by
                  unfold cutK at hcutKM; split_ifs at hcutKM with h hp <;> first | exact hp | omega
                have hsKM := cpl_symm M K
                have hcMK : less (M[cpl K M]'hiM).2 (K[cpl K M]'hK3).2 = true := by
                  rcases hMK with ⟨_, _, h1 | ⟨_, hc⟩⟩ | ⟨hM', _⟩
                  · have h1' : less (M[cpl K M]'hiM).1 (K[cpl K M]'hK3).1 = true := by simpa only [hsKM] using h1
                    rw [hpKM, less_irrefl] at h1'; exact absurd h1' Bool.false_ne_true
                  · simpa only [hsKM] using hc
                  · rw [hsKM] at hM'; omega
                have hcutKL_le : cutK K L ≤ cpl K M := by
                  by_cases hgt : cpl K L < cpl K M
                  · have := cutK_le_cpl_succ K L; omega
                  · have h31 : cpl K M = cpl K L := by omega
                    have hcutLM : cutK L M = cpl K L := by have := cutK_ge_cpl L M; omega
                    have hL1 : cpl K L < L.length := by
                      rcases hML with ⟨_, hL', _⟩ | ⟨_, hL'⟩ <;> (rw [cpl_symm M L] at hL'; omega)
                    have hpML : (M[cpl K M]'hiM).1 ≠ (L[cpl K L]'hL1).1 := by
                      intro hp
                      have : cutK L M = cpl K L + 1 := by
                        unfold cutK
                        rw [dif_pos ⟨by rw [← h12]; exact hL1, by rw [← h12, ← h31]; exact hiM⟩,
                          if_pos (by simpa only [← h12, ← h31] using hp.symm), ← h12]
                      omega
                    have hpKL : (K[cpl K L]'(by omega)).1 ≠ (L[cpl K L]'hL1).1 := by
                      intro hp; apply hpML; rw [← hpKM]; simpa only [h31] using hp
                    unfold cutK
                    rw [dif_pos ⟨by omega, hL1⟩, if_neg hpKL]; omega
                have heKL : K[cpl K M] ∈ K.drop (cutK K L) := mem_drop_iff.2 ⟨cpl K M, hK3, hcutKL_le, rfl⟩
                have hKB := hdropA _ heKL
                have sM := sz_atom_snd (List.getElem_mem hiM) z
                have sK := sz_atom_snd (List.getElem_mem hK3) y
                have hMB := IH _ _ B (by omega) (vM _ (List.getElem_mem hiM)).2
                  (vK _ (List.getElem_mem hK3)).2 vB hcMK hKB
                exact no_le vB (vM _ (List.getElem_mem hiM)).2 hMB hBf
            · have := cutK_eq_right_of_lt h21; omega
        · exact (char_gt' vA vC hMK).2 (Or.inr (Or.inl (le_trans_right z sz vz hBz)))
  · exact (hKL_eq hKL).elim
  · -- `ksLt L K`
    rcases ksLt_trichotomy vL vM with hLM | hLM | hML
    · -- Case 3: `ksLt L K ∧ ksLt L M`
      obtain ⟨hdropB, hxC⟩ := (char_lt hLM).1 hBC
      rcases (char_gt' vA vB hLK).1 hAB with ⟨d, hd, hAd⟩ | hAx
      · obtain ⟨i, hiL, hci, rfl⟩ := mem_drop_iff.1 hd
        by_cases hige : cutK L M ≤ i
        · have hdLM : L[i] ∈ L.drop (cutK L M) := mem_drop_iff.2 ⟨i, hiL, hige, rfl⟩
          have sd := sz_atom_snd (List.getElem_mem hiL) x
          exact le_trans_left L[i].2 sd (vL _ (List.getElem_mem hiL)).2 hAd (hdropB _ hdLM)
        · -- `cutK K L ≤ i < cutK L M`
          have hc1 := cutK_ge_cpl K L
          have hc2 := cutK_le_cpl_succ L M
          rcases lt_trichotomy (cpl K L) (cpl L M) with h12 | h12 | h21
          · -- `cpl K L < cpl L M`: `cpl K M = cpl K L`, `M[cpl K L] = L[cpl K L]`, so `ksLt M K` and `cutK K M = cutK K L`!
            have h31 : cpl K M = cpl K L := cpl_eq_left_of_lt h12
            have hL1 : cpl K L < L.length := by have := (cpl_spec L M).2.1; omega
            have hM1 : cpl K L < M.length := by have := (cpl_spec L M).2.2; omega
            have eqLM1 := cpl_getElem_eq h12 hL1 hM1
            have hsKM := cpl_symm M K; have hsLK := cpl_symm L K
            have hMK : ksLt M K := by
              rcases hLK with ⟨_, hK1, he⟩ | ⟨hL1', _⟩
              · refine Or.inl ⟨by rw [hsKM, h31]; exact hM1, by rw [hsKM, h31, ← hsLK]; exact hK1, ?_⟩
                simpa only [hsKM, h31, ← eqLM1, hsLK] using he
              · rw [hsLK] at hL1'; omega
            have hcut_eq := cutK_eq_left_of_lt h12
            by_cases hin2 : i < cpl L M
            · have hMi : i < M.length := by have := (cpl_spec L M).2.2; omega
              have eqLM := cpl_getElem_eq hin2 hiL hMi
              have hfKM : M[i] ∈ M.drop (cutK K M) := mem_drop_iff.2 ⟨i, hMi, by omega, rfl⟩
              rw [eqLM] at hAd
              exact (char_gt' vA vC hMK).2 (Or.inl ⟨M[i], hfKM, hAd⟩)
            · have hi_eq : i = cpl L M := by omega
              subst hi_eq
              have hcutLM : cutK L M = cpl L M + 1 := by omega
              have hM2 : cpl L M < M.length := by
                unfold cutK at hcutLM; split_ifs at hcutLM with h _ <;> omega
              have hpLM : (L[cpl L M]'hiL).1 = (M[cpl L M]'hM2).1 := by
                unfold cutK at hcutLM; split_ifs at hcutLM with h hp <;> first | exact hp | omega
              have hcLM : less (L[cpl L M]'hiL).2 (M[cpl L M]'hM2).2 = true := by
                rcases hLM with ⟨_, _, h1 | ⟨_, hc⟩⟩ | ⟨hL', _⟩
                · rw [hpLM, less_irrefl] at h1; exact absurd h1 Bool.false_ne_true
                · exact hc
                · omega
              have hAM : less A (M[cpl L M]'hM2).2 = true := by
                have sL := sz_atom_snd (List.getElem_mem hiL) x
                have sM := sz_atom_snd (List.getElem_mem hM2) z
                rcases hAd with hAd | hAd
                · exact IH A _ _ (by omega) vA (vL _ (List.getElem_mem hiL)).2
                    (vM _ (List.getElem_mem hM2)).2 hAd hcLM
                · change less (Code.atom K y) _ = true; rw [← hAd]; exact hcLM
              have hfKM : M[cpl L M] ∈ M.drop (cutK K M) := by
                have := cutK_le_cpl_succ K L
                exact mem_drop_iff.2 ⟨cpl L M, hM2, by omega, rfl⟩
              exact (char_gt' vA vC hMK).2 (Or.inl ⟨M[cpl L M], hfKM, Or.inl hAM⟩)
          · -- `cpl K L = cpl L M`, so `i = cpl K L`, `cutK K L = cpl K L`, `cutK L M = cpl K L + 1`
            have hi_eq : i = cpl K L := by omega
            subst hi_eq
            have hcutKL : cutK K L = cpl K L := by omega
            have hcutLM : cutK L M = cpl K L + 1 := by omega
            have hM1 : cpl K L < M.length := by
              unfold cutK at hcutLM; split_ifs at hcutLM with h _ <;> omega
            have hpLM : (L[cpl K L]'hiL).1 = (M[cpl K L]'hM1).1 := by
              unfold cutK at hcutLM; split_ifs at hcutLM with h hp <;>
                first | (simpa only [← h12] using hp) | omega
            have hcLM : less (L[cpl K L]'hiL).2 (M[cpl K L]'hM1).2 = true := by
              rcases hLM with ⟨_, _, h1 | ⟨_, hc⟩⟩ | ⟨hL', _⟩
              · have h1' : less (L[cpl K L]'hiL).1 (M[cpl K L]'hM1).1 = true := by
                  simpa only [← h12] using h1
                rw [hpLM, less_irrefl] at h1'; exact absurd h1' Bool.false_ne_true
              · simpa only [← h12] using hc
              · omega
            have hsLK := cpl_symm L K
            have hK1 : cpl K L < K.length := by
              rcases hLK with ⟨_, hK', _⟩ | ⟨hL', _⟩
              · rw [hsLK] at hK'; exact hK'
              · rw [hsLK] at hL'; omega
            have hpLK : less (L[cpl K L]'hiL).1 (K[cpl K L]'hK1).1 = true := by
              rcases hLK with ⟨_, _, h1 | ⟨hp, _⟩⟩ | ⟨hL', _⟩
              · simpa only [hsLK] using h1
              · exfalso
                have : cutK K L = cpl K L + 1 := by
                  unfold cutK; rw [dif_pos ⟨hK1, hiL⟩, if_pos (by simpa only [hsLK] using hp.symm)]
                omega
              · rw [hsLK] at hL'; omega
            have hpMK : less (M[cpl K L]'hM1).1 (K[cpl K L]'hK1).1 = true := hpLM ▸ hpLK
            have h31 : cpl K M = cpl K L := by
              have hge : cpl K L ≤ cpl K M := by have := cpl_ge_min K L M; omega
              by_contra hne
              have eqKM := cpl_getElem_eq (by omega : cpl K L < cpl K M) hK1 hM1
              rw [eqKM, less_irrefl] at hpMK; exact Bool.false_ne_true hpMK
            have hsKM := cpl_symm M K
            have hMK : ksLt M K := Or.inl ⟨by rw [hsKM, h31]; exact hM1, by rw [hsKM, h31]; exact hK1,
              Or.inl (by simpa only [hsKM, h31] using hpMK)⟩
            have hcutKM : cutK K M = cpl K L := by
              unfold cutK
              rw [dif_pos ⟨by rw [h31]; exact hK1, by rw [h31]; exact hM1⟩,
                if_neg (by simpa only [h31] using (ne_of_less hpMK).symm), h31]
            have hAM : less A (M[cpl K L]'hM1).2 = true := by
              have sL := sz_atom_snd (List.getElem_mem hiL) x
              have sM := sz_atom_snd (List.getElem_mem hM1) z
              rcases hAd with hAd | hAd
              · exact IH A _ _ (by omega) vA (vL _ (List.getElem_mem hiL)).2
                  (vM _ (List.getElem_mem hM1)).2 hAd hcLM
              · change less (Code.atom K y) _ = true; rw [← hAd]; exact hcLM
            have hfKM : M[cpl K L] ∈ M.drop (cutK K M) := mem_drop_iff.2 ⟨cpl K L, hM1, by omega, rfl⟩
            exact (char_gt' vA vC hMK).2 (Or.inl ⟨M[cpl K L], hfKM, Or.inl hAM⟩)
          · omega
      · exact le_trans_left x sx vx hAx hxC
    · exact (hLM_eq hLM).elim
    · -- Case 2: `ksLt L K ∧ ksLt M L`. Here `ksLt M K` and `cutK K M ≤ cutK L M` always!
      have hMK : ksLt M K := ksLt_trans (y := z) (x := x) (z := y)
        (fun a b c h => IH a b c (by omega)) (by omega) vM vL vK hML hLK
      have hcut_le : cutK K M ≤ cutK L M := by
        have hc2 := cutK_ge_cpl L M
        have hc3 := cutK_le_cpl_succ K M
        rcases lt_trichotomy (cpl K L) (cpl L M) with h12 | h12 | h21
        · have h31 : cpl K M = cpl K L := cpl_eq_left_of_lt h12
          omega
        · have h31 : cpl K M = cpl K L := by
            have hge : cpl K L ≤ cpl K M := by have := cpl_ge_min K L M; omega
            have hsKM := cpl_symm M K; have hsLK := cpl_symm L K; have hsML := cpl_symm M L
            by_contra hne
            have hgt : cpl K L < cpl K M := by omega
            have hK1 : cpl K L < K.length := by have := (cpl_spec K M).2.1; omega
            have hM1 : cpl K L < M.length := by have := (cpl_spec K M).2.2; omega
            have eqKM := cpl_getElem_eq hgt hK1 hM1
            have hL1 : cpl K L < L.length := by
              rcases hML with ⟨_, hL', _⟩ | ⟨_, hL'⟩ <;> (rw [hsML] at hL'; omega)
            have heML : entryLt (M[cpl K L]'hM1) (L[cpl K L]'hL1) := by
              rcases hML with ⟨_, _, he⟩ | ⟨hM', _⟩
              · simpa only [hsML, ← h12] using he
              · rw [hsML] at hM'; omega
            have heLK : entryLt (L[cpl K L]'hL1) (K[cpl K L]'hK1) := by
              rcases hLK with ⟨_, _, he⟩ | ⟨hL', _⟩
              · simpa only [hsLK] using he
              · rw [hsLK] at hL'; omega
            have s1M := sz_atom_fst (List.getElem_mem hM1) z; have s2M := sz_atom_snd (List.getElem_mem hM1) z
            have s1L := sz_atom_fst (List.getElem_mem hL1) x; have s2L := sz_atom_snd (List.getElem_mem hL1) x
            have s1K := sz_atom_fst (List.getElem_mem hK1) y; have s2K := sz_atom_snd (List.getElem_mem hK1) y
            have heMK := entryLt_trans
              (IH _ _ _ (by omega) (vM _ (List.getElem_mem hM1)).1 (vL _ (List.getElem_mem hL1)).1 (vK _ (List.getElem_mem hK1)).1)
              (IH _ _ _ (by omega) (vM _ (List.getElem_mem hM1)).2 (vL _ (List.getElem_mem hL1)).2 (vK _ (List.getElem_mem hK1)).2)
              heML heLK
            rcases heMK with h1 | ⟨_, h2⟩
            · rw [eqKM, less_irrefl] at h1; exact Bool.false_ne_true h1
            · rw [eqKM, less_irrefl] at h2; exact Bool.false_ne_true h2
          by_contra hlt
          have hcutKM : cutK K M = cpl K L + 1 := by omega
          have hcutLM : cutK L M = cpl K L := by omega
          have hK1 : cpl K L < K.length := by
            unfold cutK at hcutKM; split_ifs at hcutKM with h _ <;> omega
          have hM1 : cpl K L < M.length := by
            unfold cutK at hcutKM; split_ifs at hcutKM with h _ <;> omega
          have hpKM : (K[cpl K L]'hK1).1 = (M[cpl K L]'hM1).1 := by
            unfold cutK at hcutKM; split_ifs at hcutKM with h hp <;>
              first | (simpa only [h31] using hp) | omega
          have hsML := cpl_symm M L; have hsLK := cpl_symm L K
          have hL1 : cpl K L < L.length := by
            rcases hML with ⟨_, hL', _⟩ | ⟨_, hL'⟩ <;> (rw [hsML] at hL'; omega)
          have hpML : less (M[cpl K L]'hM1).1 (L[cpl K L]'hL1).1 = true := by
            rcases hML with ⟨_, _, h1 | ⟨hp, _⟩⟩ | ⟨hM', _⟩
            · simpa only [hsML, ← h12] using h1
            · exfalso
              have : cutK L M = cpl K L + 1 := by
                unfold cutK
                rw [dif_pos ⟨by rw [← h12]; exact hL1, by rw [← h12]; exact hM1⟩,
                  if_pos (by simpa only [hsML] using hp.symm), ← h12]
              omega
            · rw [hsML] at hM'; omega
          have hLK_le : less (L[cpl K L]'hL1).1 (K[cpl K L]'hK1).1 = true ∨ (L[cpl K L]'hL1).1 = (K[cpl K L]'hK1).1 := by
            rcases hLK with ⟨_, _, h1 | ⟨hp, _⟩⟩ | ⟨hL', _⟩
            · exact Or.inl (by simpa only [hsLK] using h1)
            · exact Or.inr (by simpa only [hsLK] using hp)
            · rw [hsLK] at hL'; omega
          rcases hLK_le with h1 | h1
          · have s1M := sz_atom_fst (List.getElem_mem hM1) z
            have s1L := sz_atom_fst (List.getElem_mem hL1) x
            have s1K := sz_atom_fst (List.getElem_mem hK1) y
            have hMK1 := IH _ _ _ (by omega) (vM _ (List.getElem_mem hM1)).1
              (vL _ (List.getElem_mem hL1)).1 (vK _ (List.getElem_mem hK1)).1 hpML h1
            rw [hpKM, less_irrefl] at hMK1; exact Bool.false_ne_true hMK1
          · rw [h1, hpKM, less_irrefl] at hpML; exact Bool.false_ne_true hpML
        · have := cutK_eq_right_of_lt h21; omega
      rcases (char_gt' vB vC hML).1 hBC with ⟨f, hf, hBf⟩ | hBz
      · obtain ⟨i, hiM, hci, rfl⟩ := mem_drop_iff.1 hf
        have hfKM : M[i] ∈ M.drop (cutK K M) := mem_drop_iff.2 ⟨i, hiM, by omega, rfl⟩
        have sf := sz_atom_snd (List.getElem_mem hiM) z
        exact (char_gt' vA vC hMK).2 (Or.inl ⟨M[i], hfKM,
          Or.inl (le_trans_right M[i].2 sf (vM _ (List.getElem_mem hiM)).2 hBf)⟩)
      · exact (char_gt' vA vC hMK).2 (Or.inr (Or.inl (le_trans_right z sz vz hBz)))

theorem trans_main : ∀ (S : ℕ) (a b c : Code), sizeOf a + sizeOf b + sizeOf c < S →
    valid a = true → valid b = true → valid c = true →
    less a b = true → less b c = true → less a c = true := by
  intro S
  induction S with
  | zero => intro a b c h; omega
  | succ S ih =>
    intro a b c hS va vb vc hab hbc
    have IH : ∀ a' b' c' : Code, sizeOf a' + sizeOf b' + sizeOf c' < sizeOf a + sizeOf b + sizeOf c →
        valid a' = true → valid b' = true → valid c' = true →
        less a' b' = true → less b' c' = true → less a' c' = true :=
      fun a' b' c' h => ih a' b' c' (by omega)
    cases c with
    | zero => rw [less_zero_right] at hbc; exact absurd hbc Bool.false_ne_true
    | atom M z =>
      cases b with
      | zero => rw [less_zero_right] at hab; exact absurd hab Bool.false_ne_true
      | atom L x =>
        cases a with
        | zero => exact less_zero_left (by simp)
        | atom K y => exact tr_atoms IH le_rfl va vb vc hab hbc
        | node e n r =>
          obtain ⟨ve, -, -, -, -⟩ := valid_node.1 va
          rw [less_node_atom] at hab ⊢
          exact IH e (.atom L x) (.atom M z) (by have := sz_node_exp e r n; omega) ve vb vc hab hbc
      | node f m s =>
        obtain ⟨vf, -, -, -, -⟩ := valid_node.1 vb
        rw [less_node_atom] at hbc
        cases a with
        | zero => exact less_zero_left (by simp)
        | atom K y =>
          rcases (less_atom_node _ _ _ _ _).1 hab with h | ⟨rfl, -⟩
          · exact IH (.atom K y) f (.atom M z) (by have := sz_node_exp f s m; omega) va vf vc h hbc
          · exact hbc
        | node e n r =>
          obtain ⟨ve, -, -, -, -⟩ := valid_node.1 va
          rw [less_node_atom]
          rcases (less_node_node _ _ _ _ _ _).1 hab with h | ⟨rfl, -⟩
          · exact IH e f (.atom M z) (by have := sz_node_exp e r n; have := sz_node_exp f s m; omega) ve vf vc h hbc
          · exact hbc
    | node g k u =>
      obtain ⟨vg, vu, -, -, -⟩ := valid_node.1 vc
      cases b with
      | zero => rw [less_zero_right] at hab; exact absurd hab Bool.false_ne_true
      | atom L x =>
        cases a with
        | zero => exact less_zero_left (by simp)
        | atom K y =>
          refine (less_atom_node _ _ _ _ _).2 (Or.inl ?_)
          rcases (less_atom_node _ _ _ _ _).1 hbc with h | ⟨rfl, -⟩
          · exact IH (.atom K y) (.atom L x) g (by have := sz_node_exp g u k; omega) va vb vg hab h
          · exact hab
        | node e n r =>
          obtain ⟨ve, -, -, -, -⟩ := valid_node.1 va
          rw [less_node_atom] at hab
          refine (less_node_node _ _ _ _ _ _).2 (Or.inl ?_)
          rcases (less_atom_node _ _ _ _ _).1 hbc with h | ⟨rfl, -⟩
          · exact IH e (.atom L x) g (by have := sz_node_exp e r n; have := sz_node_exp g u k; omega) ve vb vg hab h
          · exact hab
      | node f m s =>
        obtain ⟨vf, vs, hm, -, -⟩ := valid_node.1 vb
        cases a with
        | zero => exact less_zero_left (by simp)
        | atom K y =>
          rw [less_atom_node]
          rcases (less_atom_node _ _ _ _ _).1 hab with h1 | ⟨rfl, h1⟩ <;>
            rcases (less_node_node _ _ _ _ _ _).1 hbc with h2 | ⟨rfl, h2⟩
          · exact Or.inl (IH (.atom K y) f g (by have := sz_node_exp f s m; have := sz_node_exp g u k; omega) va vf vg h1 h2)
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
                rw [less_zero_right] at h2; exact absurd h2 Bool.false_ne_true
        | node e n r =>
          obtain ⟨ve, vr, -, -, -⟩ := valid_node.1 va
          rw [less_node_node]
          rcases (less_node_node _ _ _ _ _ _).1 hab with h1 | ⟨rfl, h1⟩ <;>
            rcases (less_node_node _ _ _ _ _ _).1 hbc with h2 | ⟨rfl, h2⟩
          · exact Or.inl (IH e f g (by have := sz_node_exp e r n; have := sz_node_exp f s m; have := sz_node_exp g u k; omega) ve vf vg h1 h2)
          · exact Or.inl h1
          · exact Or.inl h2
          · right
            refine ⟨rfl, ?_⟩
            rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
            · left; omega
            · left; omega
            · left; omega
            · right
              exact ⟨rfl, IH r s u (by have := sz_node_rem e r n; have := sz_node_rem e s n; have := sz_node_rem e u n; omega) vr vs vu h1 h2⟩

/-- **Transitivity**, by syntax. -/
theorem less_trans {a b c : Code} (va : valid a = true) (vb : valid b = true) (vc : valid c = true)
    (hab : less a b = true) (hbc : less b c = true) : less a c = true :=
  trans_main _ a b c (Nat.lt_succ_self _) va vb vc hab hbc

/-! ## 7. Main linear-order theorems and syntactic `cmp` laws -/

/-- **`less` is a strict linear order on valid codes**, proved by induction on syntax alone
(no `eval`, no `Ordinal`, no `Cardinal`). -/
theorem less_linear :
    (∀ a : Code, less a a = false) ∧
    (∀ a b c : Code, valid a = true → valid b = true → valid c = true →
      less a b = true → less b c = true → less a c = true) ∧
    (∀ a b : Code, valid a = true → valid b = true →
      less a b = true ∨ a = b ∨ less b a = true) :=
  ⟨less_irrefl, fun _ _ _ va vb vc => less_trans va vb vc,
    fun _ _ va vb => less_trichotomy va vb⟩

/-- The valid codes below `L(1)` with `less`, as a Mathlib strict linear order,
constructed purely from syntax. -/
instance : IsStrictTotalOrder {c : Code // valid c = true} (fun a b => less a.1 b.1 = true) where
  irrefl a := by simp [less_irrefl]
  trans a b c := less_trans a.2 b.2 c.2
  trichotomous a b := by
    intro h1 h2
    rcases less_trichotomy a.2 b.2 with h | h | h
    · exact (h1 h).elim
    · exact Subtype.ext h
    · exact (h2 h).elim

theorem cmp_self (a : Code) : TransfiniteVeblenCode.cmp a a = .eq := by
  simp [TransfiniteVeblenCode.cmp, less_irrefl]

theorem cmp_eq_lt_iff (a b : Code) : TransfiniteVeblenCode.cmp a b = .lt ↔ less a b = true := by
  unfold TransfiniteVeblenCode.cmp
  cases h : less a b <;> by_cases e : a = b <;> simp [e]

theorem cmp_eq_eq_iff (a b : Code) :
    TransfiniteVeblenCode.cmp a b = .eq ↔ a = b := by
  unfold TransfiniteVeblenCode.cmp
  by_cases e : a = b
  · subst e; simp [less_irrefl]
  · cases h : less a b <;> simp [e]

theorem cmp_eq_gt_iff {a b : Code} (va : valid a = true) (vb : valid b = true) :
    TransfiniteVeblenCode.cmp a b = .gt ↔ less b a = true := by
  unfold TransfiniteVeblenCode.cmp
  cases hab : less a b with
  | true =>
    simp only [↓reduceIte, reduceCtorEq, false_iff]
    rw [less_asymm va vb hab]; exact Bool.false_ne_true
  | false =>
    by_cases e : a = b
    · subst e; simp [less_irrefl]
    · simp only [if_neg e, Bool.false_eq_true, ↓reduceIte, true_iff]
      rcases less_trichotomy va vb with h | h | h
      · rw [hab] at h; exact absurd h Bool.false_ne_true
      · exact (e h).elim
      · exact h

theorem cmp_swap {a b : Code} (va : valid a = true) (vb : valid b = true) :
    TransfiniteVeblenCode.cmp a b = (TransfiniteVeblenCode.cmp b a).swap := by
  rcases less_trichotomy va vb with h | rfl | h
  · rw [(cmp_eq_lt_iff a b).2 h, (cmp_eq_gt_iff vb va).2 h]; rfl
  · rw [cmp_self]; rfl
  · rw [(cmp_eq_gt_iff va vb).2 h, (cmp_eq_lt_iff b a).2 h]; rfl

theorem cmp_trans_lt {a b c : Code} (va : valid a = true) (vb : valid b = true)
    (vc : valid c = true) (hab : TransfiniteVeblenCode.cmp a b = .lt)
    (hbc : TransfiniteVeblenCode.cmp b c = .lt) : TransfiniteVeblenCode.cmp a c = .lt :=
  (cmp_eq_lt_iff a c).2 (less_trans va vb vc ((cmp_eq_lt_iff a b).1 hab) ((cmp_eq_lt_iff b c).1 hbc))

end LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder

#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder.less_irrefl
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder.less_asymm
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder.less_trichotomy
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder.less_trans
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder.less_linear
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder.cmp_swap
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder.cmp_trans_lt
