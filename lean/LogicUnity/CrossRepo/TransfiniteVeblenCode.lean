import LogicUnity.CrossRepo.TransfiniteVeblenCodeSem
import Proofs.Dec8.IV6EpsilonTermArithmetic

/-! A computable notation for transfinite-arity Veblen functions (Klammersymbole), with
comparison proved against `Ordinal` values.

Terms: `zero`, `node e n r = ω^e·n + r`, and `atom K x = V (ω^·) K x` for a Klammersymbol
`K` (a list of entries `(position, coefficient)`, positions and coefficients themselves
codes; `TransfiniteVeblenCodeSem.V`). `Good` is the normal form: Cantor normal form for
nodes; for atoms, nonempty, positions strictly decreasing, coefficients nonzero, and every
coefficient and the argument strictly below the value. `less` is executable; `less_spec`
and `eq_spec` prove it agrees with `eval` on normal forms, and `valid` decides `Good`.

The comparison of two atoms strips the common prefix of the two Klammersymbole (`cpl`)
and applies the rules of `TransfiniteVeblenCodeSem` at the first difference: equal positions
with different coefficients, a higher position on one side (read as a zero coefficient
there on the other side), or one side exhausted. -/
namespace LogicUnity.CrossRepo.TransfiniteVeblenCode

open Ordinal Order Proofs.Dec8 LogicUnity.CrossRepo.TransfiniteVeblenCodeSem
open scoped Ordinal

inductive Code : Type
  | zero
  | atom : List (Code × Code) → Code → Code
  | node : Code → ℕ → Code → Code
  deriving Repr

mutual
def Code.decEq : (a b : Code) → Decidable (a = b)
  | .zero, .zero => isTrue rfl
  | .atom l x, .atom m y =>
    match Code.decEqList l m, Code.decEq x y with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by intro h; cases h; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro h; cases h; exact h2 rfl)
  | .node e n r, .node f m s =>
    match Code.decEq e f, Nat.decEq n m, Code.decEq r s with
    | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1; subst h2; subst h3; rfl)
    | isFalse h1, _, _ => isFalse (by intro h; cases h; exact h1 rfl)
    | _, isFalse h2, _ => isFalse (by intro h; cases h; exact h2 rfl)
    | _, _, isFalse h3 => isFalse (by intro h; cases h; exact h3 rfl)
  | .zero, .atom .. => isFalse (by intro h; cases h)
  | .zero, .node .. => isFalse (by intro h; cases h)
  | .atom .., .zero => isFalse (by intro h; cases h)
  | .atom .., .node .. => isFalse (by intro h; cases h)
  | .node .., .zero => isFalse (by intro h; cases h)
  | .node .., .atom .. => isFalse (by intro h; cases h)
def Code.decEqList : (l m : List (Code × Code)) → Decidable (l = m)
  | [], [] => isTrue rfl
  | (a, b) :: l, (c, d) :: m =>
    match Code.decEq a c, Code.decEq b d, Code.decEqList l m with
    | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1; subst h2; subst h3; rfl)
    | isFalse h1, _, _ => isFalse (by intro h; cases h; exact h1 rfl)
    | _, isFalse h2, _ => isFalse (by intro h; cases h; exact h2 rfl)
    | _, _, isFalse h3 => isFalse (by intro h; cases h; exact h3 rfl)
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq Code := Code.decEq

theorem sz_mem_fst {K : List (Code × Code)} {e : Code × Code} (h : e ∈ K) :
    sizeOf e.1 < sizeOf K := by
  have := List.sizeOf_lt_of_mem h
  cases e; simp at this ⊢; omega

theorem sz_mem_snd {K : List (Code × Code)} {e : Code × Code} (h : e ∈ K) :
    sizeOf e.2 < sizeOf K := by
  have := List.sizeOf_lt_of_mem h
  cases e; simp at this ⊢; omega

/-- The base `ω^·`. -/
noncomputable def F : O → O := fun x => ω ^ x

theorem F_normal : IsNormal F := isNormal_opow one_lt_omega0

theorem F_pos : 0 < F 0 := by simp [F]

noncomputable def eval : Code → O
  | .zero => 0
  | .atom K x => V F (K.attach.map fun e => (eval e.1.1, eval e.1.2)) (eval x)
  | .node e n r => ω ^ eval e * n + eval r
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sz_mem_fst (Subtype.property ‹{x // x ∈ _}›); omega)
    | (have := sz_mem_snd (Subtype.property ‹{x // x ∈ _}›); omega)

/-- An entry's value. -/
noncomputable def ev (e : Code × Code) : Entry := (eval e.1, eval e.2)

theorem eval_atom (K : List (Code × Code)) (x : Code) :
    eval (.atom K x) = V F (K.map ev) (eval x) := by
  rw [eval]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val K]
  rw [List.map_map]
  rfl

theorem eval_node (e : Code) (n : ℕ) (r : Code) : eval (.node e n r) = ω ^ eval e * n + eval r := by
  rw [eval]

theorem eval_zero : eval .zero = 0 := by rw [eval]

def Code.IsAtom : Code → Prop
  | .atom .. => True
  | _ => False

def Code.isAtom : Code → Bool
  | .atom .. => true
  | _ => false

theorem isAtom_iff (t : Code) : t.isAtom = true ↔ t.IsAtom := by
  cases t <;> simp [Code.isAtom, Code.IsAtom]

/-- Normal form. -/
def Code.Good : Code → Prop
  | .zero => True
  | .atom K x => (∀ e, e ∈ K → Code.Good e.1 ∧ Code.Good e.2) ∧ x.Good ∧ K ≠ [] ∧
      (∀ e ∈ K, e.2 ≠ .zero) ∧ Dec (K.map ev) ∧
      (∀ e ∈ K, eval e.2 < eval (.atom K x)) ∧ eval x < eval (.atom K x)
  | .node e n r => e.Good ∧ r.Good ∧ 0 < n ∧ eval r < ω ^ eval e ∧
      ¬(e.IsAtom ∧ n = 1 ∧ r = .zero)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sz_mem_fst ‹_ ∈ _›; omega)
    | (have := sz_mem_snd ‹_ ∈ _›; omega)

/-- Components in normal form, nonempty, nonzero coefficients, decreasing positions; the
bounds of an atom may fail. This is what the right argument of `less` needs. -/
def Code.Pre : Code → Prop
  | .zero => True
  | .atom K x => (∀ e ∈ K, e.1.Good ∧ e.2.Good) ∧ x.Good ∧ K ≠ [] ∧
      (∀ e ∈ K, e.2 ≠ .zero) ∧ Dec (K.map ev)
  | .node e n r => (Code.node e n r).Good

theorem good_zero : Code.zero.Good := by rw [Code.Good]; trivial

theorem good_atom {K : List (Code × Code)} {x : Code} :
    (Code.atom K x).Good ↔ (∀ e ∈ K, e.1.Good ∧ e.2.Good) ∧ x.Good ∧ K ≠ [] ∧
      (∀ e ∈ K, e.2 ≠ .zero) ∧ Dec (K.map ev) ∧
      (∀ e ∈ K, eval e.2 < eval (.atom K x)) ∧ eval x < eval (.atom K x) := by
  rw [Code.Good]

theorem good_node {e r : Code} {n : ℕ} :
    (Code.node e n r).Good ↔ e.Good ∧ r.Good ∧ 0 < n ∧ eval r < ω ^ eval e ∧
      ¬(e.IsAtom ∧ n = 1 ∧ r = .zero) := by
  rw [Code.Good]

theorem pre_of_good {t : Code} (h : t.Good) : t.Pre := by
  cases t with
  | zero => trivial
  | atom K x =>
    obtain ⟨a, b, c, d, e, -, -⟩ := good_atom.1 h
    exact ⟨a, b, c, d, e⟩
  | node e n r => exact h

theorem eval_pos_of_pre {t : Code} (h : t.Pre) (nz : t ≠ .zero) : 0 < eval t := by
  cases t with
  | zero => exact (nz rfl).elim
  | atom K x => rw [eval_atom]; exact V_pos F_normal F_pos _ _
  | node e n r =>
    obtain ⟨-, -, n0, -, -⟩ := good_node.1 h
    rw [eval_node]
    have : (0 : O) < ω ^ eval e * n := mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast n0)
    exact this.trans_le le_self_add

theorem eval_eq_zero_iff {t : Code} (h : t.Pre) : eval t = 0 ↔ t = .zero := by
  constructor
  · intro e
    by_contra nz
    exact (eval_pos_of_pre h nz).ne' e
  · rintro rfl
    exact eval_zero

theorem coef_pos {K : List (Code × Code)} {x : Code} (h : (Code.atom K x).Pre) {e : Code × Code}
    (he : e ∈ K) : 0 < eval e.2 :=
  eval_pos_of_pre (pre_of_good (h.1 e he).2) (h.2.2.2.1 e he)

/-- Atoms have epsilon-number values. -/
theorem eps_atom {K : List (Code × Code)} {x : Code} (h : (Code.atom K x).Pre) :
    (ω : O) ^ eval (.atom K x) = eval (.atom K x) := by
  have ne := h.2.2.1
  cases K with
  | nil => exact (ne rfl).elim
  | cons e K =>
    have pa := coef_pos h (List.mem_cons_self)
    rw [eval_atom, List.map_cons]
    exact base_fix_of_sec (ev e).1 F_normal F_pos pa (mem_range_head F_normal F_pos _ _ _ _)

/-! ### Skeletons in the hereditary Cantor arithmetic over epsilon atoms -/

private abbrev Fixed := {x : O // (ω : O) ^ x = x}

private abbrev atomVal (i : Fixed) : O := i.1

noncomputable def skeleton : Code → EpsTerm Fixed
  | .zero => .zero
  | .atom K x => if h : (ω : O) ^ eval (.atom K x) = eval (.atom K x) then .eps ⟨_, h⟩ else .zero
  | .node e n r => .node (skeleton e) n (skeleton r)

theorem skeleton_atom_eq {K : List (Code × Code)} {x : Code} (h : (Code.atom K x).Pre) :
    skeleton (.atom K x) = .eps ⟨_, eps_atom h⟩ := by
  rw [skeleton, dif_pos (eps_atom h)]

theorem skeleton_eval : ∀ (t : Code), t.Pre → (skeleton t).val atomVal = eval t
  | .zero, _ => by rw [eval_zero]; rfl
  | .atom K x, h => by rw [skeleton_atom_eq h]; rfl
  | .node e n r, h => by
    obtain ⟨ge, gr, -⟩ := good_node.1 h
    simp only [skeleton, EpsTerm.val, skeleton_eval e (pre_of_good ge),
      skeleton_eval r (pre_of_good gr), eval_node]

theorem skeleton_isAtom {t : Code} (h : t.Pre) : (skeleton t).IsAtom ↔ t.IsAtom := by
  cases t with
  | zero => rfl
  | atom K x => rw [skeleton_atom_eq h]; exact Iff.rfl
  | node e n r => rfl

theorem skeleton_zero_iff {t : Code} (h : t.Pre) : skeleton t = .zero ↔ t = .zero := by
  cases t with
  | zero => simp [skeleton]
  | atom K x => rw [skeleton_atom_eq h]; simp
  | node e n r => simp [skeleton]

theorem skeleton_valid : ∀ (t : Code), t.Pre → (skeleton t).Valid atomVal
  | .zero, _ => trivial
  | .atom K x, h => by rw [skeleton_atom_eq h]; trivial
  | .node e n r, h => by
    obtain ⟨ge, gr, n0, lo, no⟩ := good_node.1 h
    refine ⟨skeleton_valid e (pre_of_good ge), skeleton_valid r (pre_of_good gr), n0, ?_, ?_⟩
    · rwa [skeleton_eval e (pre_of_good ge), skeleton_eval r (pre_of_good gr)]
    · rintro ⟨a, b, c⟩
      exact no ⟨(skeleton_isAtom (pre_of_good ge)).1 a, b,
        (skeleton_zero_iff (pre_of_good gr)).1 c⟩

theorem epsilon_iff_atom {t : Code} (h : t.Pre) : (ω : O) ^ eval t = eval t ↔ t.IsAtom := by
  rw [← skeleton_eval t h, ← skeleton_isAtom h]
  exact (EpsTerm.isAtom_iff_epsilon (f := atomVal) (fun x => x.2) _ (skeleton_valid t h)).symm

private theorem sm : StrictMono atomVal := fun _ _ h => h

theorem compare_skel {a b : Code} (ha : a.Pre) (hb : b.Pre) :
    (eval a < eval b ↔ (skeleton a).lt (skeleton b)) ∧ (eval a = eval b ↔ skeleton a = skeleton b) := by
  have sem := EpsTerm.compare_valid sm (fun x => x.2) (skeleton a) (skeleton b)
    (skeleton_valid a ha) (skeleton_valid b hb)
  rwa [skeleton_eval a ha, skeleton_eval b hb] at sem

/-! ### The comparison -/

/-- Length of the common prefix of two Klammersymbole. -/
def cpl : List (Code × Code) → List (Code × Code) → ℕ
  | e :: K, d :: L => if e = d then cpl K L + 1 else 0
  | _, _ => 0

/-- The exact test `E` of `TransfiniteVeblenCodeSem`, on syntax. -/
def efun (c : Code) : List (Code × Code) → Code → Bool
  | [], x => decide (x = c)
  | e :: R, x => if e.2 = c then (R.all fun s => decide (s.2 = .zero)) && decide (x = .zero)
      else efun c R x

def less : Code → Code → Bool
  | .zero, .zero => false
  | .zero, _ => true
  | _, .zero => false
  | .atom K y, .atom L x =>
    if K = L then less y x else
    if h : cpl K L < K.length ∧ cpl K L < L.length then
      if K[cpl K L].1 = L[cpl K L].1 then
        (if less K[cpl K L].2 L[cpl K L].2 then
          ((K.drop (cpl K L + 1)).attach.all fun e => less e.1.2 (.atom L x)) &&
            less y (.atom L x)
        else
          ((L.drop (cpl K L + 1)).attach.any fun d => less (.atom K y) d.1.2) ||
            less (.atom K y) x ||
            ((((L.drop (cpl K L + 1)).any fun d => decide (d.2 = .atom K y)) ||
              decide (x = .atom K y)) && !efun (.atom K y) (L.drop (cpl K L + 1)) x))
      else if less K[cpl K L].1 L[cpl K L].1 then
        ((K.drop (cpl K L)).attach.all fun e => less e.1.2 (.atom L x)) && less y (.atom L x)
      else
        ((L.drop (cpl K L)).attach.any fun d => less (.atom K y) d.1.2) ||
          less (.atom K y) x ||
          ((((L.drop (cpl K L)).any fun d => decide (d.2 = .atom K y)) ||
            decide (x = .atom K y)) && !efun (.atom K y) (L.drop (cpl K L)) x)
    else if cpl K L < L.length then less y (.atom L x)
    else less (.atom K y) x
  | .node e _ _, .atom l x => less e (.atom l x)
  | .atom l x, .node e c r => less (.atom l x) e ||
      decide (Code.atom l x = e ∧ (1 < c ∨ (1 = c ∧ r ≠ .zero)))
  | .node e n r, .node f m s => less e f ||
      (decide (e = f) && (decide (n < m) || (decide (n = m) && less r s)))
termination_by a b => sizeOf a + sizeOf b
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sz_mem_snd (List.mem_of_mem_drop (Subtype.property ‹{x // x ∈ _}›)); omega)
    | (have h := ‹_ < _ ∧ _ < _›
       have := sz_mem_fst (List.getElem_mem h.1)
       have := sz_mem_fst (List.getElem_mem h.2)
       have := sz_mem_snd (List.getElem_mem h.1)
       have := sz_mem_snd (List.getElem_mem h.2)
       omega)

/-! ### Branches of the atom–atom clause -/

/-- The left-smaller rule from index `k`. -/
def s1 (K L : List (Code × Code)) (y x : Code) (k : ℕ) : Bool :=
  ((K.drop k).attach.all fun e => less e.1.2 (.atom L x)) && less y (.atom L x)

/-- The right-smaller rule from index `k`. -/
def s3 (K L : List (Code × Code)) (y x : Code) (k : ℕ) : Bool :=
  ((L.drop k).attach.any fun d => less (.atom K y) d.1.2) || less (.atom K y) x ||
    ((((L.drop k).any fun d => decide (d.2 = .atom K y)) || decide (x = .atom K y)) &&
      !efun (.atom K y) (L.drop k) x)

section unfold
variable {K L : List (Code × Code)} {y x : Code}

theorem less_same (y x : Code) : less (.atom K y) (.atom K x) = less y x := by
  rw [less, if_pos rfl]

theorem less_samepos_lt (hKL : K ≠ L) (h : cpl K L < K.length ∧ cpl K L < L.length)
    (hp : K[cpl K L].1 = L[cpl K L].1) (hc : less K[cpl K L].2 L[cpl K L].2 = true) :
    less (.atom K y) (.atom L x) = s1 K L y x (cpl K L + 1) := by
  rw [less, if_neg hKL, dif_pos h, if_pos hp, if_pos hc, s1]

theorem less_samepos_gt (hKL : K ≠ L) (h : cpl K L < K.length ∧ cpl K L < L.length)
    (hp : K[cpl K L].1 = L[cpl K L].1) (hc : ¬ less K[cpl K L].2 L[cpl K L].2 = true) :
    less (.atom K y) (.atom L x) = s3 K L y x (cpl K L + 1) := by
  rw [less, if_neg hKL, dif_pos h, if_pos hp, if_neg hc, s3]

theorem less_pos_lt (hKL : K ≠ L) (h : cpl K L < K.length ∧ cpl K L < L.length)
    (hp : K[cpl K L].1 ≠ L[cpl K L].1) (hc : less K[cpl K L].1 L[cpl K L].1 = true) :
    less (.atom K y) (.atom L x) = s1 K L y x (cpl K L) := by
  rw [less, if_neg hKL, dif_pos h, if_neg hp, if_pos hc, s1]

theorem less_pos_gt (hKL : K ≠ L) (h : cpl K L < K.length ∧ cpl K L < L.length)
    (hp : K[cpl K L].1 ≠ L[cpl K L].1) (hc : ¬ less K[cpl K L].1 L[cpl K L].1 = true) :
    less (.atom K y) (.atom L x) = s3 K L y x (cpl K L) := by
  rw [less, if_neg hKL, dif_pos h, if_neg hp, if_neg hc, s3]

theorem less_left_short (hKL : K ≠ L) (h : ¬ (cpl K L < K.length ∧ cpl K L < L.length))
    (hL : cpl K L < L.length) : less (.atom K y) (.atom L x) = less y (.atom L x) := by
  rw [less, if_neg hKL, dif_neg h, if_pos hL]

theorem less_right_short (hKL : K ≠ L) (h : ¬ (cpl K L < K.length ∧ cpl K L < L.length))
    (hL : ¬ cpl K L < L.length) : less (.atom K y) (.atom L x) = less (.atom K y) x := by
  rw [less, if_neg hKL, dif_neg h, if_neg hL]

end unfold

/-! ### Common prefixes -/

theorem cpl_spec : ∀ (K L : List (Code × Code)),
    K.take (cpl K L) = L.take (cpl K L) ∧ cpl K L ≤ K.length ∧ cpl K L ≤ L.length
  | e :: K, d :: L => by
    simp only [cpl]
    split_ifs with h
    · subst h
      obtain ⟨h1, h2, h3⟩ := cpl_spec K L
      refine ⟨by simp [List.take_succ_cons, h1], by simp; omega, by simp; omega⟩
    · simp
  | [], _ => by simp [cpl]
  | _ :: _, [] => by simp [cpl]

theorem cpl_ne : ∀ (K L : List (Code × Code)) (h1 : cpl K L < K.length) (h2 : cpl K L < L.length),
    K[cpl K L] ≠ L[cpl K L]
  | e :: K, d :: L, h1, h2 => by
    by_cases h : e = d
    · have e1 : cpl (e :: K) (d :: L) = cpl K L + 1 := by simp [cpl, h]
      have h1' : cpl K L < K.length := by rw [e1] at h1; simpa using h1
      have h2' : cpl K L < L.length := by rw [e1] at h2; simpa using h2
      have := cpl_ne K L h1' h2'
      simpa [e1] using this
    · have e1 : cpl (e :: K) (d :: L) = 0 := by simp [cpl, h]
      simpa [e1] using h
  | [], _, h1, _ => by simp [cpl] at h1
  | _ :: _, [], _, h2 => by simp [cpl] at h2

theorem eq_of_cpl {K L : List (Code × Code)} (h1 : K.length ≤ cpl K L) (h2 : L.length ≤ cpl K L) :
    K = L := by
  obtain ⟨t, -, -⟩ := cpl_spec K L
  rwa [List.take_of_length_le h1, List.take_of_length_le h2] at t

theorem map_split (K : List (Code × Code)) (n : ℕ) :
    K.map ev = (K.take n).map ev ++ (K.drop n).map ev := by
  rw [← List.map_append, List.take_append_drop]

theorem dec_drop {K : List (Code × Code)} (hK : Dec (K.map ev)) (k : ℕ) : Dec ((K.drop k).map ev) := by
  rw [List.map_drop]
  exact List.Pairwise.sublist (List.drop_sublist _ _) hK

theorem pos_drop {K : List (Code × Code)} (hK : Dec (K.map ev)) {k : ℕ} (hk : k < K.length) :
    ∀ t ∈ (K.drop (k+1)).map ev, t.1 < eval K[k].1 := by
  have d := dec_drop hK k
  rw [List.drop_eq_getElem_cons hk, List.map_cons] at d
  exact fun t ht => (List.pairwise_cons.mp d).1 t ht

theorem pos_drop_le {K : List (Code × Code)} (hK : Dec (K.map ev)) {k : ℕ} (hk : k < K.length) :
    ∀ t ∈ (K.drop k).map ev, t.1 ≤ eval K[k].1 := by
  rw [List.drop_eq_getElem_cons hk, List.map_cons]
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact le_rfl
  · exact (pos_drop hK hk t ht).le

theorem map_drop_cons {K : List (Code × Code)} {k : ℕ} (hk : k < K.length) :
    (K.drop k).map ev = (eval K[k].1, eval K[k].2) :: (K.drop (k+1)).map ev := by
  rw [List.drop_eq_getElem_cons hk, List.map_cons]
  rfl

/-- Both atoms over the base reached after their common prefix. -/
theorem eval_split (K L : List (Code × Code)) (y x : Code) :
    eval (.atom K y) = V (W F ((K.take (cpl K L)).map ev)) ((K.drop (cpl K L)).map ev) (eval y) ∧
    eval (.atom L x) = V (W F ((K.take (cpl K L)).map ev)) ((L.drop (cpl K L)).map ev) (eval x) := by
  obtain ⟨t, -, -⟩ := cpl_spec K L
  constructor
  · rw [eval_atom, map_split K (cpl K L), V_append]
  · rw [eval_atom, map_split L (cpl K L), V_append, ← t]

/-! ### Correctness -/

theorem attach_all {α : Type} (l : List α) (g : α → Bool) :
    (l.attach.all fun m => g m.1) = true ↔ ∀ m ∈ l, g m = true := by
  simp [List.all_eq_true]

theorem attach_any {α : Type} (l : List α) (g : α → Bool) :
    (l.attach.any fun m => g m.1) = true ↔ ∃ m ∈ l, g m = true := by
  simp [List.any_eq_true]

theorem exists_mem_map' {l : List (Code × Code)} {P : Entry → Prop} :
    (∃ t ∈ l.map ev, P t) ↔ ∃ d ∈ l, P (ev d) := by
  constructor
  · rintro ⟨t, ht, hP⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    exact ⟨d, hd, hP⟩
  · rintro ⟨d, hd, hP⟩
    exact ⟨ev d, List.mem_map_of_mem hd, hP⟩

theorem efun_spec (c : Code) : ∀ (R : List (Code × Code)) (x : Code),
    (∀ r ∈ R, (eval r.2 = eval c ↔ r.2 = c) ∧ (eval r.2 = 0 ↔ r.2 = .zero)) →
    (eval x = eval c ↔ x = c) → (eval x = 0 ↔ x = .zero) →
    (efun c R x = true ↔ E (eval c) (R.map ev) (eval x))
  | [], x, _, hx, _ => by simp [efun, E, hx]
  | r :: R, x, hR, hx, hx0 => by
    simp only [efun, List.map_cons, E]
    by_cases rc : r.2 = c
    · have ev2 : (ev r).2 = eval c := by rw [ev, rc]
      rw [if_pos rc, if_pos ev2]
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun s hs => (hR s (by simp [hs])).2.2 (h1 s hs), hx0.2 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun s hs => (hR s (by simp [hs])).2.1 (h1 s hs), hx0.1 h2⟩
    · have ne : (ev r).2 ≠ eval c := fun e => rc ((hR r (by simp)).1.1 e)
      rw [if_neg rc, if_neg ne]
      exact efun_spec c R x (fun s hs => hR s (by simp [hs])) hx hx0

/-- The two halves of the correctness statement. -/
def Spec (a b : Code) : Prop :=
  (a.Good → b.Pre → (less a b = true ↔ eval a < eval b)) ∧
    (a.Good → b.Good → (eval a = eval b ↔ a = b))

theorem size_entry_fst {K : List (Code × Code)} {e : Code × Code} (he : e ∈ K) (y : Code) :
    sizeOf e.1 < sizeOf (Code.atom K y) := by
  have := sz_mem_fst he; simp only [Code.atom.sizeOf_spec]; omega

theorem size_entry_snd {K : List (Code × Code)} {e : Code × Code} (he : e ∈ K) (y : Code) :
    sizeOf e.2 < sizeOf (Code.atom K y) := by
  have := sz_mem_snd he; simp only [Code.atom.sizeOf_spec]; omega

theorem size_arg (K : List (Code × Code)) (y : Code) : sizeOf y < sizeOf (Code.atom K y) := by
  simp only [Code.atom.sizeOf_spec]; omega

/-- A first difference in favour of the right list. -/
def FD (K1 L1 : List Entry) : Prop :=
  (K1 = [] ∧ L1 ≠ []) ∨
    ∃ e d K' L', K1 = e :: K' ∧ L1 = d :: L' ∧ (e.1 < d.1 ∨ (e.1 = d.1 ∧ e.2 < d.2))

theorem fd_lt {Wb : O → O} (wn : IsNormal Wb) (wp : 0 < Wb 0) {K1 L1 : List Entry} (dK : Dec K1)
    (pL : ∀ t ∈ L1, 0 < t.2) (fd : FD K1 L1) {y x : O} (small : ∀ t ∈ K1, t.2 < V Wb L1 x)
    (yl : y < V Wb L1 x) : V Wb K1 y < V Wb L1 x := by
  rcases fd with ⟨rfl, ne⟩ | ⟨⟨p, a⟩, ⟨q, b⟩, K', L', rfl, rfl, h | ⟨h1, h2⟩⟩
  · obtain ⟨⟨q, b⟩, L', rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [← V_zero_head Wb q []]
    exact (lt_head_lt wn wp (pL (q, b) (by simp)) (P := []) List.Pairwise.nil (by simp) y x).2
      ⟨by simp, yl⟩
  · rw [← V_zero_head Wb q ((p, a) :: K')]
    refine (lt_head_lt wn wp (pL (q, b) (by simp)) dK ?_ y x).2 ⟨small, yl⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h
    · exact ((List.pairwise_cons.mp dK).1 t ht).trans h
  · simp only at h1 h2
    subst h1
    exact (lt_head_lt wn wp h2 (List.pairwise_cons.mp dK).2 (List.pairwise_cons.mp dK).1 y x).2
      ⟨fun t ht => small t (List.mem_cons_of_mem _ ht), yl⟩

section atoms
variable {K L : List (Code × Code)} {y x : Code}

theorem s1_spec (hb : (Code.atom L x).Pre) (gK : ∀ e ∈ K, e.1.Good ∧ e.2.Good) (gy : y.Good)
    (ih : ∀ a b : Code, sizeOf a + sizeOf b < sizeOf (Code.atom K y) + sizeOf (Code.atom L x) →
      Spec a b) (k : ℕ) :
    s1 K L y x k = true ↔
      (∀ t ∈ (K.drop k).map ev, t.2 < eval (.atom L x)) ∧ eval y < eval (.atom L x) := by
  rw [s1, Bool.and_eq_true, attach_all (K.drop k) (fun e => less e.2 (.atom L x)),
    List.forall_mem_map]
  have e1 : (∀ e ∈ K.drop k, less e.2 (.atom L x) = true) ↔
      ∀ e ∈ K.drop k, eval e.2 < eval (.atom L x) := by
    refine forall₂_congr fun e he => ?_
    have hm := List.mem_of_mem_drop he
    have := size_entry_snd hm y
    exact (ih e.2 (.atom L x) (by omega)).1 (gK e hm).2 hb
  have := size_arg K y
  rw [e1, (ih y (.atom L x) (by omega)).1 gy hb]
  rfl

theorem s3_spec (ha : (Code.atom K y).Good) (gL : ∀ e ∈ L, e.1.Good ∧ e.2.Good) (gx : x.Good)
    (ih : ∀ a b : Code, sizeOf a + sizeOf b < sizeOf (Code.atom K y) + sizeOf (Code.atom L x) →
      Spec a b) (k : ℕ) :
    s3 K L y x k = true ↔
      (∃ t ∈ (L.drop k).map ev, eval (.atom K y) < t.2) ∨ eval (.atom K y) < eval x ∨
        (((∃ t ∈ (L.drop k).map ev, t.2 = eval (.atom K y)) ∨ eval x = eval (.atom K y)) ∧
          ¬E (eval (.atom K y)) ((L.drop k).map ev) (eval x)) := by
  have sx := size_arg L x
  have mem (d : Code × Code) (hd : d ∈ L.drop k) : sizeOf d.2 < sizeOf (Code.atom L x) :=
    size_entry_snd (List.mem_of_mem_drop hd) x
  have g (d : Code × Code) (hd : d ∈ L.drop k) := gL d (List.mem_of_mem_drop hd)
  have c1 : ((L.drop k).attach.any fun d => less (.atom K y) d.1.2) = true ↔
      ∃ t ∈ (L.drop k).map ev, eval (.atom K y) < t.2 := by
    rw [attach_any (L.drop k) (fun d => less (.atom K y) d.2), exists_mem_map']
    refine exists_congr fun d => and_congr_right fun hd => ?_
    have := mem d hd
    exact (ih _ _ (by omega)).1 ha (pre_of_good (g d hd).2)
  have c2 : less (.atom K y) x = true ↔ eval (.atom K y) < eval x :=
    (ih _ _ (by omega)).1 ha (pre_of_good gx)
  have c3 : ((L.drop k).any fun d => decide (d.2 = .atom K y)) = true ↔
      ∃ t ∈ (L.drop k).map ev, t.2 = eval (.atom K y) := by
    rw [List.any_eq_true, exists_mem_map']
    refine exists_congr fun d => and_congr_right fun hd => ?_
    have := mem d hd
    rw [decide_eq_true_eq]
    exact ((ih _ _ (by omega)).2 (g d hd).2 ha).symm
  have c4 : decide (x = .atom K y) = true ↔ eval x = eval (.atom K y) := by
    rw [decide_eq_true_eq]
    exact ((ih _ _ (by omega)).2 gx ha).symm
  have c5 : efun (.atom K y) (L.drop k) x = true ↔
      E (eval (.atom K y)) ((L.drop k).map ev) (eval x) := by
    apply efun_spec
    · intro r hr
      have := mem r hr
      refine ⟨((ih _ _ (by omega)).2 (g r hr).2 ha), ?_⟩
      exact eval_eq_zero_iff (pre_of_good (g r hr).2)
    · exact (ih _ _ (by omega)).2 gx ha
    · exact eval_eq_zero_iff (pre_of_good gx)
  rw [s3, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    c1, c2, c3, c4, ← Bool.not_eq_true, c5, or_assoc]

/-- The atom–atom case of the comparison, given the comparisons of smaller pairs. -/
theorem atom_less (ha : (Code.atom K y).Good) (hb : (Code.atom L x).Pre)
    (ih : ∀ a b : Code, sizeOf a + sizeOf b < sizeOf (Code.atom K y) + sizeOf (Code.atom L x) →
      Spec a b) :
    less (.atom K y) (.atom L x) = true ↔ eval (.atom K y) < eval (.atom L x) := by
  have pa := pre_of_good ha
  have ⟨gK, gy, _, _, dK, _, _⟩ := good_atom.1 ha
  have ⟨gL, gx, _, _, dL⟩ := hb
  have sy := size_arg K y
  have sx := size_arg L x
  by_cases hKL : K = L
  · subst hKL
    rw [less_same, (ih y x (by omega)).1 gy (pre_of_good gx), eval_atom, eval_atom]
    exact (V_normal F_normal F_pos _).strictMono.lt_iff_lt.symm
  set n := cpl K L with hn
  obtain ⟨hA, hB⟩ := eval_split K L y x
  rw [← hn] at hA hB
  set Wb := W F ((K.take n).map ev)
  obtain ⟨wn, wp⟩ := W_props F_normal F_pos ((K.take n).map ev)
  obtain ⟨-, nK, nL⟩ := cpl_spec K L
  rw [← hn] at nK nL
  by_cases h : n < K.length ∧ n < L.length
  · have eK := map_drop_cons h.1
    have eL := map_drop_cons h.2
    have ne : K[n] ≠ L[n] := cpl_ne K L h.1 h.2
    have mK : K[n] ∈ K := List.getElem_mem h.1
    have mL : L[n] ∈ L := List.getElem_mem h.2
    have s11 := size_entry_fst mK y
    have s12 := size_entry_snd mK y
    have s21 := size_entry_fst mL x
    have s22 := size_entry_snd mL x
    have bpos : 0 < eval L[n].2 := coef_pos hb mL
    have apos : 0 < eval K[n].2 := coef_pos pa mK
    have ihp := ih K[n].1 L[n].1 (by omega)
    have ihc := ih K[n].2 L[n].2 (by omega)
    have posK := pos_drop dK h.1
    have posL := pos_drop dL h.2
    by_cases hp : K[n].1 = L[n].1
    · have hpv : eval K[n].1 = eval L[n].1 := by rw [hp]
      have hc2 : K[n].2 ≠ L[n].2 := fun h2 => ne (Prod.ext hp h2)
      by_cases hc : less K[n].2 L[n].2 = true
      · have ab : eval K[n].2 < eval L[n].2 :=
          (ihc.1 (gK _ mK).2 (pre_of_good (gL _ mL).2)).1 hc
        rw [less_samepos_lt hKL h hp hc, s1_spec hb gK gy ih, hA, hB, eK, eL, ← hpv]
        exact (lt_head_lt wn wp ab (dec_drop dK (n+1)) posK (eval y) (eval x)).symm
      · have nlt : ¬ eval K[n].2 < eval L[n].2 :=
          fun lt => hc ((ihc.1 (gK _ mK).2 (pre_of_good (gL _ mL).2)).2 lt)
        have nev : eval K[n].2 ≠ eval L[n].2 :=
          fun e => hc2 ((ihc.2 (gK _ mK).2 (gL _ mL).2).1 e)
        have ba : eval L[n].2 < eval K[n].2 := lt_of_le_of_ne (not_lt.1 nlt) nev.symm
        rw [less_samepos_gt hKL h hp hc, s3_spec ha gL gx ih, hA, hB, eK, eL, ← hpv]
        exact (lt_head_gt wn wp ba (dec_drop dL (n+1))
          (fun t ht => (posL t ht).trans_eq hpv.symm) (eval y) (eval x)).symm
    · have nev : eval K[n].1 ≠ eval L[n].1 :=
        fun e => hp ((ihp.2 (gK _ mK).1 (gL _ mL).1).1 e)
      by_cases hc : less K[n].1 L[n].1 = true
      · have pq : eval K[n].1 < eval L[n].1 :=
          (ihp.1 (gK _ mK).1 (pre_of_good (gL _ mL).1)).1 hc
        rw [less_pos_lt hKL h hp hc, s1_spec hb gK gy ih, hA, hB, eL,
          ← V_zero_head Wb (eval L[n].1) ((K.drop n).map ev)]
        exact (lt_head_lt wn wp bpos (dec_drop dK n)
          (fun t ht => (pos_drop_le dK h.1 t ht).trans_lt pq) (eval y) (eval x)).symm
      · have nlt : ¬ eval K[n].1 < eval L[n].1 :=
          fun lt => hc ((ihp.1 (gK _ mK).1 (pre_of_good (gL _ mL).1)).2 lt)
        have qp : eval L[n].1 < eval K[n].1 := lt_of_le_of_ne (not_lt.1 nlt) nev.symm
        rw [less_pos_gt hKL h hp hc, s3_spec ha gL gx ih, hA, hB, eK,
          ← V_zero_head Wb (eval K[n].1) ((L.drop n).map ev)]
        exact (lt_head_gt wn wp apos (dec_drop dL n)
          (fun t ht => (pos_drop_le dL h.2 t ht).trans_lt qp) (eval y) (eval x)).symm
  · by_cases hL : n < L.length
    · have hK : K.length ≤ n := by
        by_contra c; exact h ⟨lt_of_not_ge c, hL⟩
      have mL : L[n] ∈ L := List.getElem_mem hL
      have bpos : 0 < eval L[n].2 := coef_pos hb mL
      rw [less_left_short hKL h hL, (ih y (.atom L x) (by omega)).1 gy hb, hA, hB,
        List.drop_of_length_le hK, List.map_nil, map_drop_cons hL,
        ← V_zero_head Wb (eval L[n].1) []]
      rw [lt_head_lt wn wp bpos (P := []) List.Pairwise.nil (by simp) (eval y) (eval x)]
      exact ⟨fun h => ⟨fun _ h' => absurd h' List.not_mem_nil, h⟩, fun h => h.2⟩
    · have hL' : L.length ≤ n := not_lt.1 hL
      have hK : n < K.length := by
        by_contra c
        exact hKL (eq_of_cpl (hn ▸ not_lt.1 c) (hn ▸ hL'))
      have mK : K[n] ∈ K := List.getElem_mem hK
      have apos : 0 < eval K[n].2 := coef_pos pa mK
      rw [less_right_short hKL h hL, (ih (.atom K y) x (by omega)).1 ha (pre_of_good gx), hA, hB,
        List.drop_of_length_le hL', List.map_nil, map_drop_cons hK,
        ← V_zero_head Wb (eval K[n].1) []]
      rw [lt_head_gt wn wp apos (Q := []) List.Pairwise.nil (by simp) (eval y) (eval x)]
      constructor
      · exact fun h => Or.inr (Or.inl h)
      · rintro (⟨e, he, _⟩ | h | ⟨h1 | h1, h2⟩)
        · exact absurd he List.not_mem_nil
        · exact h
        · obtain ⟨e, he, _⟩ := h1; exact absurd he List.not_mem_nil
        · exact absurd h1 h2

/-- Injectivity of atoms in normal form, given the comparisons of smaller pairs. -/
theorem atom_inj (ha : (Code.atom K y).Good) (hb : (Code.atom L x).Good)
    (ih : ∀ a b : Code, sizeOf a + sizeOf b < sizeOf (Code.atom K y) + sizeOf (Code.atom L x) →
      Spec a b) (eq : eval (.atom K y) = eval (.atom L x)) : K = L ∧ y = x := by
  have pa := pre_of_good ha
  have pb := pre_of_good hb
  have ⟨gK, gy, _, _, dK, cK, yK⟩ := good_atom.1 ha
  have ⟨gL, gx, _, _, dL, cL, xL⟩ := good_atom.1 hb
  have sy := size_arg K y
  have sx := size_arg L x
  by_cases hKL : K = L
  · subst hKL
    refine ⟨rfl, ?_⟩
    rw [eval_atom, eval_atom] at eq
    exact ((ih y x (by omega)).2 gy gx).1 ((V_normal F_normal F_pos _).strictMono.injective eq)
  exfalso
  set n := cpl K L with hn
  obtain ⟨hA, hB⟩ := eval_split K L y x
  rw [← hn] at hA hB
  set Wb := W F ((K.take n).map ev)
  obtain ⟨wn, wp⟩ := W_props F_normal F_pos ((K.take n).map ev)
  obtain ⟨-, nK, nL⟩ := cpl_spec K L
  rw [← hn] at nK nL
  have smallK : ∀ t ∈ (K.drop n).map ev, t.2 < eval (.atom K y) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    exact cK e (List.mem_of_mem_drop he)
  have smallL : ∀ t ∈ (L.drop n).map ev, t.2 < eval (.atom L x) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    exact cL e (List.mem_of_mem_drop he)
  have posK : ∀ t ∈ (K.drop n).map ev, 0 < t.2 := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    exact coef_pos pa (List.mem_of_mem_drop he)
  have posL : ∀ t ∈ (L.drop n).map ev, 0 < t.2 := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    exact coef_pos pb (List.mem_of_mem_drop he)
  have total : FD ((K.drop n).map ev) ((L.drop n).map ev) ∨
      FD ((L.drop n).map ev) ((K.drop n).map ev) := by
    by_cases h : n < K.length ∧ n < L.length
    · rw [map_drop_cons h.1, map_drop_cons h.2]
      have ne : K[n] ≠ L[n] := cpl_ne K L h.1 h.2
      have mK : K[n] ∈ K := List.getElem_mem h.1
      have mL : L[n] ∈ L := List.getElem_mem h.2
      have s11 := size_entry_fst mK y
      have s12 := size_entry_snd mK y
      have s21 := size_entry_fst mL x
      have s22 := size_entry_snd mL x
      have i1 := (ih K[n].1 L[n].1 (by omega)).2 (gK _ mK).1 (gL _ mL).1
      have i2 := (ih K[n].2 L[n].2 (by omega)).2 (gK _ mK).2 (gL _ mL).2
      rcases lt_trichotomy (eval K[n].1) (eval L[n].1) with lt | e1 | gt
      · exact Or.inl (Or.inr ⟨_, _, _, _, rfl, rfl, Or.inl lt⟩)
      · have ne2 : eval K[n].2 ≠ eval L[n].2 := fun e2 => ne (Prod.ext (i1.1 e1) (i2.1 e2))
        rcases lt_or_gt_of_ne ne2 with lt | gt
        · exact Or.inl (Or.inr ⟨_, _, _, _, rfl, rfl, Or.inr ⟨e1, lt⟩⟩)
        · exact Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, Or.inr ⟨e1.symm, gt⟩⟩)
      · exact Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, Or.inl gt⟩)
    · by_cases hL : n < L.length
      · have hK : K.length ≤ n := by
          by_contra c; exact h ⟨lt_of_not_ge c, hL⟩
        rw [List.drop_of_length_le hK, map_drop_cons hL]
        exact Or.inl (Or.inl ⟨rfl, by simp⟩)
      · have hL' : L.length ≤ n := not_lt.1 hL
        have hK : n < K.length := by
          by_contra c
          exact hKL (eq_of_cpl (hn ▸ not_lt.1 c) (hn ▸ hL'))
        rw [List.drop_of_length_le hL', map_drop_cons hK]
        exact Or.inr (Or.inl ⟨rfl, by simp⟩)
  rcases total with fd | fd
  · have lt := fd_lt wn wp (dec_drop dK n) posL fd (y := eval y) (x := eval x)
      (fun t ht => by rw [← hB, ← eq]; exact smallK t ht) (by rw [← hB, ← eq]; exact yK)
    rw [← hA, ← hB] at lt
    exact lt.ne eq
  · have lt := fd_lt wn wp (dec_drop dL n) posK fd (y := eval x) (x := eval y)
      (fun t ht => by rw [← hA, eq]; exact smallL t ht) (by rw [← hA, eq]; exact xL)
    rw [← hA, ← hB] at lt
    exact lt.ne eq.symm

end atoms

/-- `less` is the order of values (left in normal form, right with normal-form
components), and syntax is unique on normal forms. -/
theorem main_lt : ∀ (N : ℕ) (a b : Code), sizeOf a + sizeOf b < N → Spec a b
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | N+1, a, b, hN => by
    have ih : ∀ a' b' : Code, sizeOf a' + sizeOf b' < sizeOf a + sizeOf b → Spec a' b' :=
      fun a' b' h' => main_lt N a' b' (by omega)
    cases a with
    | zero =>
      cases b with
      | zero => exact ⟨fun _ _ => by simp [less, eval_zero], fun _ _ => by simp⟩
      | atom L x => exact ⟨fun _ hb => by
            simp only [less, true_iff, eval_zero]
            exact eval_pos_of_pre hb (by simp),
          fun _ hb => by rw [eval_zero, eq_comm, eval_eq_zero_iff (pre_of_good hb)]; simp⟩
      | node e n r => exact ⟨fun _ hb => by
            simp only [less, true_iff, eval_zero]
            exact eval_pos_of_pre hb (by simp),
          fun _ hb => by rw [eval_zero, eq_comm, eval_eq_zero_iff (pre_of_good hb)]; simp⟩
    | atom K y =>
      cases b with
      | zero => exact ⟨fun _ _ => by simp [less, eval_zero],
          fun ha _ => by rw [eval_zero, eval_eq_zero_iff (pre_of_good ha)]⟩
      | atom L x =>
        refine ⟨fun ha hb => atom_less ha hb ih, fun ha hb => ⟨fun e => ?_, ?_⟩⟩
        · obtain ⟨h1, h2⟩ := atom_inj ha hb ih e
          rw [h1, h2]
        · rintro ⟨⟩; rfl
      | node e c r =>
        have se : sizeOf e < sizeOf (Code.node e c r) := by simp only [Code.node.sizeOf_spec]; omega
        refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
        · obtain ⟨ge, gr, -⟩ := good_node.1 hb
          have ihl := (ih (.atom K y) e (by omega)).1 ha (pre_of_good ge)
          have ihe := (ih (.atom K y) e (by omega)).2 ha ge
          have sem := compare_skel (pre_of_good ha) hb
          have ce := compare_skel (pre_of_good ha) (pre_of_good ge)
          rw [sem.1, skeleton_atom_eq (pre_of_good ha)]
          rw [skeleton_atom_eq (pre_of_good ha)] at ce
          simp only [less, Bool.or_eq_true, decide_eq_true_eq, skeleton, EpsTerm.lt]
          rw [ihl, ce.1, ← ce.2, ihe]
          simp only [ne_eq, skeleton_zero_iff (pre_of_good gr)]
        · have sem := compare_skel (pre_of_good ha) (pre_of_good hb)
          rw [sem.2, skeleton_atom_eq (pre_of_good ha)]
          simp [skeleton]
    | node e n r =>
      have se : sizeOf e < sizeOf (Code.node e n r) := by simp only [Code.node.sizeOf_spec]; omega
      have sr : sizeOf r < sizeOf (Code.node e n r) := by simp only [Code.node.sizeOf_spec]; omega
      cases b with
      | zero => exact ⟨fun _ _ => by simp [less, eval_zero],
          fun ha _ => by rw [eval_zero, eval_eq_zero_iff (pre_of_good ha)]⟩
      | atom L x =>
        refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
        · obtain ⟨ge, -, -⟩ := good_node.1 ha
          have ih' := (ih e (.atom L x) (by omega)).1 ge hb
          have sem := compare_skel (pre_of_good ha) hb
          have cb := compare_skel (pre_of_good ge) hb
          rw [less, ih', sem.1, cb.1, skeleton_atom_eq hb]
          simp only [skeleton, EpsTerm.lt]
        · have sem := compare_skel (pre_of_good ha) (pre_of_good hb)
          rw [sem.2, skeleton_atom_eq (pre_of_good hb)]
          simp [skeleton]
      | node f m s =>
        have sf : sizeOf f < sizeOf (Code.node f m s) := by simp only [Code.node.sizeOf_spec]; omega
        have ss : sizeOf s < sizeOf (Code.node f m s) := by simp only [Code.node.sizeOf_spec]; omega
        obtain ⟨ihE, eqE⟩ := ih e f (by omega)
        obtain ⟨ihR, eqR⟩ := ih r s (by omega)
        refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
        · obtain ⟨ge, gr, -⟩ := good_node.1 ha
          obtain ⟨gf, gs, -⟩ := good_node.1 hb
          have sem := compare_skel (pre_of_good ha) hb
          have ce := compare_skel (pre_of_good ge) (pre_of_good gf)
          have cr := compare_skel (pre_of_good gr) (pre_of_good gs)
          rw [sem.1]
          simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, skeleton,
            EpsTerm.lt]
          rw [ihE ge (pre_of_good gf), ce.1, ihR gr (pre_of_good gs), cr.1, ← eqE ge gf, ce.2]
        · obtain ⟨ge, gr, -⟩ := good_node.1 ha
          obtain ⟨gf, gs, -⟩ := good_node.1 hb
          have sem := compare_skel (pre_of_good ha) (pre_of_good hb)
          have ce := compare_skel (pre_of_good ge) (pre_of_good gf)
          have cr := compare_skel (pre_of_good gr) (pre_of_good gs)
          rw [sem.2]
          simp only [skeleton, EpsTerm.node.injEq]
          rw [← ce.2, ← cr.2, eqE ge gf, eqR gr gs]
          simp

theorem main (a b : Code) : Spec a b := main_lt _ a b (Nat.lt_succ_self _)

theorem less_spec {a b : Code} (ha : a.Good) (hb : b.Good) : less a b = true ↔ eval a < eval b :=
  (main a b).1 ha (pre_of_good hb)

theorem eq_spec {a b : Code} (ha : a.Good) (hb : b.Good) : eval a = eval b ↔ a = b :=
  (main a b).2 ha hb

/-! ### Validity -/

/-- `ω^e` as a code. -/
def power : Code → Code
  | .atom K x => .atom K x
  | t => .node t 1 .zero

theorem power_spec {t : Code} (ok : t.Good) : (power t).Good ∧ eval (power t) = ω ^ eval t := by
  cases t with
  | atom K x => exact ⟨ok, (eps_atom (pre_of_good ok)).symm⟩
  | zero =>
    refine ⟨good_node.2 ⟨ok, good_zero, Nat.one_pos, ?_, by simp [Code.IsAtom]⟩, ?_⟩
    · rw [eval_zero]; exact opow_pos _ omega0_pos
    · simp [power, eval_node, eval_zero]
  | node e n r =>
    refine ⟨good_node.2 ⟨ok, good_zero, Nat.one_pos, ?_, by simp [Code.IsAtom]⟩, ?_⟩
    · rw [eval_zero]; exact opow_pos _ omega0_pos
    · simp [power, eval_node, eval_zero]

/-- Strictly decreasing positions, checked on adjacent entries. -/
def decb : List (Code × Code) → Bool
  | e :: d :: K => less d.1 e.1 && decb (d :: K)
  | _ => true

theorem decb_spec : ∀ (K : List (Code × Code)), (∀ e ∈ K, e.1.Good) →
    (decb K = true ↔ Dec (K.map ev))
  | [], _ => by simp [decb, Dec]
  | [e], _ => by simp [decb, Dec]
  | e :: d :: K, g => by
    have ih := decb_spec (d :: K) (fun t ht => g t (List.mem_cons_of_mem _ ht))
    rw [decb, Bool.and_eq_true, ih, less_spec (g d (by simp)) (g e (by simp))]
    simp only [Dec, List.map_cons, List.pairwise_cons] at ih ⊢
    constructor
    · rintro ⟨lt, h1, h2⟩
      refine ⟨fun t ht => ?_, h1, h2⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact lt
      · exact (h1 t ht).trans lt
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h0 (ev d) List.mem_cons_self, h1, h2⟩

def valid : Code → Bool
  | .zero => true
  | .atom K x => (K.attach.all fun e => valid e.1.1 && valid e.1.2) && valid x && !K.isEmpty &&
      (K.all fun e => !decide (e.2 = .zero)) && decb K &&
      (K.all fun e => less e.2 (.atom K x)) && less x (.atom K x)
  | .node e n r => valid e && valid r && decide (0 < n) && less r (power e) &&
      !(e.isAtom && decide (n = 1 ∧ r = .zero))
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sz_mem_fst (Subtype.property ‹{x // x ∈ _}›); omega)
    | (have := sz_mem_snd (Subtype.property ‹{x // x ∈ _}›); omega)

theorem valid_iff : ∀ (t : Code), valid t = true ↔ t.Good
  | .zero => by simp [valid, Code.Good]
  | .atom K x => by
    have ihK : ∀ e ∈ K, (valid e.1 = true ↔ e.1.Good) ∧ (valid e.2 = true ↔ e.2.Good) :=
      fun e he => by
        have := sz_mem_fst he
        have := sz_mem_snd he
        exact ⟨valid_iff e.1, valid_iff e.2⟩
    have ihx := valid_iff x
    rw [valid, good_atom]
    have L1 : ((K.attach.all fun e => valid e.1.1 && valid e.1.2) && valid x && !K.isEmpty &&
        (K.all fun e => !decide (e.2 = .zero)) && decb K &&
        (K.all fun e => less e.2 (.atom K x)) && less x (.atom K x)) = true ↔
        (((((∀ e ∈ K, valid e.1 = true ∧ valid e.2 = true) ∧ valid x = true) ∧ K ≠ []) ∧
          (∀ e ∈ K, e.2 ≠ .zero)) ∧ decb K = true) ∧
          (∀ e ∈ K, less e.2 (.atom K x) = true) ∧ less x (.atom K x) = true := by
      simp [List.all_eq_true, and_assoc]
    rw [L1]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6, h7⟩
      have gK : ∀ e ∈ K, e.1.Good ∧ e.2.Good :=
        fun e he => ⟨(ihK e he).1.1 (h1 e he).1, (ihK e he).2.1 (h1 e he).2⟩
      have gx := ihx.1 h2
      have dK := (decb_spec K (fun e he => (gK e he).1)).1 h5
      have pre : (Code.atom K x).Pre := ⟨gK, gx, h3, h4, dK⟩
      exact ⟨gK, gx, h3, h4, dK, fun e he => ((main e.2 _).1 (gK e he).2 pre).1 (h6 e he),
        ((main x _).1 gx pre).1 h7⟩
    · rintro ⟨gK, gx, h3, h4, dK, h6, h7⟩
      have pre : (Code.atom K x).Pre := ⟨gK, gx, h3, h4, dK⟩
      exact ⟨⟨⟨⟨⟨fun e he => ⟨(ihK e he).1.2 (gK e he).1, (ihK e he).2.2 (gK e he).2⟩,
        ihx.2 gx⟩, h3⟩, h4⟩, (decb_spec K (fun e he => (gK e he).1)).2 dK⟩,
        fun e he => ((main e.2 _).1 (gK e he).2 pre).2 (h6 e he), ((main x _).1 gx pre).2 h7⟩
  | .node e n r => by
    have he := valid_iff e
    have hr := valid_iff r
    rw [valid, good_node]
    have a : (e.isAtom && decide (n = 1 ∧ r = .zero)) = true ↔ e.IsAtom ∧ n = 1 ∧ r = .zero := by
      simp only [Bool.and_eq_true, isAtom_iff, decide_eq_true_eq]
    have no : (e.isAtom && decide (n = 1 ∧ r = .zero)) = false ↔ ¬(e.IsAtom ∧ n = 1 ∧ r = .zero) :=
      Bool.eq_false_iff.trans a.not
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', no, he, hr]
    constructor
    · rintro ⟨⟨⟨⟨eOk, rOk⟩, n0⟩, lo⟩, nom⟩
      have edge := (less_spec rOk (power_spec eOk).1).1 lo
      rw [(power_spec eOk).2] at edge
      exact ⟨eOk, rOk, n0, edge, nom⟩
    · rintro ⟨eOk, rOk, n0, edge, nom⟩
      have c := (less_spec rOk (power_spec eOk).1).2 ((power_spec eOk).2.symm ▸ edge)
      exact ⟨⟨⟨⟨eOk, rOk⟩, n0⟩, c⟩, nom⟩
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Three-way comparison. -/
def cmp (a b : Code) : Ordering :=
  if less a b then .lt else if a = b then .eq else .gt

theorem cmp_spec {a b : Code} (ha : a.Good) (hb : b.Good) :
    cmp a b = compare (eval a) (eval b) := by
  unfold cmp
  by_cases lt : less a b = true
  · rw [if_pos lt, compare_lt_iff_lt.2 ((less_spec ha hb).1 lt)]
  rw [if_neg lt]
  have nlt : ¬ eval a < eval b := fun h => lt ((less_spec ha hb).2 h)
  by_cases e : a = b
  · subst e; rw [if_pos rfl, compare_eq_iff_eq.2 rfl]
  · rw [if_neg e]
    have ne : eval a ≠ eval b := fun h => e ((eq_spec ha hb).1 h)
    exact (compare_gt_iff_gt.2 (lt_of_le_of_ne (not_lt.1 nlt) ne.symm)).symm

end LogicUnity.CrossRepo.TransfiniteVeblenCode

#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCode.less_spec
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCode.eq_spec
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCode.valid_iff
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp_spec
