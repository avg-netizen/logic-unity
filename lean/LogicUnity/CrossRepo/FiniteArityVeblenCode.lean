import LogicUnity.CrossRepo.FiniteArityVeblen
import Proofs.Dec8.IV6EpsilonTermArithmetic

/-! A computable notation for the finitary Veblen functions below the small Veblen
ordinal, with comparison proved against `Ordinal` values.

Terms: `zero`, `node e n r = ω^e·n + r`, and `atom [a_k,…,a_1] x = φ(a_k,…,a_1,x)` (the
finitary Veblen value `V (ω^·)` of `FiniteArityVeblen`, head nonzero). `Good` is the
normal form: Cantor normal form for nodes; for atoms, every coordinate and the argument
lie strictly below the value. `less` is executable; `less_spec` and `eq_spec` prove it
agrees with `eval` on normal forms, and `valid` decides `Good`. Every normal form lies
below `smallVeblenOrdinal` (`eval_lt_svo`).

The comparison of two atoms is the finitary rule of `FiniteArityVeblen` (S1/S3):
after the common prefix of the coordinate lists, a smaller head on the left compares the
left's remaining coordinates and argument with the right value; a smaller head on the
right uses the right's remaining coordinates, with an exact test (`efun`, semantic `E`)
for the case where the right value equals the left one. Lists of different length are
compared through padding by leading zeros. -/
namespace LogicUnity.CrossRepo.FiniteArityVeblenCode

open Ordinal Order Proofs.Dec8 LogicUnity.Lanes.AstraA LogicUnity.CrossRepo.FiniteArityVeblen
open scoped Ordinal
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)

inductive Code : Type
  | zero
  | atom : List Code → Code → Code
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
def Code.decEqList : (l m : List Code) → Decidable (l = m)
  | [], [] => isTrue rfl
  | a :: l, b :: m =>
    match Code.decEq a b, Code.decEqList l m with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by intro h; cases h; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro h; cases h; exact h2 rfl)
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq Code := Code.decEq

/-- The base `ω^·`. -/
noncomputable def F : O → O := fun x => ω ^ x

theorem F_normal : IsNormal F := isNormal_opow one_lt_omega0

theorem F_pos : 0 < F 0 := by simp [F]

noncomputable def eval : Code → O
  | .zero => 0
  | .atom l x => V F (l.attach.map fun c => eval c.1) (eval x)
  | .node e n r => ω ^ eval e * n + eval r
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem (Subtype.property ‹{x // x ∈ _}›); omega)

theorem eval_atom (l : List Code) (x : Code) :
    eval (.atom l x) = V F (l.map eval) (eval x) := by
  rw [eval]
  simp

theorem eval_node (e : Code) (n : ℕ) (r : Code) : eval (.node e n r) = ω ^ eval e * n + eval r := by
  rw [eval]

theorem eval_zero : eval .zero = 0 := by rw [eval]

def headOK : List Code → Prop
  | [] => False
  | a :: _ => a ≠ .zero

def headOKb : List Code → Bool
  | [] => false
  | a :: _ => decide (a ≠ .zero)

theorem headOKb_iff (l : List Code) : headOKb l = true ↔ headOK l := by
  cases l <;> simp [headOKb, headOK]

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
  | .atom l x => (∀ c, c ∈ l → Code.Good c) ∧ x.Good ∧ headOK l ∧
      (∀ c ∈ l, eval c < eval (.atom l x)) ∧ eval x < eval (.atom l x)
  | .node e n r => e.Good ∧ r.Good ∧ 0 < n ∧ eval r < ω ^ eval e ∧
      ¬(e.IsAtom ∧ n = 1 ∧ r = .zero)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- Components in normal form and a nonzero head; the normal-form inequalities of an
atom may fail. This is what the right argument of `less` needs. -/
def Code.Pre : Code → Prop
  | .zero => True
  | .atom l x => (∀ c ∈ l, Code.Good c) ∧ x.Good ∧ headOK l
  | .node e n r => (Code.node e n r).Good

theorem good_zero : Code.zero.Good := by rw [Code.Good]; trivial

theorem good_atom {l : List Code} {x : Code} :
    (Code.atom l x).Good ↔ (∀ c ∈ l, c.Good) ∧ x.Good ∧ headOK l ∧
      (∀ c ∈ l, eval c < eval (.atom l x)) ∧ eval x < eval (.atom l x) := by
  rw [Code.Good]

theorem good_node {e r : Code} {n : ℕ} :
    (Code.node e n r).Good ↔ e.Good ∧ r.Good ∧ 0 < n ∧ eval r < ω ^ eval e ∧
      ¬(e.IsAtom ∧ n = 1 ∧ r = .zero) := by
  rw [Code.Good]

theorem pre_of_good {t : Code} (h : t.Good) : t.Pre := by
  cases t with
  | zero => trivial
  | atom l x => exact ⟨(good_atom.1 h).1, (good_atom.1 h).2.1, (good_atom.1 h).2.2.1⟩
  | node e n r => exact h

theorem eval_pos_of_pre {t : Code} (h : t.Pre) (nz : t ≠ .zero) : 0 < eval t := by
  cases t with
  | zero => exact (nz rfl).elim
  | atom l x => rw [eval_atom]; exact V_pos F_normal F_pos _ _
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

/-- Atoms with a nonzero head have epsilon-number values. -/
theorem eps_atom {l : List Code} {x : Code} (h : (Code.atom l x).Pre) :
    (ω : O) ^ eval (.atom l x) = eval (.atom l x) := by
  obtain ⟨gl, -, hd⟩ := h
  cases l with
  | nil => exact hd.elim
  | cons a l =>
    have pa : 0 < eval a := eval_pos_of_pre (pre_of_good (gl a (by simp))) hd
    rw [eval_atom, List.map_cons]
    exact base_fixes F_normal F_pos pa _ _

/-! ### Skeletons in the hereditary Cantor arithmetic over epsilon atoms -/

private abbrev Fixed := {x : O // (ω : O) ^ x = x}

private abbrev atomVal (i : Fixed) : O := i.1

noncomputable def skeleton : Code → EpsTerm Fixed
  | .zero => .zero
  | .atom l x => if h : (ω : O) ^ eval (.atom l x) = eval (.atom l x) then .eps ⟨_, h⟩ else .zero
  | .node e n r => .node (skeleton e) n (skeleton r)

theorem skeleton_atom_eq {l : List Code} {x : Code} (h : (Code.atom l x).Pre) :
    skeleton (.atom l x) = .eps ⟨_, eps_atom h⟩ := by
  rw [skeleton, dif_pos (eps_atom h)]

theorem skeleton_eval : ∀ (t : Code), t.Pre → (skeleton t).val atomVal = eval t
  | .zero, _ => by rw [eval_zero]; rfl
  | .atom l x, h => by rw [skeleton_atom_eq h]; rfl
  | .node e n r, h => by
    obtain ⟨ge, gr, -⟩ := good_node.1 h
    simp only [skeleton, EpsTerm.val, skeleton_eval e (pre_of_good ge),
      skeleton_eval r (pre_of_good gr), eval_node]

theorem skeleton_isAtom {t : Code} (h : t.Pre) : (skeleton t).IsAtom ↔ t.IsAtom := by
  cases t with
  | zero => rfl
  | atom l x => rw [skeleton_atom_eq h]; exact Iff.rfl
  | node e n r => rfl

theorem skeleton_zero_iff {t : Code} (h : t.Pre) : skeleton t = .zero ↔ t = .zero := by
  cases t with
  | zero => simp [skeleton]
  | atom l x => rw [skeleton_atom_eq h]; simp
  | node e n r => simp [skeleton]

theorem skeleton_valid : ∀ (t : Code), t.Pre → (skeleton t).Valid atomVal
  | .zero, _ => trivial
  | .atom l x, h => by rw [skeleton_atom_eq h]; trivial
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

/-- First index at which two lists differ syntactically. -/
def firstDiff : List Code → List Code → Option ℕ
  | a :: as, b :: bs => if a = b then (firstDiff as bs).map (· + 1) else some 0
  | _, _ => none

/-- Where the remaining coordinates start: after the first difference for lists of equal
length; everything (padding) for lists of different length. -/
def cut (M L : List Code) : ℕ :=
  if M.length = L.length then ((firstDiff M L).map (· + 1)).getD 0 else 0

/-- The equality test `E` of `FiniteArityVeblen`, on syntax. -/
def efun (c : Code) : List Code → Code → Bool
  | [], x => decide (x = c)
  | r :: R, x => if r = c then (R.all fun s => decide (s = .zero)) && decide (x = .zero)
      else efun c R x

def less : Code → Code → Bool
  | .zero, .zero => false
  | .zero, _ => true
  | _, .zero => false
  | .atom M y, .atom L x =>
    if M = L then less y x
    else if decide (M.length < L.length) || (decide (M.length = L.length) &&
        (match firstDiff M L with
         | some i => if hi : i < M.length ∧ i < L.length then less M[i] L[i] else false
         | none => false)) then
      ((M.drop (cut M L)).attach.all fun m => less m.1 (.atom L x)) && less y (.atom L x)
    else
      ((L.drop (cut M L)).attach.any fun d => less (.atom M y) d.1) || less (.atom M y) x ||
        ((((L.drop (cut M L)).any fun d => decide (d = .atom M y)) || decide (x = .atom M y)) &&
          !efun (.atom M y) (L.drop (cut M L)) x)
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
    | (have := List.sizeOf_lt_of_mem (List.mem_of_mem_drop (Subtype.property ‹{x // x ∈ _}›))
       omega)
    | (have h := ‹_ < _ ∧ _ < _›
       have := List.sizeOf_lt_of_mem (List.getElem_mem h.1)
       have := List.sizeOf_lt_of_mem (List.getElem_mem h.2)
       omega)

/-! ### List-level forms of the semantic comparison -/

section lists
variable {f : O → O}

theorem split_lt (hn : IsNormal f) (hp : 0 < f 0) {pre P Q : List O} {a b : O} (ab : a < b)
    (hl : P.length = Q.length) (y x : O) :
    V f (pre ++ a :: P) y < V f (pre ++ b :: Q) x ↔
      (∀ m ∈ P, m < V f (pre ++ b :: Q) x) ∧ y < V f (pre ++ b :: Q) x := by
  have hl' : (a :: P).length = (b :: Q).length := by simp [hl]
  rw [V_append, V_append, hl']
  have w := W_props hn hp pre (b :: Q).length
  exact lt_of_lexLt w.1 w.2 ab hl y x

theorem split_gt (hn : IsNormal f) (hp : 0 < f 0) {pre P Q : List O} {a b : O} (ba : b < a)
    (hl : P.length = Q.length) (y x : O) :
    V f (pre ++ a :: P) y < V f (pre ++ b :: Q) x ↔
      (∃ d ∈ Q, V f (pre ++ a :: P) y < d) ∨ V f (pre ++ a :: P) y < x ∨
        (((∃ d ∈ Q, d = V f (pre ++ a :: P) y) ∨ x = V f (pre ++ a :: P) y) ∧
          ¬E (V f (pre ++ a :: P) y) Q x) := by
  have hl' : (a :: P).length = (b :: Q).length := by simp [hl]
  rw [V_append, V_append, hl']
  have w := W_props hn hp pre (b :: Q).length
  exact lt_of_lexGt w.1 w.2 ba hl y x

theorem E_zeros {c : O} (hc : c ≠ 0) (j : ℕ) (R : List O) (y : O) :
    E c (List.replicate j 0 ++ R) y ↔ E c R y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [E, if_neg (Ne.symm hc)]
    exact ih

theorem pad_lt (hn : IsNormal f) (hp : 0 < f 0) {M L : List O} (hl : M.length < L.length)
    {b : O} {L' : List O} (hL : L = b :: L') (hb : 0 < b) (y x : O) :
    V f M y < V f L x ↔ (∀ m ∈ M, m < V f L x) ∧ y < V f L x := by
  obtain ⟨k, hk⟩ : ∃ k, L.length - M.length = k + 1 := ⟨L.length - M.length - 1, by omega⟩
  rw [← V_pad hn hp (k+1) M, List.replicate_succ, List.cons_append, hL]
  have len : (List.replicate k 0 ++ M).length = L'.length := by
    subst hL; simp at hk ⊢; omega
  rw [lt_of_lexLt hn hp hb len y x]
  have pos := V_pos hn hp (b :: L') x
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨fun m hm => h m (List.mem_append_right _ hm), hy⟩
  · rintro ⟨h, hy⟩
    refine ⟨fun m hm => ?_, hy⟩
    rcases List.mem_append.mp hm with hm | hm
    · rw [(List.mem_replicate.mp hm).2]; exact pos
    · exact h m hm

theorem pad_gt (hn : IsNormal f) (hp : 0 < f 0) {M L : List O} (hl : L.length < M.length)
    {a : O} {M' : List O} (hM : M = a :: M') (ha : 0 < a) (y x : O) :
    V f M y < V f L x ↔
      (∃ d ∈ L, V f M y < d) ∨ V f M y < x ∨
        (((∃ d ∈ L, d = V f M y) ∨ x = V f M y) ∧ ¬E (V f M y) L x) := by
  obtain ⟨k, hk⟩ : ∃ k, M.length - L.length = k + 1 := ⟨M.length - L.length - 1, by omega⟩
  have c0 : V f M y ≠ 0 := (V_pos hn hp M y).ne'
  rw [← V_pad hn hp (k+1) L, List.replicate_succ, List.cons_append]
  have len : M'.length = (List.replicate k 0 ++ L).length := by
    subst hM; simp at hk ⊢; omega
  subst hM
  rw [lt_of_lexGt hn hp ha len y x, E_zeros c0]
  have z1 : (∃ d ∈ List.replicate k 0 ++ L, V f (a :: M') y < d) ↔ ∃ d ∈ L, V f (a :: M') y < d := by
    constructor
    · rintro ⟨d, hd, lt⟩
      rcases List.mem_append.mp hd with hd | hd
      · rw [(List.mem_replicate.mp hd).2] at lt; exact (not_lt_zero lt).elim
      · exact ⟨d, hd, lt⟩
    · rintro ⟨d, hd, lt⟩; exact ⟨d, List.mem_append_right _ hd, lt⟩
  have z2 : (∃ d ∈ List.replicate k 0 ++ L, d = V f (a :: M') y) ↔ ∃ d ∈ L, d = V f (a :: M') y := by
    constructor
    · rintro ⟨d, hd, eq⟩
      rcases List.mem_append.mp hd with hd | hd
      · rw [(List.mem_replicate.mp hd).2] at eq; exact (c0 eq.symm).elim
      · exact ⟨d, hd, eq⟩
    · rintro ⟨d, hd, eq⟩; exact ⟨d, List.mem_append_right _ hd, eq⟩
  rw [z1, z2]

end lists

/-! ### Correctness -/

theorem firstDiff_some : ∀ {M L : List Code} {i : ℕ}, firstDiff M L = some i →
    ∃ (hM : i < M.length) (hL : i < L.length), M.take i = L.take i ∧ M[i] ≠ L[i]
  | a :: as, b :: bs, i, h => by
    simp only [firstDiff] at h
    split_ifs at h with hab
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2, h3, h4⟩ := firstDiff_some hj
      exact ⟨by simp; omega, by simp; omega, by simp [hab, h3], by simpa using h4⟩
    · cases h
      exact ⟨by simp, by simp, rfl, by simpa using hab⟩
  | [], _, _, h => by simp [firstDiff] at h
  | _ :: _, [], _, h => by simp [firstDiff] at h

theorem firstDiff_none : ∀ {M L : List Code}, M.length = L.length → firstDiff M L = none → M = L
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
    simp only [firstDiff] at h
    split_ifs at h with hab
    · subst hab
      have h' : firstDiff as bs = none := by simpa using h
      rw [firstDiff_none (M := as) (L := bs) (by simpa using hl) h']
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem efun_spec (c : Code) : ∀ (R : List Code) (x : Code),
    (∀ r ∈ R, (eval r = eval c ↔ r = c) ∧ (eval r = 0 ↔ r = .zero)) →
    (eval x = eval c ↔ x = c) → (eval x = 0 ↔ x = .zero) →
    (efun c R x = true ↔ E (eval c) (R.map eval) (eval x))
  | [], x, _, hx, _ => by simp [efun, E, hx]
  | r :: R, x, hR, hx, hx0 => by
    simp only [efun, List.map_cons, E]
    by_cases rc : r = c
    · subst rc
      simp only [if_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun s hs => (hR s (by simp [hs])).2.2 (h1 s hs), hx0.2 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun s hs => (hR s (by simp [hs])).2.1 (h1 s hs), hx0.1 h2⟩
    · have ne : eval r ≠ eval c := fun e => rc ((hR r (by simp)).1.1 e)
      rw [if_neg rc, if_neg ne]
      exact efun_spec c R x (fun s hs => hR s (by simp [hs])) hx hx0

theorem list_eq_of_map {M L : List Code} (inj : ∀ c ∈ M, ∀ d ∈ L, eval c = eval d → c = d)
    (h : M.map eval = L.map eval) : M = L := by
  induction M generalizing L with
  | nil => cases L <;> simp_all
  | cons a M ih =>
    cases L with
    | nil => simp at h
    | cons b L =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [inj a (by simp) b (by simp) h.1,
        ih (fun c hc d hd => inj c (by simp [hc]) d (by simp [hd])) h.2]

/-- Injectivity of atoms in normal form, given injectivity on components. -/
theorem atom_inj {M L : List Code} {y x : Code} (ha : (Code.atom M y).Good)
    (hb : (Code.atom L x).Good) (ihl : ∀ c ∈ M, ∀ d ∈ L, eval c = eval d → c = d)
    (ihx : eval y = eval x → y = x) (eq : eval (.atom M y) = eval (.atom L x)) : M = L ∧ y = x := by
  obtain ⟨gM, -, hM, nM, ny⟩ := good_atom.1 ha
  obtain ⟨gL, -, hL, nL, nx⟩ := good_atom.1 hb
  rw [eval_atom] at nM ny eq
  rw [eval_atom] at nL nx eq
  have nfM : NF F (M.map eval) (eval y) :=
    ⟨fun v hv => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv; exact nM c hc, ny⟩
  have nfL : NF F (L.map eval) (eval x) :=
    ⟨fun v hv => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv; exact nL c hc, nx⟩
  -- padding a normal form keeps it normal
  have padNF : ∀ (P : List O) (z : O) (k : ℕ), NF F P z → NF F (List.replicate k 0 ++ P) z := by
    intro P z k h
    rw [NF, V_pad F_normal F_pos]
    refine ⟨fun v hv => ?_, h.2⟩
    rcases List.mem_append.mp hv with hv | hv
    · rw [(List.mem_replicate.mp hv).2]; exact V_pos F_normal F_pos _ _
    · exact h.1 v hv
  have absurdHead : ∀ (P : List Code), headOK P → (∀ c ∈ P, c.Good) → ∀ (k : ℕ) (Q : List O),
      List.replicate (k+1) 0 ++ Q = P.map eval → False := by
    intro P hP gP k Q e
    cases P with
    | nil => exact hP
    | cons p P =>
      simp only [List.replicate_succ, List.cons_append, List.map_cons, List.cons.injEq] at e
      exact hP ((eval_eq_zero_iff (pre_of_good (gP p (by simp)))).1 e.1.symm)
  rcases lt_trichotomy M.length L.length with hlt | heq | hgt
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, L.length - M.length = k + 1 := ⟨L.length - M.length - 1, by omega⟩
    rw [← V_pad F_normal F_pos (k+1) (M.map eval)] at eq
    have e := (eq_iff_of_nf F_normal F_pos (by simp; omega) (padNF _ _ (k+1) nfM) nfL).1 eq
    exact absurdHead L hL gL k _ e.1
  · have e := (eq_iff_of_nf F_normal F_pos (by simp [heq]) nfM nfL).1 eq
    exact ⟨list_eq_of_map ihl e.1, ihx e.2⟩
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, M.length - L.length = k + 1 := ⟨M.length - L.length - 1, by omega⟩
    rw [← V_pad F_normal F_pos (k+1) (L.map eval)] at eq
    have e := (eq_iff_of_nf F_normal F_pos (by simp; omega) nfM (padNF _ _ (k+1) nfL)).1 eq
    exact absurdHead M hM gM k _ e.1.symm

theorem attach_all (l : List Code) (g : Code → Bool) :
    (l.attach.all fun m => g m.1) = true ↔ ∀ m ∈ l, g m = true := by
  simp [List.all_eq_true]

theorem attach_any (l : List Code) (g : Code → Bool) :
    (l.attach.any fun m => g m.1) = true ↔ ∃ m ∈ l, g m = true := by
  simp [List.any_eq_true]

/-- The atom–atom case of the comparison, given the comparisons of smaller pairs. -/
theorem atom_less {M L : List Code} {y x : Code} (ha : (Code.atom M y).Good)
    (hb : (Code.atom L x).Pre)
    (ih_yx : less y x = true ↔ eval y < eval x)
    (ih_mb : ∀ m ∈ M, less m (.atom L x) = true ↔ eval m < eval (.atom L x))
    (ih_yb : less y (.atom L x) = true ↔ eval y < eval (.atom L x))
    (ih_ad : ∀ d ∈ L, less (.atom M y) d = true ↔ eval (.atom M y) < eval d)
    (ih_ax : less (.atom M y) x = true ↔ eval (.atom M y) < eval x)
    (eq_da : ∀ d ∈ L, eval d = eval (.atom M y) ↔ d = .atom M y)
    (eq_xa : eval x = eval (.atom M y) ↔ x = .atom M y)
    (ih_ij : ∀ i (h1 : i < M.length) (h2 : i < L.length),
      (less M[i] L[i] = true ↔ eval M[i] < eval L[i]) ∧ (eval M[i] = eval L[i] ↔ M[i] = L[i])) :
    less (.atom M y) (.atom L x) = true ↔ eval (.atom M y) < eval (.atom L x) := by
  obtain ⟨gM, gy, hM, -, -⟩ := good_atom.1 ha
  obtain ⟨gL, gx, hL⟩ := hb
  have zL : ∀ d ∈ L, eval d = 0 ↔ d = .zero := fun d hd => eval_eq_zero_iff (pre_of_good (gL d hd))
  have zx : eval x = 0 ↔ x = .zero := eval_eq_zero_iff (pre_of_good gx)
  -- the right-hand rule (S3), stated on a suffix `R` of `L`
  have rhs : ∀ R : List Code, (∀ d ∈ R, d ∈ L) →
      ((((R.attach.any fun d => less (.atom M y) d.1) || less (.atom M y) x ||
        (((R.any fun d => decide (d = .atom M y)) || decide (x = .atom M y)) &&
          !efun (.atom M y) R x)) = true) ↔
      ((∃ d ∈ R.map eval, eval (.atom M y) < d) ∨ eval (.atom M y) < eval x ∨
        (((∃ d ∈ R.map eval, d = eval (.atom M y)) ∨ eval x = eval (.atom M y)) ∧
          ¬E (eval (.atom M y)) (R.map eval) (eval x)))) := by
    intro R sub
    have ef := efun_spec (.atom M y) R x (fun r hr => ⟨eq_da r (sub r hr), zL r (sub r hr)⟩) eq_xa zx
    have L1 : ((((R.attach.any fun d => less (.atom M y) d.1) || less (.atom M y) x ||
        (((R.any fun d => decide (d = .atom M y)) || decide (x = .atom M y)) &&
          !efun (.atom M y) R x)) = true) ↔
        (((∃ d ∈ R, less (.atom M y) d = true) ∨ less (.atom M y) x = true) ∨
          ((∃ d ∈ R, d = .atom M y) ∨ x = .atom M y) ∧ ¬ efun (.atom M y) R x = true)) := by
      simp [List.any_eq_true]
    rw [L1, ef, ih_ax]
    constructor
    · rintro ((⟨d, hd, h⟩ | h) | ⟨h1, h2⟩)
      · exact Or.inl ⟨eval d, List.mem_map_of_mem hd, (ih_ad d (sub d hd)).1 h⟩
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨?_, h2⟩)
        rcases h1 with ⟨d, hd, rfl⟩ | rfl
        · exact Or.inl ⟨_, List.mem_map_of_mem hd, rfl⟩
        · exact Or.inr rfl
    · rintro (⟨v, hv, h⟩ | h | ⟨h1, h2⟩)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv
        exact Or.inl (Or.inl ⟨d, hd, (ih_ad d (sub d hd)).2 h⟩)
      · exact Or.inl (Or.inr h)
      · refine Or.inr ⟨?_, h2⟩
        rcases h1 with ⟨v, hv, e⟩ | e
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv
          exact Or.inl ⟨d, hd, (eq_da d (sub d hd)).1 e⟩
        · exact Or.inr (eq_xa.1 e)
  -- the left-hand rule (S1), stated on a suffix `P` of `M`
  have lhs : ∀ P : List Code, (∀ m ∈ P, m ∈ M) →
      ((((P.attach.all fun m => less m.1 (.atom L x)) && less y (.atom L x)) = true) ↔
        ((∀ m ∈ P.map eval, m < eval (.atom L x)) ∧ eval y < eval (.atom L x))) := by
    intro P sub
    have L1 : (((P.attach.all fun m => less m.1 (.atom L x)) && less y (.atom L x)) = true) ↔
        ((∀ m ∈ P, less m (.atom L x) = true) ∧ less y (.atom L x) = true) := by
      simp [List.all_eq_true]
    rw [L1, ih_yb]
    refine and_congr_left' ⟨fun h v hv => ?_, fun h m hm => (ih_mb m (sub m hm)).2 (h _ (List.mem_map_of_mem hm))⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hv
    exact (ih_mb m (sub m hm)).1 (h m hm)
  rw [less]
  by_cases hML : M = L
  · subst hML
    rw [if_pos rfl, ih_yx, eval_atom, eval_atom]
    exact (V_normal F_normal F_pos _).strictMono.lt_iff_lt.symm
  rw [if_neg hML]
  rcases lt_trichotomy M.length L.length with hlt | heq | hgt
  · have hc : cut M L = 0 := by simp [cut, hlt.ne]
    rw [if_pos (by simp [hlt]), hc, List.drop_zero, lhs M (fun _ h => h)]
    cases L with
    | nil => exact hL.elim
    | cons b L' =>
      have pb : 0 < eval b := eval_pos_of_pre (pre_of_good (gL b (by simp))) hL
      rw [eval_atom, eval_atom, List.map_cons]
      exact (pad_lt F_normal F_pos (by simpa using hlt) rfl pb (eval y) (eval x)).symm
  · obtain ⟨i, hi⟩ : ∃ i, firstDiff M L = some i := by
      cases h : firstDiff M L with
      | none => exact (hML (firstDiff_none heq h)).elim
      | some i => exact ⟨i, rfl⟩
    obtain ⟨h1, h2, htake, hne⟩ := firstDiff_some hi
    have hc : cut M L = i + 1 := by simp [cut, heq, hi]
    have dec := (ih_ij i h1 h2)
    have vne : eval M[i] ≠ eval L[i] := fun e => hne (dec.2.1 e)
    -- decompositions
    have dM : M.map eval = (M.take i).map eval ++ eval M[i] :: (M.drop (i+1)).map eval := by
      rw [← List.map_cons, ← List.map_append, ← List.drop_eq_getElem_cons h1, List.take_append_drop]
    have dL : L.map eval = (M.take i).map eval ++ eval L[i] :: (L.drop (i+1)).map eval := by
      rw [htake, ← List.map_cons, ← List.map_append, ← List.drop_eq_getElem_cons h2,
        List.take_append_drop]
    have len : ((M.drop (i+1)).map eval).length = ((L.drop (i+1)).map eval).length := by
      simp [heq]
    have cond : (decide (M.length < L.length) || (decide (M.length = L.length) &&
        (match firstDiff M L with
         | some i => if hi : i < M.length ∧ i < L.length then less M[i] L[i] else false
         | none => false))) = less M[i] L[i] := by
      rw [hi]
      simp [heq, h2]
    rw [cond, hc]
    rcases lt_or_gt_of_ne vne with lt | gt
    · rw [if_pos (dec.1.2 lt), lhs _ (fun m hm => List.mem_of_mem_drop hm),
        eval_atom, eval_atom, dM, dL]
      exact (split_lt F_normal F_pos lt len _ _).symm
    · have nlt : ¬ less M[i] L[i] = true := fun h => (lt_asymm gt (dec.1.1 h))
      rw [if_neg nlt, rhs _ (fun d hd => List.mem_of_mem_drop hd)]
      rw [eval_atom, eval_atom, dM, dL]
      rw [split_gt F_normal F_pos gt len (eval y) (eval x)]
  · have hc : cut M L = 0 := by simp [cut, hgt.ne']
    have n1 : ¬ M.length < L.length := by omega
    have n2 : M.length ≠ L.length := by omega
    rw [if_neg (by simp [n1, n2]), hc, List.drop_zero, rhs L (fun _ h => h)]
    cases M with
    | nil => exact hM.elim
    | cons a M' =>
      have pa : 0 < eval a := eval_pos_of_pre (pre_of_good (gM a (by simp))) hM
      rw [eval_atom, eval_atom, List.map_cons]
      exact (pad_gt F_normal F_pos (by simpa using hgt) rfl pa (eval y) (eval x)).symm

/-- `less` is the order of values: left in normal form, right with normal-form
components; and syntax is unique on normal forms. -/
theorem main : ∀ (a b : Code),
    (a.Good → b.Pre → (less a b = true ↔ eval a < eval b)) ∧
    (a.Good → b.Good → (eval a = eval b ↔ a = b))
  | .zero, .zero => ⟨fun _ _ => by simp [less, eval_zero], fun _ _ => by simp⟩
  | .zero, .atom L x => ⟨fun _ hb => by
        simp only [less, true_iff, eval_zero]
        exact eval_pos_of_pre hb (by simp),
      fun _ hb => by
        rw [eval_zero, eq_comm, eval_eq_zero_iff (pre_of_good hb)]; simp⟩
  | .zero, .node e n r => ⟨fun _ hb => by
        simp only [less, true_iff, eval_zero]
        exact eval_pos_of_pre hb (by simp),
      fun _ hb => by
        rw [eval_zero, eq_comm, eval_eq_zero_iff (pre_of_good hb)]; simp⟩
  | .atom M y, .zero => ⟨fun _ _ => by simp [less, eval_zero],
      fun ha _ => by rw [eval_zero, eval_eq_zero_iff (pre_of_good ha)]⟩
  | .node e n r, .zero => ⟨fun _ _ => by simp [less, eval_zero],
      fun ha _ => by rw [eval_zero, eval_eq_zero_iff (pre_of_good ha)]⟩
  | .atom M y, .atom L x => by
    refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
    · obtain ⟨gM, gy, -, -, -⟩ := good_atom.1 ha
      have gL := hb.1
      have gx := hb.2.1
      have sy : sizeOf y < sizeOf (Code.atom M y) := by simp only [Code.atom.sizeOf_spec]; omega
      have sx : sizeOf x < sizeOf (Code.atom L x) := by simp only [Code.atom.sizeOf_spec]; omega
      apply atom_less ha hb
      · exact (main y x).1 gy (pre_of_good gx)
      · intro m hm
        have := List.sizeOf_lt_of_mem hm
        exact (main m (.atom L x)).1 (gM m hm) hb
      · exact (main y (.atom L x)).1 gy hb
      · intro d hd
        have := List.sizeOf_lt_of_mem hd
        exact (main (.atom M y) d).1 ha (pre_of_good (gL d hd))
      · exact (main (.atom M y) x).1 ha (pre_of_good gx)
      · intro d hd
        have := List.sizeOf_lt_of_mem hd
        exact (main d (.atom M y)).2 (gL d hd) ha
      · exact (main x (.atom M y)).2 gx ha
      · intro i h1 h2
        have := List.sizeOf_lt_of_mem (List.getElem_mem h1)
        have := List.sizeOf_lt_of_mem (List.getElem_mem h2)
        exact ⟨(main M[i] L[i]).1 (gM _ (List.getElem_mem h1)) (pre_of_good (gL _ (List.getElem_mem h2))),
          (main M[i] L[i]).2 (gM _ (List.getElem_mem h1)) (gL _ (List.getElem_mem h2))⟩
    · obtain ⟨gM, gy, -, -, -⟩ := good_atom.1 ha
      obtain ⟨gL, gx, -, -, -⟩ := good_atom.1 hb
      constructor
      · intro eq
        obtain ⟨h1, h2⟩ := atom_inj ha hb
          (fun c hc d hd e => by
            have := List.sizeOf_lt_of_mem hc
            have := List.sizeOf_lt_of_mem hd
            exact ((main c d).2 (gM c hc) (gL d hd)).1 e)
          (fun e => ((main y x).2 gy gx).1 e) eq
        rw [h1, h2]
      · rintro ⟨⟩; rfl
  | .node e n r, .atom L x => by
    refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
    · obtain ⟨ge, -, -⟩ := good_node.1 ha
      have ih := (main e (.atom L x)).1 ge hb
      have sem := compare_skel (pre_of_good ha) hb
      have cb := compare_skel (pre_of_good ge) hb
      rw [less, ih, sem.1, cb.1, skeleton_atom_eq hb]
      simp only [skeleton, EpsTerm.lt]
    · have sem := compare_skel (pre_of_good ha) (pre_of_good hb)
      rw [sem.2, skeleton_atom_eq (pre_of_good hb)]
      simp [skeleton]
  | .atom M y, .node e c r => by
    refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
    · obtain ⟨ge, gr, -⟩ := good_node.1 hb
      have ihl := (main (.atom M y) e).1 ha (pre_of_good ge)
      have ihe := (main (.atom M y) e).2 ha ge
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
  | .node e n r, .node f m s => by
    obtain ⟨ihE, eqE⟩ := main e f
    obtain ⟨ihR, eqR⟩ := main r s
    refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
    · obtain ⟨ge, gr, -⟩ := good_node.1 ha
      obtain ⟨gf, gs, -⟩ := good_node.1 hb
      have sem := compare_skel (pre_of_good ha) hb
      have ce := compare_skel (pre_of_good ge) (pre_of_good gf)
      have cr := compare_skel (pre_of_good gr) (pre_of_good gs)
      rw [sem.1]
      simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, skeleton, EpsTerm.lt]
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
termination_by a b => sizeOf a + sizeOf b
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem less_spec {a b : Code} (ha : a.Good) (hb : b.Good) : less a b = true ↔ eval a < eval b :=
  (main a b).1 ha (pre_of_good hb)

theorem eq_spec {a b : Code} (ha : a.Good) (hb : b.Good) : eval a = eval b ↔ a = b :=
  (main a b).2 ha hb

/-! ### Validity -/

/-- `ω^e` as a code. -/
def power : Code → Code
  | .atom l x => .atom l x
  | t => .node t 1 .zero

theorem power_spec {t : Code} (ok : t.Good) : (power t).Good ∧ eval (power t) = ω ^ eval t := by
  cases t with
  | atom l x => exact ⟨ok, (eps_atom (pre_of_good ok)).symm⟩
  | zero =>
    refine ⟨good_node.2 ⟨ok, good_zero, Nat.one_pos, ?_, by simp [Code.IsAtom]⟩, ?_⟩
    · rw [eval_zero]; exact opow_pos _ omega0_pos
    · simp [power, eval_node, eval_zero]
  | node e n r =>
    refine ⟨good_node.2 ⟨ok, good_zero, Nat.one_pos, ?_, by simp [Code.IsAtom]⟩, ?_⟩
    · rw [eval_zero]; exact opow_pos _ omega0_pos
    · simp [power, eval_node, eval_zero]

def valid : Code → Bool
  | .zero => true
  | .atom l x => (l.attach.all fun c => valid c.1) && valid x && headOKb l &&
      (l.all fun c => less c (.atom l x)) && less x (.atom l x)
  | .node e n r => valid e && valid r && decide (0 < n) && less r (power e) &&
      !(e.isAtom && decide (n = 1 ∧ r = .zero))
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem (Subtype.property ‹{x // x ∈ _}›); omega)

theorem valid_iff : ∀ (t : Code), valid t = true ↔ t.Good
  | .zero => by simp [valid, Code.Good]
  | .atom l x => by
    have ihl : ∀ c ∈ l, valid c = true ↔ c.Good := fun c hc => by
      have := List.sizeOf_lt_of_mem hc
      exact valid_iff c
    have ihx := valid_iff x
    rw [valid, good_atom]
    have L1 : ((l.attach.all fun c => valid c.1) && valid x && headOKb l &&
        (l.all fun c => less c (.atom l x)) && less x (.atom l x)) = true ↔
        ((((∀ c ∈ l, valid c = true) ∧ valid x = true) ∧ headOKb l = true) ∧
          (∀ c ∈ l, less c (.atom l x) = true)) ∧ less x (.atom l x) = true := by
      simp [List.all_eq_true]
    rw [L1, headOKb_iff]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      have gl : ∀ c ∈ l, c.Good := fun c hc => (ihl c hc).1 (h1 c hc)
      have gx := ihx.1 h2
      have pre : (Code.atom l x).Pre := ⟨gl, gx, h3⟩
      exact ⟨gl, gx, h3, fun c hc => ((main c _).1 (gl c hc) pre).1 (h4 c hc),
        ((main x _).1 gx pre).1 h5⟩
    · rintro ⟨gl, gx, h3, h4, h5⟩
      have pre : (Code.atom l x).Pre := ⟨gl, gx, h3⟩
      exact ⟨⟨⟨⟨fun c hc => (ihl c hc).2 (gl c hc), ihx.2 gx⟩, h3⟩,
        fun c hc => ((main c _).1 (gl c hc) pre).2 (h4 c hc)⟩, ((main x _).1 gx pre).2 h5⟩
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

/-! ### The bound -/

theorem eval_lt_svo : ∀ (t : Code), t.Good → eval t < smallVeblenOrdinal
  | .zero, _ => by
    rw [eval_zero, lt_svo_iff]
    exact ⟨0, zero_lt_one.trans (one_lt_svoStep 0)⟩
  | .atom l x, h => by
    obtain ⟨gl, gx, -⟩ := good_atom.1 h
    have ihl : ∀ c ∈ l, eval c < smallVeblenOrdinal := fun c hc => by
      have := List.sizeOf_lt_of_mem hc
      exact eval_lt_svo c (gl c hc)
    rw [eval_atom]
    exact V_lt_svo _ _ (fun v hv => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv; exact ihl c hc)
      (eval_lt_svo x gx)
  | .node e n r, h => by
    obtain ⟨ge, gr, -, lo, -⟩ := good_node.1 h
    obtain ⟨d1, h1⟩ := lt_svo_iff.1 (eval_lt_svo e ge)
    obtain ⟨d2, h2⟩ := lt_svo_iff.1 (eval_lt_svo r gr)
    let d := max d1 d2
    have fx : (ω : O) ^ svoStep d = svoStep d :=
      base_fixes F_normal F_pos zero_lt_one (List.replicate d 0) 0
    have closed : IsPrincipal (· + ·) (svoStep d) :=
      fx ▸ isPrincipal_add_omega0_opow (svoStep d)
    have pe : (ω : O) ^ eval e < svoStep d := by
      rw [← fx]
      exact (isNormal_opow one_lt_omega0).strictMono (h1.trans_le (svoStep_mono (le_max_left _ _)))
    have mul : ∀ k : ℕ, (ω : O) ^ eval e * k < svoStep d := by
      intro k
      induction k with
      | zero => simpa using zero_lt_one.trans (one_lt_svoStep d)
      | succ k ih =>
        rw [Nat.cast_succ, mul_add, mul_one]
        exact closed ih pe
    rw [eval_node, lt_svo_iff]
    exact ⟨d, closed (mul n) (h2.trans_le (svoStep_mono (le_max_right _ _)))⟩
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals omega

end LogicUnity.CrossRepo.FiniteArityVeblenCode

#print axioms LogicUnity.CrossRepo.FiniteArityVeblenCode.less_spec
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenCode.eq_spec
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenCode.valid_iff
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenCode.cmp_spec
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_lt_svo
