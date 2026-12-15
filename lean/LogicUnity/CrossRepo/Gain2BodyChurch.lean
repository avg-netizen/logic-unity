import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family

/-! Church semantics of Cantor-normal-form lists at every finite type
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-BODY-draft.md`).

A-R1020 named the blocking lemma for an upper bound on gain 2: a body semantics `B`
with (M) moves do not increase it, (L1) `markLeaf`, (L2) `copyLeaf`, and argued that a
lawful `B` needs types growing with list nesting depth (`F₀ = Op`, `F_(d+1) = F_d → F_d`).
It said the obstacle is proving the limit laws "at every type level".

This file shows that, for the list part of the grammar (`nil`, `node`, and `req` with an
arbitrary frame atom), the limit laws hold **by definition** at every type, over any base
with countable suprema, once a list is read as a Church numeral (`Ch d k F = F^(ω^|k|)`):

* `Fn X d`: the finite types over a base `X` (`Fn X 0 = X`, `Fn X (d+1) = Fn X d → Fn X d`),
  ordered pointwise in every argument (`Le`), with pointwise ω-suprema (`sup`).
* `P d : Fn X (d+2)`: ω-iteration, `P d F x = sup_n F^n x`.
* `Ch A d t : Fn X (d+2)` and `Num A d t : Fn X (d+2)`, by structural recursion on `t` with
  the level `d` rising at each exponent. A frame read `req c i k` (value `i + ω^(a_c + k)`)
  uses the atom `A c e : Fn X (e+2)` for the iteration `G ↦ G^(ω^(a_c))` at level `e`.
  The atoms are arbitrary: constant frames, or diagonal reads of the evaluation point.
* `Ch_lim_le`, `Num_lim_le`: every limit child is below its parent, at every level and every
  argument (the sup-lawful form of both leaf rules and of the congruences). The leaf
  parents are literally the suprema of the iterates (`Ch_nodeLeaf`, `Num_nodeLeaf`, ...).
* `Num_leaf`: `Num (node i nil) F = F ∘ Num i F` (the root successor law).
* `Num_reqLeaf_move`, `Ch_reqLeaf_move`: the request move `req c i nil ⟶ node i L` does not
  increase the value iff-type reduction: it suffices that the material `L` is dominated by
  the atom (`AtomDom`). Moves inside `k` pass through every context (`Ch_move_ctx`).

On the ordinal base, `val A t = Num A 0 t succ 0` therefore satisfies the empty, leaf and
limit laws of `SupLawful` on this fragment for *every* choice of atoms; only the move law
depends on the atoms (`val_*`). -/
namespace LogicUnity.CrossRepo.Gain2Body

universe u

/-- A base type with a preorder and ω-suprema that bound their terms. -/
structure Base (X : Type u) where
  le : X → X → Prop
  sup : (ℕ → X) → X
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  le_sup : ∀ (a : ℕ → X) (n : ℕ), le (a n) (sup a)

/-- The finite types over `X`. -/
def Fn (X : Type u) : ℕ → Type u
  | 0 => X
  | d+1 => Fn X d → Fn X d

variable {X : Type u} (S : Base X)

/-- The pointwise order at every type (in every argument, without monotonicity side
conditions). -/
def Le : (d : ℕ) → Fn X d → Fn X d → Prop
  | 0 => S.le
  | d+1 => fun f g => ∀ x, Le d (f x) (g x)

/-- Pointwise ω-suprema at every type. -/
def sup : (d : ℕ) → (ℕ → Fn X d) → Fn X d
  | 0 => S.sup
  | d+1 => fun F x => sup d (fun n => F n x)

theorem Le.refl : ∀ (d : ℕ) (x : Fn X d), Le S d x x
  | 0, x => S.refl x
  | d+1, f => fun x => Le.refl d (f x)

theorem Le.trans : ∀ (d : ℕ) {x y z : Fn X d}, Le S d x y → Le S d y z → Le S d x z
  | 0, _, _, _, h1, h2 => S.trans h1 h2
  | d+1, _, _, _, h1, h2 => fun x => Le.trans d (h1 x) (h2 x)

theorem le_sup : ∀ (d : ℕ) (a : ℕ → Fn X d) (n : ℕ), Le S d (a n) (sup S d a)
  | 0, a, n => S.le_sup a n
  | d+1, a, n => fun x => le_sup d (fun m => a m x) n

/-- ω-iteration of an endomap of `Fn X d`. -/
def P (d : ℕ) : Fn X (d+2) := fun F x => sup S d (fun n => F^[n] x)

theorem iterate_le_P (d : ℕ) (F : Fn X (d+1)) (n : ℕ) (x : Fn X d) :
    Le S d (F^[n] x) (P S d F x) :=
  le_sup S d (fun m => F^[m] x) n

/-! ### Lists with frame atoms -/

/-- The `nil`/`node`/`req` part of an Items list: `node i k` has value `i + ω^k`,
`req c i k` has value `i + ω^(a_c + k)` where `a_c` is the value of frame `c`. -/
inductive Cn
  | nil
  | node (i k : Cn)
  | req (c : ℕ) (i k : Cn)
  deriving Repr

/-- Iterating a constructor on the siblings, as in the grammar's leaf rules. -/
def rep (h : Cn → Cn) (n : ℕ) (i : Cn) : Cn := h^[n] i

theorem rep_succ (h : Cn → Cn) (n : ℕ) (i : Cn) : rep h (n+1) i = h (rep h n i) :=
  Function.iterate_succ_apply' ..

/-- Frame atoms: `A c e G` is the iteration `G^(ω^(a_c))` at level `e`. -/
abbrev Atoms (X : Type u) := ℕ → (e : ℕ) → Fn X (e+2)

/-- **Church reading of exponents**: `Ch A d t F` is `F^(ω^|t|)`. The exponent of a node is
read one level up, applied to `P d`; the exponent of a request is read one level up over
the atom `A c (d+1) (P d) = (P d)^(ω^(a_c))`. -/
def Ch (A : Atoms X) : Cn → (d : ℕ) → Fn X (d+2)
  | .nil, _ => fun F => F
  | .node i k, d => fun F => Ch A k (d+1) (P S d) (Ch A i d F)
  | .req c i k, d => fun F => Ch A k (d+1) (A c (d+1) (P S d)) (Ch A i d F)

/-- **Church reading of counts**: `Num A d t F` is `F^|t|`. -/
def Num (A : Atoms X) : Cn → (d : ℕ) → Fn X (d+2)
  | .nil, _ => fun _ x => x
  | .node i k, d => fun F x => Ch S A k d F (Num A i d F x)
  | .req c i k, d => fun F x => Ch S A k d (A c d F) (Num A i d F x)

variable (A : Atoms X)

@[simp] theorem Ch_nil (d : ℕ) (F : Fn X (d+1)) : Ch S A .nil d F = F := rfl
theorem Ch_node (i k : Cn) (d : ℕ) (F : Fn X (d+1)) :
    Ch S A (.node i k) d F = Ch S A k (d+1) (P S d) (Ch S A i d F) := rfl
theorem Ch_req (c : ℕ) (i k : Cn) (d : ℕ) (F : Fn X (d+1)) :
    Ch S A (.req c i k) d F = Ch S A k (d+1) (A c (d+1) (P S d)) (Ch S A i d F) := rfl

/-- The leaf parent is exactly the ω-iterate of the child constructor, at every level. -/
theorem Ch_nodeLeaf (i k : Cn) (d : ℕ) (F : Fn X (d+1)) :
    Ch S A (.node i (.node k .nil)) d F = P S (d+1) (Ch S A k (d+1) (P S d)) (Ch S A i d F) :=
  rfl

theorem Ch_reqLeaf (c : ℕ) (i k : Cn) (d : ℕ) (F : Fn X (d+1)) :
    Ch S A (.req c i (.node k .nil)) d F =
      P S (d+1) (Ch S A k (d+1) (A c (d+1) (P S d))) (Ch S A i d F) := rfl

theorem Ch_rep_node (i k : Cn) (d : ℕ) (F : Fn X (d+1)) (n : ℕ) :
    Ch S A (rep (fun j => .node j k) n i) d F = (Ch S A k (d+1) (P S d))^[n] (Ch S A i d F) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, Ch_node, ih, Function.iterate_succ_apply']

theorem Ch_rep_req (c : ℕ) (i k : Cn) (d : ℕ) (F : Fn X (d+1)) (n : ℕ) :
    Ch S A (rep (fun j => .req c j k) n i) d F =
      (Ch S A k (d+1) (A c (d+1) (P S d)))^[n] (Ch S A i d F) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, Ch_req, ih, Function.iterate_succ_apply']

theorem Num_rep_node (i k : Cn) (d : ℕ) (F : Fn X (d+1)) (n : ℕ) (x : Fn X d) :
    Num S A (rep (fun j => .node j k) n i) d F x = (Ch S A k d F)^[n] (Num S A i d F x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem Num_rep_req (c : ℕ) (i k : Cn) (d : ℕ) (F : Fn X (d+1)) (n : ℕ) (x : Fn X d) :
    Num S A (rep (fun j => .req c j k) n i) d F x =
      (Ch S A k d (A c d F))^[n] (Num S A i d F x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep_succ, Function.iterate_succ_apply', ← ih]; rfl

/-! ### The limit relation of the grammar on this fragment -/

/-- The grammar's `Lim` restricted to `nil`/`node`/`req` (congruences and both leaf rules). -/
inductive Lim : Cn → (ℕ → Cn) → Prop
  | node {i k : Cn} {f : ℕ → Cn} : Lim k f → Lim (.node i k) (fun m => .node i (f m))
  | req {c : ℕ} {i k : Cn} {f : ℕ → Cn} : Lim k f → Lim (.req c i k) (fun m => .req c i (f m))
  | nodeLeaf (i k : Cn) : Lim (.node i (.node k .nil)) (fun m => rep (fun j => .node j k) (2^m) i)
  | reqLeaf (c : ℕ) (i k : Cn) :
      Lim (.req c i (.node k .nil)) (fun m => rep (fun j => .req c j k) (2^m) i)

/-- **Every limit child is below its parent, at every level, for every argument and every
choice of atoms.** No monotonicity hypothesis is needed: the leaf parents are the suprema of
the iterates by definition, and the congruences apply the same functional to the same
argument. -/
theorem Ch_lim_le {t : Cn} {f : ℕ → Cn} (h : Lim t f) :
    ∀ (d : ℕ) (F : Fn X (d+1)) (m : ℕ), Le S (d+1) (Ch S A (f m) d F) (Ch S A t d F) := by
  induction h with
  | @node i k f _ ih =>
    intro d F m x
    exact ih (d+1) (P S d) m (Ch S A i d F) x
  | @req c i k f _ ih =>
    intro d F m x
    exact ih (d+1) (A c (d+1) (P S d)) m (Ch S A i d F) x
  | nodeLeaf i k =>
    intro d F m x
    show Le S d (Ch S A (rep (fun j => .node j k) (2^m) i) d F x) _
    rw [Ch_rep_node, Ch_nodeLeaf]
    exact le_sup S d (fun n => (Ch S A k (d+1) (P S d))^[n] (Ch S A i d F) x) (2^m)
  | reqLeaf c i k =>
    intro d F m x
    show Le S d (Ch S A (rep (fun j => .req c j k) (2^m) i) d F x) _
    rw [Ch_rep_req, Ch_reqLeaf]
    exact le_sup S d
      (fun n => (Ch S A k (d+1) (A c (d+1) (P S d)))^[n] (Ch S A i d F) x) (2^m)

/-- The same for counts. -/
theorem Num_lim_le {t : Cn} {f : ℕ → Cn} (h : Lim t f) :
    ∀ (d : ℕ) (F : Fn X (d+1)) (m : ℕ) (x : Fn X d),
      Le S d (Num S A (f m) d F x) (Num S A t d F x) := by
  cases h with
  | @node i k f hk =>
    intro d F m x
    exact Ch_lim_le S A hk d F m (Num S A i d F x)
  | @req c i k f hk =>
    intro d F m x
    exact Ch_lim_le S A hk d (A c d F) m (Num S A i d F x)
  | nodeLeaf i k =>
    intro d F m x
    rw [Num_rep_node]
    exact le_sup S d (fun n => (Ch S A k d F)^[n] (Num S A i d F x)) (2^m)
  | reqLeaf c i k =>
    intro d F m x
    rw [Num_rep_req]
    exact le_sup S d (fun n => (Ch S A k d (A c d F))^[n] (Num S A i d F x)) (2^m)

/-- The leaf parents of counts are the ω-iterates. -/
theorem Num_nodeLeaf (i k : Cn) (d : ℕ) (F : Fn X (d+1)) (x : Fn X d) :
    Num S A (.node i (.node k .nil)) d F x = P S d (Ch S A k d F) (Num S A i d F x) := rfl

/-- **The root successor law**: a childless node applies `F` once. -/
theorem Num_leaf (i : Cn) (d : ℕ) (F : Fn X (d+1)) (x : Fn X d) :
    Num S A (.node i .nil) d F x = F (Num S A i d F x) := rfl

@[simp] theorem Num_nil (d : ℕ) (F : Fn X (d+1)) (x : Fn X d) : Num S A .nil d F x = x := rfl

/-! ### Moves: the request move reduces to atom domination -/

/-- The material `L` is dominated by the atom of frame `c` at level `e` on the argument `G`. -/
def AtomDom (L : Cn) (c e : ℕ) (G : Fn X (e+1)) : Prop :=
  Le S (e+1) (Ch S A L e G) (A c e G)

/-- **The request move as an exponent.** `req c i nil ⟶ node i L` (the grammar's `reqLeaf`
move with an ordinary captured owner) does not increase the Church value at level `d` if
the material is dominated by the atom at level `d+1` on `P d`. -/
theorem Ch_reqLeaf_move (c : ℕ) (i L : Cn) (d : ℕ) (F : Fn X (d+1))
    (h : AtomDom S A L c (d+1) (P S d)) :
    Le S (d+1) (Ch S A (.node i L) d F) (Ch S A (.req c i .nil) d F) :=
  h (Ch S A i d F)

/-- The request move as a count. -/
theorem Num_reqLeaf_move (c : ℕ) (i L : Cn) (d : ℕ) (F : Fn X (d+1)) (x : Fn X d)
    (h : AtomDom S A L c d F) :
    Le S d (Num S A (.node i L) d F x) (Num S A (.req c i .nil) d F x) :=
  h (Num S A i d F x)

/-- A move inside the exponent passes through both contexts, at every level. -/
theorem Ch_move_ctx {k k' : Cn} (h : ∀ (e : ℕ) (G : Fn X (e+1)), Le S (e+1) (Ch S A k' e G) (Ch S A k e G))
    (d : ℕ) (F : Fn X (d+1)) :
    Le S (d+1) (Ch S A (.node i k') d F) (Ch S A (.node i k) d F) ∧
      Le S (d+1) (Ch S A (.req c i k') d F) (Ch S A (.req c i k) d F) :=
  ⟨fun x => h (d+1) (P S d) (Ch S A i d F) x,
    fun x => h (d+1) (A c (d+1) (P S d)) (Ch S A i d F) x⟩

/-! ### The ordinal base -/

/-- The ordinals (universe 0) as a base. -/
noncomputable def ordBase : Base Ordinal.{0} where
  le := (· ≤ ·)
  sup a := ⨆ n, a n
  refl := le_refl
  trans := le_trans
  le_sup a n := Ordinal.le_iSup a n

/-- The successor, as a type-1 object over the ordinals. -/
noncomputable def succF : Fn Ordinal.{0} 1 :=
  show Ordinal.{0} → Ordinal.{0} from fun x => Order.succ x

/-- `0`, as a type-0 object over the ordinals. -/
def zeroF : Fn Ordinal.{0} 0 := (0 : Ordinal.{0})

/-- The root value: the count read against the successor, from `0`. -/
noncomputable def val (A : Atoms Ordinal.{0}) (t : Cn) : Ordinal.{0} :=
  Num ordBase A t 0 succF zeroF

theorem val_nil (A : Atoms Ordinal.{0}) : val A .nil = 0 := rfl

theorem val_leaf (A : Atoms Ordinal.{0}) (i : Cn) : val A (.node i .nil) = val A i + 1 := by
  change Order.succ (val A i) = _
  exact Order.succ_eq_add_one (val A i)

/-- **The limit law of `SupLawful`, for every choice of atoms.** -/
theorem val_lim (A : Atoms Ordinal.{0}) {t : Cn} {f : ℕ → Cn} (h : Lim t f) :
    (⨆ m, val A (f (m+1))) ≤ val A t :=
  Ordinal.iSup_le fun m => Num_lim_le ordBase A h 0 succF (m+1) zeroF

/-- **The request move law of `SupLawful`, under atom domination.** -/
theorem val_reqLeaf_move (A : Atoms Ordinal.{0}) (c : ℕ) (i L : Cn)
    (h : AtomDom ordBase A L c 0 succF) :
    val A (.node i L) ≤ val A (.req c i .nil) :=
  Num_reqLeaf_move ordBase A c i L 0 succF zeroF h

end LogicUnity.CrossRepo.Gain2Body

#print axioms LogicUnity.CrossRepo.Gain2Body.Ch_lim_le
#print axioms LogicUnity.CrossRepo.Gain2Body.Num_lim_le
#print axioms LogicUnity.CrossRepo.Gain2Body.val_lim
#print axioms LogicUnity.CrossRepo.Gain2Body.val_leaf
#print axioms LogicUnity.CrossRepo.Gain2Body.val_reqLeaf_move
