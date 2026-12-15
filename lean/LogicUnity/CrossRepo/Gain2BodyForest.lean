import LogicUnity.CrossRepo.Gain2BodyChurch

/-! Church semantics through every zone change: units, forests, marks, bodies and copy
heads (draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-BODY-draft.md`).

`Gain2BodyChurch` reads `nil`/`node`/`req` lists as Church numerals at every finite type.
Here the fragment is the request grammar without `om` and `kf`:

* Items: `nil`, `node i k`, `req c i k`, `unit i l`;
* forests: `nil`, `node l k`, `mark l b`;
* bodies: `nil`, `node b k`, `copy b k`.

Denotations over a base `X` (with `Y = PN X`):

* an Items list denotes a **level family** `PN X = Π e, Fn X (e+2)` of Church numerals;
* a forest denotes an endomap of `PN X` (an element of `Fn Y 1`); its input is its frame;
* a body denotes a transformer of forests (`Fn Y 2`): `node b k` is `B^(ω^(ω^|k|))`
  (`k` read over the **new base** `Y`, level 3, against `P 2` and `P 1`), and a copy head
  `copy b k` is `(P 2)^|k|` applied to the copy step (`k` read over `Y`, level 3);
* the empty body and the copy step read the innermost frame through an arbitrary atom
  family (`AtomFam`), as the empty forest (`forestNil`, the `unit0` material) reads the owner.

`sem` is defined by structural recursion with the base changing in recursive calls.

Proved, for every base, every atom family, every frame depth and owner form:

* `lim_le`: every limit child of the fragment is below its parent. This covers the
  congruences (`node` in all three zones, `req`, `unit`, `mark`, `deep`) and all six leaf
  rules of the fragment: `nodeLeaf` (Items, forest, body), `reqLeaf`, `unitLeaf`,
  **`markLeaf`** (A-R1020's (L1)) and **`copyLeaf`** (A-R1020's (L2)). The leaf parents
  are, by definition, suprema of the iterates of the child constructor
  (`sem_markLeaf`, `sem_copyLeaf`, `sem_unitLeaf`).
* `sem_unit0_none`, `sem_unit0_some`: `unit0` is exact for both owner forms (the level
  family supplies the list one level up).
* `mark0_le`, `copy_le`, `reqLeaf_le`: the three frame-reading moves with an ordinary owner
  do not increase the denotation as soon as the frame atom dominates the material
  (`AtomDom`-type hypotheses at the right base and level).

So on this fragment only the move half, through atom domination, depends on the atoms. -/
namespace LogicUnity.CrossRepo.Gain2BodyForest
open LogicUnity.CrossRepo.Gain2Body hiding rep rep_succ Lim val val_nil val_leaf val_lim
  val_reqLeaf_move

/-- Numeral families: a Church numeral at every level over `X`. -/
abbrev PN (X : Type 1) := (e : ℕ) → Fn X (e+2)

/-- Numeral families as a base, ordered and supped levelwise. -/
def pnBase {X : Type 1} (S : Base X) : Base (PN X) where
  le N M := ∀ e, Le S (e+2) (N e) (M e)
  sup a := fun e => sup S (e+2) (fun n => a n e)
  refl N e := Le.refl S (e+2) (N e)
  trans h1 h2 e := Le.trans S (e+2) (h1 e) (h2 e)
  le_sup a n e := le_sup S (e+2) (fun m => a m e) n

/-- The three sorts of the fragment. -/
inductive Srt
  | it
  | fo
  | bd

/-- Items lists, forests and bodies. -/
inductive Tm : Srt → Type
  | nil {s : Srt} : Tm s
  | node {s : Srt} (i : Tm s) (k : Tm .it) : Tm s
  | req (c : ℕ) (i k : Tm .it) : Tm .it
  | unit (i : Tm .it) (l : Tm .fo) : Tm .it
  | mark (l : Tm .fo) (b : Tm .bd) : Tm .fo
  | copy (b : Tm .bd) (k : Tm .it) : Tm .bd

/-- Frame atoms at every base. -/
abbrev AtomFam := (Y : Type 1) → Base Y → Atoms Y

/-- The denotation type of each sort over `X`. -/
abbrev SemT (X : Type 1) : Srt → Type 1
  | .it => PN X
  | .fo => Fn (PN X) 1
  | .bd => Fn (PN X) 2

variable (Atm : AtomFam)

/-- The empty forest under owner form `own`: the `unit0` material, `N ⊕ ω^N` (ordinary
owner) or `N ⊕ ω^(a_c ⊕ N)` (owner in request form with cap `c`). -/
def forestNil {X : Type 1} (S : Base X) : Option ℕ → PN X → PN X
  | none, N => fun e G x => N (e+1) (P S e) G (N e G x)
  | some c, N => fun e G x => N (e+1) (P S e) (Atm X S c e G) (N e G x)

/-- The copy step at frame depth `n`: one block `B ↦ B^(ω^(ω^(a_(n-1))))`. -/
def cstep {X : Type 1} (S : Base X) (n : ℕ) : Fn (PN X) 3 :=
  Atm (PN X) (pnBase S) (n-1) 2 (P (pnBase S) 1)

/-- **The denotation.** `n` is the number of enclosing unit frames and `own` the owner form
of the current Items list (as in `Term.Move`). Forest exponents, body exponents and copy
lists are read over the base `PN X`. -/
def sem : {s : Srt} → Tm s → (n : ℕ) → Option ℕ → (X : Type 1) → (S : Base X) → SemT X s
  | .it, .nil, _, _, _, _ => fun _ _ x => x
  | .it, .node i k, n, own, X, S => fun e G x =>
      sem k n none X S (e+1) (P S e) G (sem i n own X S e G x)
  | .it, .req c i k, n, own, X, S => fun e G x =>
      sem k n (some c) X S (e+1) (P S e) (Atm X S c e G) (sem i n own X S e G x)
  | .it, .unit i l, n, own, X, S => sem l (n+1) own X S (sem i n own X S)
  | .fo, .nil, _, own, _, S => forestNil Atm S own
  | .fo, .node l k, n, own, X, S => fun N =>
      sem k n none (PN X) (pnBase S) 2 (P (pnBase S) 1) (P (pnBase S) 0) (sem l n own X S) N
  | .fo, .mark l b, n, own, X, S => sem b n own X S (sem l n own X S)
  | .bd, .nil, n, _, X, S => Atm (PN X) (pnBase S) (n-1) 1 (P (pnBase S) 0)
  | .bd, .node b k, n, own, X, S =>
      sem k n none (PN X) (pnBase S) 3 (P (pnBase S) 2) (P (pnBase S) 1) (sem b n own X S)
  | .bd, .copy b k, n, own, X, S =>
      sem k n (some (n-1)) (PN X) (pnBase S) 3 (P (pnBase S) 2) (cstep Atm S n) (sem b n own X S)

/-- The order on denotations. -/
def LeS {X : Type 1} (S : Base X) : (s : Srt) → SemT X s → SemT X s → Prop
  | .it => (pnBase S).le
  | .fo => Le (pnBase S) 1
  | .bd => Le (pnBase S) 2

def rep {s : Srt} (h : Tm s → Tm s) (n : ℕ) (i : Tm s) : Tm s := h^[n] i

theorem rep_succ {s : Srt} (h : Tm s → Tm s) (n : ℕ) (i : Tm s) :
    rep h (n+1) i = h (rep h n i) := Function.iterate_succ_apply' ..

/-- The limit rules of the grammar on this fragment (`Term.Lim` without the `om`/`kf`
atoms): five congruences and six leaf rules. -/
inductive Lim : {s : Srt} → Tm s → (ℕ → Tm s) → Prop
  | node {s : Srt} {i : Tm s} {k : Tm .it} {f : ℕ → Tm .it} :
      Lim k f → Lim (.node i k) (fun m => .node i (f m))
  | req {c : ℕ} {i k : Tm .it} {f : ℕ → Tm .it} :
      Lim k f → Lim (.req c i k) (fun m => .req c i (f m))
  | unit {i : Tm .it} {l : Tm .fo} {f : ℕ → Tm .fo} :
      Lim l f → Lim (.unit i l) (fun m => .unit i (f m))
  | mark {l : Tm .fo} {b : Tm .bd} {f : ℕ → Tm .bd} :
      Lim b f → Lim (.mark l b) (fun m => .mark l (f m))
  | deep {b : Tm .bd} {k : Tm .it} {f : ℕ → Tm .it} :
      Lim k f → Lim (.copy b k) (fun m => .copy b (f m))
  | nodeLeaf {s : Srt} (i : Tm s) (k : Tm .it) :
      Lim (.node i (.node k .nil)) (fun m => rep (fun j => .node j k) (2^m) i)
  | reqLeaf (c : ℕ) (i k : Tm .it) :
      Lim (.req c i (.node k .nil)) (fun m => rep (fun j => .req c j k) (2^m) i)
  | unitLeaf (i : Tm .it) (l : Tm .fo) :
      Lim (.unit i (.node l .nil)) (fun m => rep (fun j => .unit j l) (2^m) i)
  | markLeaf (l : Tm .fo) (b : Tm .bd) :
      Lim (.mark l (.node b .nil)) (fun m => rep (fun j => .mark j b) (2^m) l)
  | copyLeaf (b : Tm .bd) (k : Tm .it) :
      Lim (.copy b (.node k .nil)) (fun m => rep (fun x => .copy x k) (2^m) b)

/-! ### The leaf parents are suprema of iterates -/

section
variable (n : ℕ) (own : Option ℕ) (X : Type 1) (S : Base X)

/-- (L1) `markLeaf`: the parent's body is the ω-iterate of the child's body. -/
theorem sem_markLeaf (l : Tm .fo) (b : Tm .bd) :
    sem Atm (.mark l (.node b .nil)) n own X S =
      P (pnBase S) 1 (sem Atm b n own X S) (sem Atm l n own X S) := rfl

/-- (L2) `copyLeaf`: the parent is the ω-iterate of the child constructor `copy · k`. -/
theorem sem_copyLeaf (b : Tm .bd) (k : Tm .it) :
    sem Atm (.copy b (.node k .nil)) n own X S =
      P (pnBase S) 2 (sem Atm k n (some (n-1)) (PN X) (pnBase S) 3 (P (pnBase S) 2)
        (cstep Atm S n)) (sem Atm b n own X S) := rfl

theorem sem_unitLeaf (i : Tm .it) (l : Tm .fo) :
    sem Atm (.unit i (.node l .nil)) n own X S =
      P (pnBase S) 0 (sem Atm l (n+1) own X S) (sem Atm i n own X S) := rfl

theorem sem_rep_mark (l : Tm .fo) (b : Tm .bd) (N : ℕ) :
    sem Atm (rep (fun j => .mark j b) N l) n own X S =
      (sem Atm b n own X S)^[N] (sem Atm l n own X S) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem sem_rep_copy (b : Tm .bd) (k : Tm .it) (N : ℕ) :
    sem Atm (rep (fun x => .copy x k) N b) n own X S =
      (sem Atm k n (some (n-1)) (PN X) (pnBase S) 3 (P (pnBase S) 2) (cstep Atm S n))^[N]
        (sem Atm b n own X S) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem sem_rep_unit (i : Tm .it) (l : Tm .fo) (N : ℕ) :
    sem Atm (rep (fun j => .unit j l) N i) n own X S =
      (sem Atm l (n+1) own X S)^[N] (sem Atm i n own X S) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem sem_rep_node_it (i k : Tm .it) (N : ℕ) (e : ℕ) (G : Fn X (e+1)) (x : Fn X e) :
    sem Atm (rep (fun j => .node j k) N i) n own X S e G x =
      (sem Atm k n none X S (e+1) (P S e) G)^[N] (sem Atm i n own X S e G x) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem sem_rep_req (c : ℕ) (i k : Tm .it) (N : ℕ) (e : ℕ) (G : Fn X (e+1)) (x : Fn X e) :
    sem Atm (rep (fun j => .req c j k) N i) n own X S e G x =
      (sem Atm k n (some c) X S (e+1) (P S e) (Atm X S c e G))^[N]
        (sem Atm i n own X S e G x) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem sem_rep_node_fo (l : Tm .fo) (k : Tm .it) (N : ℕ) :
    sem Atm (rep (fun j => .node j k) N l) n own X S =
      (sem Atm k n none (PN X) (pnBase S) 2 (P (pnBase S) 1) (P (pnBase S) 0))^[N]
        (sem Atm l n own X S) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem sem_rep_node_bd (b : Tm .bd) (k : Tm .it) (N : ℕ) :
    sem Atm (rep (fun j => .node j k) N b) n own X S =
      (sem Atm k n none (PN X) (pnBase S) 3 (P (pnBase S) 2) (P (pnBase S) 1))^[N]
        (sem Atm b n own X S) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [rep_succ, Function.iterate_succ_apply', ← ih]; rfl

end

/-! ### The limit laws -/

/-- **Every limit child is below its parent**, at every base, frame depth, owner form and
level, for every atom family. -/
theorem lim_le {s : Srt} {t : Tm s} {f : ℕ → Tm s} (h : Lim t f) :
    ∀ (n : ℕ) (own : Option ℕ) (X : Type 1) (S : Base X) (m : ℕ),
      LeS S s (sem Atm (f m) n own X S) (sem Atm t n own X S) := by
  induction h with
  | @node s i k f _ ih =>
    intro n own X S m
    cases s with
    | it =>
      intro e G x
      exact ih n none X S m (e+1) (P S e) G (sem Atm i n own X S e G x)
    | fo =>
      intro N
      exact ih n none (PN X) (pnBase S) m 2 (P (pnBase S) 1) (P (pnBase S) 0)
        (sem Atm i n own X S) N
    | bd =>
      intro F N
      exact ih n none (PN X) (pnBase S) m 3 (P (pnBase S) 2) (P (pnBase S) 1)
        (sem Atm i n own X S) F N
  | @req c i k f _ ih =>
    intro n own X S m e G x
    exact ih n (some c) X S m (e+1) (P S e) (Atm X S c e G) (sem Atm i n own X S e G x)
  | @unit i l f _ ih =>
    intro n own X S m
    exact ih (n+1) own X S m (sem Atm i n own X S)
  | @mark l b f _ ih =>
    intro n own X S m N
    exact ih n own X S m (sem Atm l n own X S) N
  | @deep b k f _ ih =>
    intro n own X S m F N
    exact ih n (some (n-1)) (PN X) (pnBase S) m 3 (P (pnBase S) 2) (cstep Atm S n)
      (sem Atm b n own X S) F N
  | @nodeLeaf s i k =>
    intro n own X S m
    cases s with
    | it =>
      intro e G x
      show Le S e (sem Atm (rep (fun j => .node j k) (2^m) i) n own X S e G x) _
      rw [sem_rep_node_it]
      exact le_sup S e
        (fun N => (sem Atm k n none X S (e+1) (P S e) G)^[N] (sem Atm i n own X S e G x)) (2^m)
    | fo =>
      show Le (pnBase S) 1 (sem Atm (rep (fun j => .node j k) (2^m) i) n own X S) _
      rw [sem_rep_node_fo]
      exact le_sup (pnBase S) 1
        (fun N => (sem Atm k n none (PN X) (pnBase S) 2 (P (pnBase S) 1) (P (pnBase S) 0))^[N]
          (sem Atm i n own X S)) (2^m)
    | bd =>
      show Le (pnBase S) 2 (sem Atm (rep (fun j => .node j k) (2^m) i) n own X S) _
      rw [sem_rep_node_bd]
      exact le_sup (pnBase S) 2
        (fun N => (sem Atm k n none (PN X) (pnBase S) 3 (P (pnBase S) 2) (P (pnBase S) 1))^[N]
          (sem Atm i n own X S)) (2^m)
  | reqLeaf c i k =>
    intro n own X S m e G x
    show Le S e (sem Atm (rep (fun j => .req c j k) (2^m) i) n own X S e G x) _
    rw [sem_rep_req]
    exact le_sup S e
      (fun N => (sem Atm k n (some c) X S (e+1) (P S e) (Atm X S c e G))^[N]
        (sem Atm i n own X S e G x)) (2^m)
  | unitLeaf i l =>
    intro n own X S m
    show (pnBase S).le (sem Atm (rep (fun j => .unit j l) (2^m) i) n own X S) _
    rw [sem_rep_unit]
    exact le_sup (pnBase S) 0 (fun N => (sem Atm l (n+1) own X S)^[N] (sem Atm i n own X S)) (2^m)
  | markLeaf l b =>
    intro n own X S m
    show Le (pnBase S) 1 (sem Atm (rep (fun j => .mark j b) (2^m) l) n own X S) _
    rw [sem_rep_mark]
    exact le_sup (pnBase S) 1 (fun N => (sem Atm b n own X S)^[N] (sem Atm l n own X S)) (2^m)
  | copyLeaf b k =>
    intro n own X S m
    show Le (pnBase S) 2 (sem Atm (rep (fun x => .copy x k) (2^m) b) n own X S) _
    rw [sem_rep_copy]
    exact le_sup (pnBase S) 2
      (fun N => (sem Atm k n (some (n-1)) (PN X) (pnBase S) 3 (P (pnBase S) 2)
        (cstep Atm S n))^[N] (sem Atm b n own X S)) (2^m)

/-! ### Moves -/

section
variable (n : ℕ) (X : Type 1) (S : Base X)

/-- **`unit0`, ordinary owner: exact.** -/
theorem sem_unit0_none (i : Tm .it) :
    sem Atm (.unit i .nil) n none X S = sem Atm (.node i i) n none X S := rfl

/-- **`unit0`, owner in request form with cap `c`: exact** (`X (some c) i i = req c i i`). -/
theorem sem_unit0_some (c : ℕ) (i : Tm .it) :
    sem Atm (.unit i .nil) n (some c) X S = sem Atm (.req c i i) n (some c) X S := rfl

/-- `mark0` with an ordinary captured owner: `mark l nil ⟶ node l L` (`L` the lifted list
of the innermost frame) does not increase the forest, if the material is dominated by the
innermost atom at level 1 over `PN X`. -/
theorem mark0_le (own : Option ℕ) (l : Tm .fo) (L : Tm .it)
    (h : Le (pnBase S) 2 (sem Atm L n none (PN X) (pnBase S) 2 (P (pnBase S) 1) (P (pnBase S) 0))
      (Atm (PN X) (pnBase S) (n-1) 1 (P (pnBase S) 0))) :
    LeS S .fo (sem Atm (.node l L) n own X S) (sem Atm (.mark l .nil) n own X S) :=
  fun N => h (sem Atm l n own X S) N

/-- `copy` with an ordinary captured owner: `copy b nil ⟶ node b L` does not increase the
body, if the material is dominated by the innermost atom at level 2 over `PN X`. -/
theorem copy_le (own : Option ℕ) (b : Tm .bd) (L : Tm .it)
    (h : Le (pnBase S) 3 (sem Atm L n none (PN X) (pnBase S) 3 (P (pnBase S) 2) (P (pnBase S) 1))
      (cstep Atm S n)) :
    LeS S .bd (sem Atm (.node b L) n own X S) (sem Atm (.copy b .nil) n own X S) :=
  fun F N => h (sem Atm b n own X S) F N

/-- `reqLeaf` with an ordinary captured owner: `req c i nil ⟶ node i L`. -/
theorem reqLeaf_le (own : Option ℕ) (c : ℕ) (i L : Tm .it)
    (h : ∀ e (G : Fn X (e+1)), Le S (e+1) (sem Atm L n none X S (e+1) (P S e) G) (Atm X S c e G)) :
    LeS S .it (sem Atm (.node i L) n own X S) (sem Atm (.req c i .nil) n own X S) :=
  fun e G x => h e G (sem Atm i n own X S e G x)

end

/-! ### The ordinal base -/

/-- The root value of an Items term: no frames, ordinary owner, level 0, against the
successor, from `0`. -/
noncomputable def val (t : Tm .it) : Ordinal.{0} :=
  sem Atm t 0 none Ordinal.{0} ordBase 0 succF zeroF

theorem val_nil : val Atm .nil = 0 := rfl

theorem val_leaf (i : Tm .it) : val Atm (.node i .nil) = val Atm i + 1 := by
  change Order.succ (val Atm i) = _
  exact Order.succ_eq_add_one _

/-- **The limit law of `SupLawful` on this fragment, for every atom family.** -/
theorem val_lim {t : Tm .it} {f : ℕ → Tm .it} (h : Lim t f) :
    (⨆ m, val Atm (f (m+1))) ≤ val Atm t :=
  Ordinal.iSup_le fun m => lim_le Atm h 0 none Ordinal.{0} ordBase (m+1) 0 succF zeroF

/-- The `unit0` move law at the root, with equality. -/
theorem val_unit0 (i : Tm .it) : val Atm (.unit i .nil) = val Atm (.node i i) := rfl

end LogicUnity.CrossRepo.Gain2BodyForest

#print axioms LogicUnity.CrossRepo.Gain2BodyForest.lim_le
#print axioms LogicUnity.CrossRepo.Gain2BodyForest.sem_markLeaf
#print axioms LogicUnity.CrossRepo.Gain2BodyForest.sem_copyLeaf
#print axioms LogicUnity.CrossRepo.Gain2BodyForest.sem_unit0_some
#print axioms LogicUnity.CrossRepo.Gain2BodyForest.mark0_le
#print axioms LogicUnity.CrossRepo.Gain2BodyForest.copy_le
#print axioms LogicUnity.CrossRepo.Gain2BodyForest.reqLeaf_le
#print axioms LogicUnity.CrossRepo.Gain2BodyForest.val_lim
#print axioms LogicUnity.CrossRepo.Gain2BodyForest.val_leaf
