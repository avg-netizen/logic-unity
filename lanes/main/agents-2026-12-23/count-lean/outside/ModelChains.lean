import Forest
import RelativeChains.Beta
import Ramified.Logic
import Hierarchy

/-! Not part of our library: this file needs modules of an outside project (proof-theoretic-ordinal-results, folder bms-bounds), which are only in
the sandbox on the T14.

**Finite chains of coded models of ACA₀ in the models of Π¹ₙ-CA₀.** That project defines two conditions on a model M of `theory n`:
`Reflection M h` (a chain of sets closed under six arithmetical operations, which agree on a fixed list of tests), and `BetaChains M h` (a chain of
coded models of ACA₀, each a member of the next one, which agree with the last one on all Σ¹ₕ formulas with parameters). It proves
`BetaChains → Reflection` (`reflection_of_beta`) and `Reflection M n` for all M ⊨ `theory n`, n ≥ 1 (`positive_reflection`). Here, towards the
converse:

* `dec`: each arithmetical formula has a program of that project, for an assignment coded by one number and one set;
* `aca_of_closed`: the columns of a set closed under the six operations are a model of ACA₀. -/
namespace QiOutside.Chains

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Item1StructuralExample (SortName)
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open BMSBounds
open Z2BM4.FormalEndpoint (number)
open BMSBounds.ColumnDescent (Bits bits part owns Present Context Matrix FilterTest ArithmeticMatrix ArithmeticFilter)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains
open BMSBounds.RealSubmodel (Family model liftEnv lift_push arithmetic)

variable {M : Structure.{0,0,0,0} sig} {m : ℕ} {B F : SortContext sig}

/-! ### 1. Programs with one value -/

/-- The program a has at the number q the one value n. -/
def Val (a : Program) (q n : Num M) : Prop := ∀ (X p v : Bits M) (y : Num M), a.run X p v q y ↔ y = n

def zP : Program := .op .z .input .input
def lastP : Program := .op .last .input .input
def shiftP (a : Program) : Program := .op .shift a .input
def pairP (a b : Program) : Program := .op .add (.op .times (.op .add a b) (.op .add a b)) a
def leftP (a : Program) : Program := .op .next (pairP zP a) .input

theorem val_z (q : Num M) : Val zP q (zero M) := fun _ _ _ _ => Iff.rfl

theorem val_succ {a : Program} {q n : Num M} (h : Val a q n) : Val (.op .next a .input) q (succ n) := fun X p v y => by
  simp only [Program.run, Op.eval, h X p v, exists_eq_left]

theorem val_add {a b : Program} {q n k : Num M} (h : Val a q n) (g : Val b q k) : Val (.op .add a b) q (DiagramPairing.add n k) := fun X p v y => by
  simp [Program.run, Op.eval, h X p v, g X p v]

theorem val_mul {a b : Program} {q n k : Num M} (h : Val a q n) (g : Val b q k) : Val (.op .times a b) q (mul n k) := fun X p v y => by
  simp [Program.run, Op.eval, h X p v, g X p v]

theorem val_pair {a b : Program} {q n k : Num M} (h : Val a q n) (g : Val b q k) : Val (pairP a b) q (pair n k) :=
  val_add (val_mul (val_add h g) (val_add h g)) h

theorem val_left {a : Program} {q n : Num M} (h : Val a q n) : Val (leftP a) q (left n) := val_succ (val_pair (val_z q) h)

theorem val_last (hm : Theory.Models M (theory m)) (q x : Num M) : Val lastP (pair q x) x := fun X p v y =>
  ⟨fun ⟨_, e⟩ => (FragmentPairing.injective hm e).2.symm, fun e => ⟨q, by rw [e]⟩⟩

theorem val_shift (hm : Theory.Models M (theory m)) {a : Program} {q n : Num M} (h : Val a q n) (x : Num M) : Val (shiftP a) (pair q x) n :=
  fun X p v y => by
    constructor
    · rintro ⟨i, j, e, r⟩
      rw [← (FragmentPairing.injective hm e).1] at r
      exact (h X p v y).1 r
    · exact fun e => ⟨q, x, rfl, (h X p v y).2 e⟩

/-! ### 2. An assignment as one number and one set -/

/-- For each variable a program: it gives the value of a number variable, and the number of the column of a set variable. -/
structure Lay (B F : SortContext sig) where
  b : ∀ {s}, Variable B s → Program
  f : ∀ {s}, Variable F s → Program

def Sits (p : Bits M) : (s : SortName) → M.Carrier s → Num M → Prop
  | .num, x, n => x = n
  | .set, Y, n => bits Y = part p n

/-- The number q and the set p give the assignment E. -/
def Fits (L : Lay B F) (E : Env M B F) (q : Num M) (p : Bits M) : Prop :=
  (∀ {s} (i : Variable B s), ∃ n, Val (L.b i) q n ∧ Sits p s (E.boundVal i) n) ∧
    ∀ {s} (i : Variable F s), ∃ n, Val (L.f i) q n ∧ Sits p s (E.freeVal i) n

/-- One more bound number. -/
def numB (L : Lay B F) : Lay (N :: B) F where
  b i := match i with
    | .here => lastP
    | .there j => shiftP (L.b j)
  f i := shiftP (L.f i)

/-- One more free number. -/
def numF (L : Lay B F) : Lay B (N :: F) where
  b i := shiftP (L.b i)
  f i := match i with
    | .here => lastP
    | .there j => shiftP (L.f j)

def shP : SortName → Program → Program
  | .num, a => a
  | .set, a => leftP a

/-- One more bound set: it is column zero, and column n goes to column left n. -/
def setB (L : Lay B F) : Lay (S :: B) F where
  b {s} i := match i with
    | .here => zP
    | .there j => shP s (L.b j)
  f {s} i := shP s (L.f i)

def setF (L : Lay B F) : Lay B (S :: F) where
  b {s} i := shP s (L.b i)
  f {s} i := match i with
    | .here => zP
    | .there j => shP s (L.f j)

section fits
variable {L : Lay B F} {E : Env M B F} {q : Num M} {p p' : Bits M}

theorem Fits.numB (hm : Theory.Models M (theory m)) (h : Fits L E q p) (x : Num M) :
    Fits (numB L) (E.pushBound (sort := N) x) (pair q x) p := by
  constructor
  · intro s i
    cases i with
    | here => exact ⟨x, val_last hm q x, rfl⟩
    | there j => obtain ⟨n, a, b⟩ := h.1 j; exact ⟨n, val_shift hm a x, b⟩
  · intro s i
    obtain ⟨n, a, b⟩ := h.2 i; exact ⟨n, val_shift hm a x, b⟩

theorem Fits.numF (hm : Theory.Models M (theory m)) (h : Fits L E q p) (x : Num M) :
    Fits (numF L) (E.pushFree (sort := N) x) (pair q x) p := by
  constructor
  · intro s i
    obtain ⟨n, a, b⟩ := h.1 i; exact ⟨n, val_shift hm a x, b⟩
  · intro s i
    cases i with
    | here => exact ⟨x, val_last hm q x, rfl⟩
    | there j => obtain ⟨n, a, b⟩ := h.2 j; exact ⟨n, val_shift hm a x, b⟩

theorem sits_sh (e : ∀ n, part p' (left n) = part p n) : ∀ (s : SortName) (x : M.Carrier s) {a : Program},
    (∃ n, Val a q n ∧ Sits p s x n) → ∃ n, Val (shP s a) q n ∧ Sits p' s x n
  | .num, _, _, h => h
  | .set, _, _, ⟨n, a, b⟩ => ⟨left n, val_left a, b.trans (e n).symm⟩

theorem Fits.setB (e : ∀ n, part p' (left n) = part p n) {Y : Real M} (z : bits Y = part p' (zero M)) (h : Fits L E q p) :
    Fits (setB L) (E.pushBound (sort := S) Y) q p' := by
  constructor
  · intro s i
    cases i with
    | here => exact ⟨_, val_z q, z⟩
    | there j => exact sits_sh e _ _ (h.1 j)
  · intro s i
    exact sits_sh e _ _ (h.2 i)

theorem Fits.setF (e : ∀ n, part p' (left n) = part p n) {Y : Real M} (z : bits Y = part p' (zero M)) (h : Fits L E q p) :
    Fits (setF L) (E.pushFree (sort := S) Y) q p' := by
  constructor
  · intro s i
    exact sits_sh e _ _ (h.1 i)
  · intro s i
    cases i with
    | here => exact ⟨_, val_z q, z⟩
    | there j => exact sits_sh e _ _ (h.2 j)

end fits

theorem term (L : Lay B F) : {s : SortName} → (t : Term sig B F s) → ∃ a : Program, ∀ (E : Env M B F) (q : Num M) (p : Bits M), Fits L E q p →
    ∃ n, Val a q n ∧ Sits p s (t.eval E) n
  | _, .bvar i => ⟨L.b i, fun _ _ _ h => h.1 i⟩
  | _, .fvar i => ⟨L.f i, fun _ _ _ h => h.2 i⟩
  | _, .app Func.zero .nil => ⟨zP, fun _ q _ _ => ⟨_, val_z q, rfl⟩⟩
  | _, .app Func.succ (.cons t .nil) => by
    obtain ⟨a, h⟩ := term L t
    refine ⟨.op .next a .input, fun E q p f => ?_⟩
    obtain ⟨n, v, e⟩ := h E q p f
    exact ⟨_, val_succ v, congrArg succ (show t.eval E = n from e)⟩
  | _, .app Func.add (.cons t (.cons u .nil)) => by
    obtain ⟨a, h⟩ := term L t
    obtain ⟨b, g⟩ := term L u
    refine ⟨.op .add a b, fun E q p f => ?_⟩
    obtain ⟨n, v, e⟩ := h E q p f
    obtain ⟨k, w, e'⟩ := g E q p f
    exact ⟨_, val_add v w, congrArg₂ DiagramPairing.add (show t.eval E = n from e) (show u.eval E = k from e')⟩
  | _, .app Func.mul (.cons t (.cons u .nil)) => by
    obtain ⟨a, h⟩ := term L t
    obtain ⟨b, g⟩ := term L u
    refine ⟨.op .times a b, fun E q p f => ?_⟩
    obtain ⟨n, v, e⟩ := h E q p f
    obtain ⟨k, w, e'⟩ := g E q p f
    exact ⟨_, val_mul v w, congrArg₂ mul (show t.eval E = n from e) (show u.eval E = k from e')⟩

/-- The program c decides a. -/
def Dec (L : Lay B F) (a : Formula sig B F) (c : Program) (M : Structure.{0,0,0,0} sig) : Prop :=
  ∀ (E : Env M B F) (q : Num M) (p : Bits M), Fits L E q p → ∀ (X v : Bits M) (y : Num M), c.run X p v q y ↔ a.satisfies E

theorem dec_mem (L : Lay B F) : ∀ ts : Arguments sig B F [N, S], ∃ c, Dec L (.rel () ts) c M
  | .cons t (.cons u .nil) => by
    obtain ⟨a, h⟩ := term (M := M) L t
    obtain ⟨b, g⟩ := term (M := M) L u
    refine ⟨.op .param (pairP b a) .input, fun E q p f X v y => ?_⟩
    obtain ⟨n, w, e⟩ := h E q p f
    obtain ⟨k, w', e'⟩ := g E q p f
    have e : t.eval E = n := e
    have e' : bits (u.eval E) = part p k := e'
    show (∃ i, (pairP b a).run X p v q i ∧ p i) ↔ bits (u.eval E) (t.eval E)
    rw [e', e]
    simp only [val_pair w' w X p v, exists_eq_left]
    exact Iff.rfl

/-- **Each arithmetical formula has a program.** -/
theorem dec (hm : Theory.Models M (theory m)) (a : Formula sig B F) (ar : ArithMatrix a) (L : Lay B F) : ∃ c, Dec L a c M := by
  have no : ∀ {B F} {L : Lay B F} {a : Formula sig B F} {c}, Dec L a c M → Dec L (.neg a) (.op .neg c .input) M :=
    fun h E q p f X v y => not_congr (h E q p f X v y)
  have an : ∀ {B F} {L : Lay B F} {a b : Formula sig B F} {c d}, Dec L a c M → Dec L b d M → Dec L (.conj a b) (.op .con c d) M :=
    fun h g E q p f X v y => and_congr (h E q p f X v y) (g E q p f X v y)
  have con : ∀ {B F} {L : Lay B F} {a b : Formula sig B F} {c}, Dec L a c M → (∀ E : Env M B F, a.satisfies E ↔ b.satisfies E) → Dec L b c M :=
    fun h g E q p f X v y => (h E q p f X v y).trans (g E)
  have ex : ∀ {B F} {L : Lay B F} {a : Formula sig (N :: B) F} {c}, Dec (numB L) a c M → Dec L (.existsE N a) (.op .ex c .input) M :=
    fun h E q p f X v y => exists_congr fun i => h _ _ _ (f.numB hm i) X v y
  have tr : ∀ {B F} {L : Lay B F}, Dec L (.truth : Formula sig B F) (.op .eq .input .input) M :=
    fun E q p f X v y => ⟨fun _ => trivial, fun _ => ⟨q, rfl, rfl⟩⟩
  induction a with
  | truth => exact ⟨_, tr⟩
  | falsum => exact ⟨_, con (no tr) fun E => ⟨fun h => h trivial, fun h => h.elim⟩⟩
  | rel r ts => cases r; exact dec_mem L ts
  | @equal _ _ s x y =>
    cases s with
    | set => cases ar
    | num =>
      obtain ⟨a, h⟩ := term (M := M) L x
      obtain ⟨b, g⟩ := term (M := M) L y
      refine ⟨.op .eq a b, fun E q p f X v z => ?_⟩
      obtain ⟨n, w, e⟩ := h E q p f
      obtain ⟨k, w', e'⟩ := g E q p f
      have e : x.eval E = n := e
      have e' : y.eval E = k := e'
      show (∃ i, a.run X p v q i ∧ b.run X p v q i) ↔ x.eval E = y.eval E
      rw [e, e']
      simp only [w X p v, w' X p v, exists_eq_left]
  | neg a ih => obtain ⟨c, h⟩ := ih ar L; exact ⟨_, no h⟩
  | conj a b ih jh => obtain ⟨c, h⟩ := ih ar.1 L; obtain ⟨d, g⟩ := jh ar.2 L; exact ⟨_, an h g⟩
  | disj a b ih jh =>
    obtain ⟨c, h⟩ := ih ar.1 L; obtain ⟨d, g⟩ := jh ar.2 L
    exact ⟨_, con (no (an (no h) (no g))) fun E => by simp only [Formula.satisfies]; tauto⟩
  | imp a b ih jh =>
    obtain ⟨c, h⟩ := ih ar.1 L; obtain ⟨d, g⟩ := jh ar.2 L
    exact ⟨_, con (no (an h (no g))) fun E => by simp only [Formula.satisfies]; tauto⟩
  | iff a b ih jh =>
    obtain ⟨c, h⟩ := ih ar.1 L; obtain ⟨d, g⟩ := jh ar.2 L
    exact ⟨_, con (an (no (an h (no g))) (no (an g (no h)))) fun E => by simp only [Formula.satisfies]; tauto⟩
  | forallE s a ih =>
    cases s with
    | set => cases ar.1
    | num =>
      obtain ⟨c, h⟩ := ih ar.2 (numB L)
      exact ⟨_, con (no (ex (no h))) fun E => by simp only [Formula.satisfies, not_exists, not_not]⟩
  | existsE s a ih =>
    cases s with
    | set => cases ar.1
    | num => obtain ⟨c, h⟩ := ih ar.2 (numB L); exact ⟨_, ex h⟩

/-! ### 3. The columns of a closed set are a model of ACA₀ -/

section stack
variable {r a b d : Bits M}

theorem left_inj (hm : Theory.Models M (theory m)) {i j : Num M} (e : left i = left j) : i = j := by
  have inj : ∀ i j : Num M, succ i = succ j → i = j := hm _ .injective
  exact (FragmentPairing.injective hm (inj _ _ e)).2

theorem left_ne_right (hm : Theory.Models M (theory m)) {i j : Num M} (e : left i = right j) : False := by
  have inj : ∀ i j : Num M, succ i = succ j → i = j := hm _ .injective
  have nz : ∀ j : Num M, succ j ≠ zero M := hm _ .nonzero
  exact nz _ (FragmentPairing.injective hm (inj _ _ e)).1.symm

theorem stack_zero (hm : Theory.Models M (theory m)) (h : Stack r a b d) : part d (zero M) = r := by
  have nz : ∀ j : Num M, succ j ≠ zero M := hm _ .nonzero
  refine funext fun x => propext ((h _ x).trans ⟨?_, fun q => .inl ⟨rfl, q⟩⟩)
  rintro (⟨_, q⟩ | ⟨j, e, _⟩ | ⟨j, e, _⟩)
  · exact q
  · exact (nz _ e.symm).elim
  · exact (nz _ e.symm).elim

theorem stack_left (hm : Theory.Models M (theory m)) (h : Stack r a b d) (n : Num M) : part d (left n) = part a n := by
  have nz : ∀ j : Num M, succ j ≠ zero M := hm _ .nonzero
  refine funext fun x => propext ((h _ x).trans ⟨?_, fun q => .inr (.inl ⟨n, rfl, q⟩)⟩)
  rintro (⟨e, _⟩ | ⟨j, e, q⟩ | ⟨j, e, _⟩)
  · exact (nz _ e).elim
  · rw [left_inj hm e]; exact q
  · exact (left_ne_right hm e).elim

end stack

/-- An assignment with sets from A as one number and one set of A. -/
theorem encode (hm : Theory.Models M (theory m)) : ∀ F : SortContext sig, ∃ L : Lay [] F, ∀ A : Bits M, Closed A → ∀ E : Env M [] F,
    (∀ i : Variable F S, owns A (bits (E.freeVal i))) → ∃ q p, owns A p ∧ Fits L E q p
  | [] => ⟨⟨(fun i => nomatch i), (fun i => nomatch i)⟩, fun A h E _ => by
      obtain ⟨z, hz, _⟩ := h.single (zero M)
      exact ⟨zero M, z, hz, (fun i => nomatch i), (fun i => nomatch i)⟩⟩
  | s :: F => by
    obtain ⟨L, hL⟩ := encode hm F
    have split : ∀ E : Env M [] (s :: F), E = (⟨E.boundVal, fun i => E.freeVal (.there i)⟩ : Env M [] F).pushFree (E.freeVal .here) := fun E => by
      apply Env.ext
      · intro _ i; cases i
      · intro _ i; cases i <;> rfl
    cases s with
    | num =>
      refine ⟨numF L, fun A h E hE => ?_⟩
      obtain ⟨q, p, hp, f⟩ := hL A h ⟨E.boundVal, fun i => E.freeVal (.there i)⟩ fun i => hE (.there i)
      rw [split E]
      exact ⟨_, p, hp, f.numF hm _⟩
    | set =>
      refine ⟨setF L, fun A h E hE => ?_⟩
      obtain ⟨q, p, hp, f⟩ := hL A h ⟨E.boundVal, fun i => E.freeVal (.there i)⟩ fun i => hE (.there i)
      obtain ⟨p', hp', st⟩ := h.stack (hE .here) hp hp
      rw [split E]
      exact ⟨q, p', hp', f.setF (stack_left hm st) (stack_zero hm st).symm⟩

/-- Arithmetical comprehension inside a closed set. -/
theorem comp_closed (hm : Theory.Models M (theory m)) {A : Bits M} (h : Closed A) {F : SortContext sig} (a : OpenFormula sig (N :: F))
    (ar : ArithMatrix a) (E : Env M [] F) (hE : ∀ i : Variable F S, owns A (bits (E.freeVal i))) :
    ∃ Y, owns A Y ∧ ∀ i, Y i ↔ a.satisfies (E.pushFree (sort := N) i) := by
  obtain ⟨L, hL⟩ := encode hm F
  obtain ⟨q, p, hp, f⟩ := hL A h E hE
  obtain ⟨c, hc⟩ := dec hm a ar (numF L)
  let d : Program := .op .ex (.op .con c lastP) .input
  obtain ⟨G, D, _, hD, ct⟩ := d.available hm h hp hp hp
  have e := d.sound hm ct
  refine ⟨part (part D (zero M)) q, h.proj (h.proj hD _) _, fun y => ?_⟩
  show graph (part D (zero M)) q y ↔ _
  rw [e]
  constructor
  · rintro ⟨i, h1, h2⟩
    obtain rfl := (val_last hm q i _ _ _ _).1 h2
    exact (hc _ _ _ (f.numF hm _) _ _ _).1 h1
  · exact fun s => ⟨y, (hc _ _ _ (f.numF hm _) _ _ _).2 s, (val_last hm q y _ _ _ _).2 rfl⟩

/-- The columns of A. -/
def fam (hm : Theory.Models M (theory m)) (A : Real M) : Family M :=
  ⟨fun R => owns (bits A) (bits R), by
    obtain ⟨R, h⟩ := (show Present (bits A) from ⟨A, rfl⟩).part hm (zero M)
    exact ⟨R, zero M, h.symm⟩⟩

/-- **The columns of a closed set are a model of ACA₀.** -/
theorem aca_of_closed (hm : Theory.Models M (theory m)) (A : Real M) (h : Closed (bits A)) : Theory.Models (model (fam hm A)) (theory 0) := by
  intro s law
  cases law with
  | nonzero => exact hm _ .nonzero
  | injective => exact hm _ .injective
  | predecessor => exact hm _ .predecessor
  | addZero => exact hm _ .addZero
  | addSucc => exact hm _ .addSucc
  | mulZero => exact hm _ .mulZero
  | mulSucc => exact hm _ .mulSucc
  | extensionality =>
    have ext : ∀ X Y : Real M, (∀ z, member z X ↔ member z Y) → X = Y := hm _ .extensionality
    exact fun P Q g => Subtype.ext (ext _ _ g)
  | induction =>
    have ind : ∀ Y : Real M, (member (zero M) Y ∧ (∀ j, member j Y → member (succ j) Y)) → ∀ j, member j Y := hm _ .induction
    exact fun X hx i => ind X.1 hx i
  | comprehension a level =>
    refine Hierarchy.comprehension_true a fun e => ?_
    have ar := Ramified.Logic.zero level
    obtain ⟨Y, hY, r⟩ := comp_closed hm h a ar (liftEnv (fam hm A) e) fun i => (e.freeVal i).2
    obtain ⟨R, rfl⟩ := (show Present (bits A) from ⟨A, rfl⟩).project hm hY
    refine ⟨⟨R, hY⟩, fun i => (r i).trans ?_⟩
    rw [← arithmetic (fam hm A) a ar]
    refine Iff.of_eq (congrArg a.satisfies (Env.ext ?_ ?_))
    · intro _ v; cases v
    · intro _ v; cases v <;> rfl

/-- A closed set as a code of a model. -/
def code (hm : Theory.Models M (theory m)) (A : Real M) (h : Closed (bits A)) : Code M where
  name := A
  sets := fam hm A
  coded := by
    funext Y
    refine propext ⟨?_, fun hY => ?_⟩
    · rintro ⟨R, hR, rfl⟩; exact hR
    · obtain ⟨R, rfl⟩ := (show Present (bits A) from ⟨A, rfl⟩).project hm hY
      exact ⟨R, hY, rfl⟩
  aca := aca_of_closed hm A h

#print axioms aca_of_closed
end QiOutside.Chains
