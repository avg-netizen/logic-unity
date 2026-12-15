import LogicUnity.CrossRepo.ReflectionWaveBoundary

/-! The finite-game step used by the tagged ordered-sum proof.
Atomic matching includes every row arity, not only step-two triples. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TaggedSumGame

open FirstOrder FirstOrder.Language DiagramLanguage

variable {X Y : Type*} [LT X] [LT Y]

def Atomic (R : List X → ℕ → Prop) (S : List Y → ℕ → Prop)
    {n : ℕ} (a : Fin n → X) (b : Fin n → Y) : Prop :=
  (∀ i j, a i=a j ↔ b i=b j) ∧
  (∀ i j, a i<a j ↔ b i<b j) ∧
  ∀ (k l : ℕ) (ids : Fin k → Fin n), R (List.ofFn (a ∘ ids)) l ↔ S (List.ofFn (b ∘ ids)) l

def Game (R : List X → ℕ → Prop) (S : List Y → ℕ → Prop) :
    ℕ → {n : ℕ} → (Fin n → X) → (Fin n → Y) → Prop
  | 0, _, a, b => Atomic R S a b
  | d+1, _, a, b =>
    Atomic R S a b ∧
    (∀ x, ∃ y, Game R S d (Fin.snoc a x) (Fin.snoc b y)) ∧
    ∀ y, ∃ x, Game R S d (Fin.snoc a x) (Fin.snoc b y)

theorem Game.atomic {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop}
    {d n : ℕ} {a : Fin n → X} {b : Fin n → Y} (h : Game R S d a b) : Atomic R S a b := by
  cases d with
  | zero => exact h
  | succ d => exact h.1

def qrank : ∀ {n}, language.BoundedFormula Empty n → ℕ
  | _,.falsum => 0
  | _,.equal _ _ => 0
  | _,.rel _ _ => 0
  | _,.imp p q => max (qrank p) (qrank q)
  | _,.all q => qrank q+1

private def varIndex {n : ℕ} : language.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => e.elim
  | .var (.inr i) => i
  | .func e _ => e.elim

private theorem var_realize {R : List X → ℕ → Prop} {n : ℕ}
    (a : Fin n → X) (t : language.Term (Empty ⊕ Fin n)) :
    letI := structureOf R
    t.realize (Sum.elim Empty.elim a) = a (varIndex t) := by
  letI := structureOf R
  cases t with
  | var x =>
    cases x with
    | inl e => cases e
    | inr i => rfl
  | func f ts => cases f

/-- Finite-game truth transfer for the repository's relational
language, with no assumption that rows are of bounded arity. -/
theorem game_realize {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop}
    {n : ℕ} (φ : language.BoundedFormula Empty n)
    {d : ℕ} {a : Fin n → X} {b : Fin n → Y}
    (steps : qrank φ≤d) (g : Game R S d a b) :
    @BoundedFormula.Realize language X (structureOf R) Empty n φ Empty.elim a ↔
    @BoundedFormula.Realize language Y (structureOf S) Empty n φ Empty.elim b := by
  letI TX := structureOf R
  letI TY := structureOf S
  induction φ generalizing d with
  | falsum => exact Iff.rfl
  | equal t u =>
    change t.realize (Sum.elim Empty.elim a)=u.realize (Sum.elim Empty.elim a) ↔
      t.realize (Sum.elim Empty.elim b)=u.realize (Sum.elim Empty.elim b)
    simpa only [var_realize] using g.atomic.1 (varIndex t) (varIndex u)
  | rel r ts =>
    cases r with
    | lt =>
      change (ts 0).realize (Sum.elim Empty.elim a) < (ts 1).realize (Sum.elim Empty.elim a) ↔
        (ts 0).realize (Sum.elim Empty.elim b) < (ts 1).realize (Sum.elim Empty.elim b)
      simpa only [var_realize] using g.atomic.2.1 (varIndex (ts 0)) (varIndex (ts 1))
    | row k l =>
      change R (List.ofFn (fun i => (ts i).realize (Sum.elim Empty.elim a))) l ↔
        S (List.ofFn (fun i => (ts i).realize (Sum.elim Empty.elim b))) l
      simpa only [var_realize,Function.comp_def] using g.atomic.2.2 _ l (varIndex ∘ ts)
  | imp p q ip iq =>
    have dp : qrank p≤d := (le_max_left ..).trans steps
    have dq : qrank q≤d := (le_max_right ..).trans steps
    exact imp_congr (ip dp g) (iq dq g)
  | all φ ih =>
    cases d with
    | zero =>
      have h : qrank φ+1≤0 := steps
      omega
    | succ d =>
      have h : qrank φ+1≤d+1 := steps
      have ds : qrank φ≤d := Nat.le_of_succ_le_succ h
      change (∀ x : X, φ.Realize Empty.elim (Fin.snoc a x)) ↔
        (∀ y : Y, φ.Realize Empty.elim (Fin.snoc b y))
      constructor
      · intro p y
        obtain ⟨x,move⟩ := g.2.2 y
        exact (ih ds move).mp (p x)
      · intro p x
        obtain ⟨y,move⟩ := g.2.1 x
        exact (ih ds move).mpr (p y)

/-- If finite games can always be played from the given graph
tuples, the proposed map is an elementary embedding. -/
def elementaryOfGames (R : List X → ℕ → Prop) (S : List Y → ℕ → Prop) (f : X → Y)
    (h : ∀ (d n : ℕ) (a : Fin n → X), Game R S d a (f ∘ a)) :
    @ElementaryEmbedding language X Y (structureOf R) (structureOf S) := by
  letI TX := structureOf R
  letI TY := structureOf S
  refine ⟨f,?_⟩
  intro n φ a
  let ψ : language.BoundedFormula Empty n := BoundedFormula.relabel Sum.inr φ
  have go := (game_realize (R:=R) (S:=S) ψ le_rfl
    (h (qrank ψ) n a)).symm
  exact φ.realize_relabel_sumInr.symm.trans (go.trans φ.realize_relabel_sumInr)


/-- Interpret one unary marker as the sole nonempty row of the index
language. No index-level row of other shape is needed. -/
def indexRows {I : Type*} (tag : I → ℕ) : List I → ℕ → Prop
  | [i], l => tag i = l
  | _, _ => False

theorem Game.tag_eq {I J : Type*} [LT I] [LT J] {s : I → ℕ} {t : J → ℕ}
    {d n : ℕ} {a : Fin n → I} {b : Fin n → J}
    (g : Game (indexRows s) (indexRows t) d a b) (i : Fin n) : s (a i)=t (b i) := by
  have yes := g.atomic.2.2 1 (s (a i)) (fun _ => i)
  have e : s (a i)=s (a i) ↔ t (b i)=s (a i) := by
    simpa [indexRows,List.ofFn_succ,Function.comp_def] using yes
  exact (e.mp rfl).symm

/-- Both sums use the same two components. The tag may change the
set of allowed coordinates, e.g. by adjoining a singleton to
the block at a first or nonzero-limit index. -/
structure Cell (I : Type*) (U : Type*) (tag : I → ℕ) (permits : ℕ → U → Prop) where
  idx : I
  pos : U
  enabled : permits (tag idx) pos

instance {I U : Type*} [LT I] [LT U] {tag : I → ℕ} {permits : ℕ → U → Prop} :
    LT (Cell I U tag permits) where
  lt a b := a.idx<b.idx ∨ (a.idx=b.idx ∧ a.pos<b.pos)

private theorem cell_eq {I U : Type*} {s : I → ℕ} {permits : ℕ → U → Prop}
    {a b : Cell I U s permits} : a=b ↔ a.idx=b.idx ∧ a.pos=b.pos := by
  cases a; cases b; simp

def sumRows {I U : Type*} {tag : I → ℕ} {permits : ℕ → U → Prop}
    (R : ℕ → List U → ℕ → Prop) : List (Cell I U tag permits) → ℕ → Prop
  | [], _ => False
  | a::as,l => (∀ b ∈ as, b.idx=a.idx) ∧ R (tag a.idx) (a.pos::as.map Cell.pos) l

section Lift

variable {I J U : Type*} [LT I] [LT J] [LT U]
variable {s : I → ℕ} {t : J → ℕ} {permits : ℕ → U → Prop}

theorem sum_atomic (R : ℕ → List U → ℕ → Prop)
    {d n : ℕ} {a : Fin n → Cell I U s permits} {b : Fin n → Cell J U t permits}
    (indices : Game (indexRows s) (indexRows t) d (Cell.idx ∘ a) (Cell.idx ∘ b))
    (coords : ∀ i, (a i).pos=(b i).pos) : Atomic (sumRows R) (sumRows R) a b := by
  have eq := indices.atomic.1
  have lt := indices.atomic.2.1
  have tags (i : Fin n) : s (a i).idx = t (b i).idx := indices.tag_eq i
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [cell_eq,cell_eq,coords i,coords j]
    exact and_congr (eq i j) Iff.rfl
  · intro i j
    change ((a i).idx<(a j).idx ∨ ((a i).idx=(a j).idx ∧ (a i).pos<(a j).pos)) ↔
      ((b i).idx<(b j).idx ∨ ((b i).idx=(b j).idx ∧ (b i).pos<(b j).pos))
    rw [coords i,coords j,show (a i).idx < (a j).idx ↔ (b i).idx < (b j).idx from lt i j,
      show (a i).idx = (a j).idx ↔ (b i).idx = (b j).idx from eq i j]
  · intro k l ids
    cases k with
    | zero => simp [sumRows,List.ofFn_zero]
    | succ k =>
      rw [List.ofFn_succ,List.ofFn_succ,sumRows,sumRows]
      have cp : (List.ofFn (fun i => (a ∘ ids) i.succ)).map Cell.pos =
          (List.ofFn (fun i => (b ∘ ids) i.succ)).map Cell.pos := by
        rw [List.map_ofFn,List.map_ofFn]
        congr
        funext j
        exact coords _
      rw [cp]
      change (_ ∧ R (s (a (ids 0)).idx) ((a (ids 0)).pos::_) l) ↔ _
      rw [coords (ids 0),tags (ids 0)]
      apply and_congr ?_ Iff.rfl
      simp only [List.mem_ofFn]
      constructor
      · intro matchIdx q hq
        obtain ⟨j,rfl⟩ := hq
        exact (eq (ids j.succ) (ids 0)).mp (matchIdx _ ⟨j,rfl⟩)
      · intro matchIdx q hq
        obtain ⟨j,rfl⟩ := hq
        exact (eq (ids j.succ) (ids 0)).mpr (matchIdx _ ⟨j,rfl⟩)

/-- Lift a winning tagged-index game to the interpreted sum. Every
new point uses the responding index and *the same* fiber coordinate;
there is no further choice of an isomorphism once the tag is fixed. -/
theorem sum_game (R : ℕ → List U → ℕ → Prop)
    {d n : ℕ} {a : Fin n → Cell I U s permits} {b : Fin n → Cell J U t permits}
    (indices : Game (indexRows s) (indexRows t) d (Cell.idx ∘ a) (Cell.idx ∘ b))
    (coords : ∀ i, (a i).pos=(b i).pos) : Game (sumRows R) (sumRows R) d a b := by
  induction d generalizing n with
  | zero => exact sum_atomic R indices coords
  | succ d ih =>
    refine ⟨sum_atomic R indices coords,?_,?_⟩
    · intro x
      obtain ⟨j,g⟩ := indices.2.1 x.idx
      have eq : s x.idx=t j := by simpa only [Fin.snoc_last] using g.tag_eq (Fin.last n)
      let y : Cell J U t permits := ⟨j,x.pos,eq ▸ x.enabled⟩
      refine ⟨y,ih ?_ ?_⟩
      · simpa only [Fin.comp_snoc] using g
      · intro i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [y]
        · simpa using coords k
    · intro y
      obtain ⟨i,g⟩ := indices.2.2 y.idx
      have eq : s i=t y.idx := by simpa only [Fin.snoc_last] using g.tag_eq (Fin.last n)
      let x : Cell I U s permits := ⟨i,y.pos,eq.symm ▸ y.enabled⟩
      refine ⟨x,ih ?_ ?_⟩
      · simpa only [Fin.comp_snoc] using g
      · intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [x]
        · simpa using coords j

end Lift


theorem Game.weaken {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop}
    {d n : ℕ} {a : Fin n → X} {b : Fin n → Y}
    (h : Game R S (d+1) a b) : Game R S d a b := by
  induction d generalizing n with
  | zero => exact h.atomic
  | succ d ih =>
    refine ⟨h.atomic,?_,?_⟩
    · intro x
      obtain ⟨y,p⟩ := h.2.1 x
      exact ⟨y,ih p⟩
    · intro y
      obtain ⟨x,p⟩ := h.2.2 y
      exact ⟨x,ih p⟩

/-- An index tail bracketed by a fixed common prefix block and a
fixed cap block. These blocks never have to be found by the
moving-tail strategy. -/
inductive Fenced (I : Type*) where
  | lower | inner (i : I) | upper

namespace Fenced

instance {I : Type*} [LT I] : LT (Fenced I) where
  lt
    | .lower,.inner _ | .lower,.upper | .inner _,.upper => True
    | .inner i,.inner j => i<j
    | _,_ => False

def tag {I : Type*} (f : I → ℕ) : Fenced I → ℕ
  | .lower => 0
  | .upper => 1
  | .inner i => f i+2

def lift {I J : Type*} (f : I → J) : Fenced I → Fenced J
  | .lower => .lower
  | .upper => .upper
  | .inner i => .inner (f i)

@[simp] theorem lift_lower {I J : Type*} (f : I → J) :
    lift f Fenced.lower = Fenced.lower := rfl
@[simp] theorem lift_upper {I J : Type*} (f : I → J) :
    lift f Fenced.upper = Fenced.upper := rfl
@[simp] theorem lift_inner {I J : Type*} (f : I → J) (i : I) :
    lift f (Fenced.inner i) = Fenced.inner (f i) := rfl

end Fenced

private theorem fence_atomic {I J : Type*} [LT I] [LT J] {s : I → ℕ} {t : J → ℕ}
    {d k n : ℕ} {a : Fin k → I} {b : Fin k → J} (choices : Fin n → Fenced (Fin k))
    (g : Game (indexRows s) (indexRows t) d a b) :
    Atomic (indexRows (Fenced.tag s)) (indexRows (Fenced.tag t))
      (Fenced.lift a ∘ choices) (Fenced.lift b ∘ choices) := by
  have eq := g.atomic.1
  have lt := g.atomic.2.1
  have te (i) : Fenced.tag s (Fenced.lift a (choices i)) =
      Fenced.tag t (Fenced.lift b (choices i)) := by
    cases choices i with
    | lower => rfl
    | upper => rfl
    | inner j => simpa [Fenced.tag] using g.tag_eq j
  refine ⟨?_,?_,?_⟩
  · intro i j
    change Fenced.lift a (choices i)=Fenced.lift a (choices j) ↔
      Fenced.lift b (choices i)=Fenced.lift b (choices j)
    cases choices i <;> cases choices j <;> simp [eq]
  · intro i j
    change Fenced.lift a (choices i)<Fenced.lift a (choices j) ↔
      Fenced.lift b (choices i)<Fenced.lift b (choices j)
    cases choices i <;> cases choices j <;> simp only [Fenced.lift_lower,Fenced.lift_upper,Fenced.lift_inner]
    all_goals first | exact Iff.rfl | exact lt _ _
  · intro m l ids
    cases m with
    | zero => simp [indexRows,List.ofFn_zero]
    | succ m =>
      cases m with
      | zero => simpa [indexRows,List.ofFn_succ,Function.comp_def] using
          (show (Fenced.tag s (Fenced.lift a (choices (ids 0)))=l ↔
            Fenced.tag t (Fenced.lift b (choices (ids 0)))=l) by rw [te])
      | succ m => simp [indexRows,List.ofFn_succ]

private theorem lift_snoc_frozen {I : Type*} {k n : ℕ} (a : Fin k → I)
    (sel : Fin n → Fenced (Fin k)) (x : Fenced (Fin k)) :
    Fenced.lift a ∘ Fin.snoc sel x =
      Fin.snoc (Fenced.lift a ∘ sel) (Fenced.lift a x) := Fin.comp_snoc ..

private theorem lift_snoc_inner {I : Type*} {k n : ℕ} (a : Fin k → I)
    (sel : Fin n → Fenced (Fin k)) (x : I) :
    Fenced.lift (Fin.snoc a x) ∘
        Fin.snoc (Fenced.lift Fin.castSucc ∘ sel) (.inner (Fin.last k)) =
      Fin.snoc (Fenced.lift a ∘ sel) (.inner x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Function.comp_def]
  · simp only [Function.comp_apply,Fin.snoc_castSucc]
    cases sel j <;> simp

/-- Add the two common fixed blocks before and after the moving
indices. A move in a common block consumes only one round, while
a move in the tail consumes one round of its index game. -/
theorem fence_game {I J : Type*} [LT I] [LT J] {s : I → ℕ} {t : J → ℕ}
    {d k n : ℕ} {a : Fin k → I} {b : Fin k → J} (sel : Fin n → Fenced (Fin k))
    (g : Game (indexRows s) (indexRows t) d a b) :
    Game (indexRows (Fenced.tag s)) (indexRows (Fenced.tag t)) d
      (Fenced.lift a ∘ sel) (Fenced.lift b ∘ sel) := by
  induction d generalizing k n with
  | zero => exact fence_atomic sel g
  | succ d ih =>
    refine ⟨fence_atomic sel g,?_,?_⟩
    · intro x
      cases x with
      | lower =>
        refine ⟨.lower,?_⟩
        simpa only [lift_snoc_frozen,Fenced.lift_lower] using
          ih (Fin.snoc sel .lower) g.weaken
      | upper =>
        refine ⟨.upper,?_⟩
        simpa only [lift_snoc_frozen,Fenced.lift_upper] using
          ih (Fin.snoc sel .upper) g.weaken
      | inner x =>
        obtain ⟨y,next⟩ := g.2.1 x
        refine ⟨.inner y,?_⟩
        simpa only [lift_snoc_inner] using
          ih (Fin.snoc (Fenced.lift Fin.castSucc ∘ sel) (.inner (Fin.last k))) next
    · intro y
      cases y with
      | lower =>
        refine ⟨.lower,?_⟩
        simpa only [lift_snoc_frozen,Fenced.lift_lower] using
          ih (Fin.snoc sel .lower) g.weaken
      | upper =>
        refine ⟨.upper,?_⟩
        simpa only [lift_snoc_frozen,Fenced.lift_upper] using
          ih (Fin.snoc sel .upper) g.weaken
      | inner y =>
        obtain ⟨x,next⟩ := g.2.2 y
        refine ⟨.inner x,?_⟩
        simpa only [lift_snoc_inner] using
          ih (Fin.snoc (Fenced.lift Fin.castSucc ∘ sel) (.inner (Fin.last k))) next


/-- From unpointed games on the tagged tail indices, transfer any
formula whose parameters are in the common fixed prefix or the
paired cap. This is the precise finite-game sum step used in the
paper proof of existence of long canonical waves. -/
theorem fenced_sum_realize {I J U : Type*} [LT I] [LT J] [LT U]
    (s : I → ℕ) (t : J → ℕ) (permits : ℕ → U → Prop) (R : ℕ → List U → ℕ → Prop)
    {n : ℕ} (φ : language.BoundedFormula Empty n)
    (a : Fin n → Cell (Fenced I) U (Fenced.tag s) permits)
    (b : Fin n → Cell (Fenced J) U (Fenced.tag t) permits)
    (tags : ∀ i, ((a i).idx=Fenced.lower ∧ (b i).idx=Fenced.lower) ∨
      ((a i).idx=Fenced.upper ∧ (b i).idx=Fenced.upper))
    (coords : ∀ i, (a i).pos=(b i).pos)
    (tail : Game (indexRows s) (indexRows t) (qrank φ) Fin.elim0 Fin.elim0) :
    @BoundedFormula.Realize language _ (structureOf (sumRows R)) Empty n φ Empty.elim a ↔
    @BoundedFormula.Realize language _ (structureOf (sumRows R)) Empty n φ Empty.elim b := by
  classical
  let sel (i : Fin n) : Fenced (Fin 0) := if (a i).idx=Fenced.lower then .lower else .upper
  have pa : Fenced.lift Fin.elim0 ∘ sel = Cell.idx ∘ a := by
    funext i
    rcases tags i with ⟨ha,_⟩ | ⟨ha,_⟩ <;> simp [sel,ha]
  have pb : Fenced.lift Fin.elim0 ∘ sel = Cell.idx ∘ b := by
    funext i
    rcases tags i with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [sel,ha,hb]
  have g := fence_game sel tail
  rw [pa,pb] at g
  exact game_realize φ le_rfl (sum_game R g coords)

private theorem snoc_select {Z : Type*} {n k : ℕ} (a : Fin n → Z)
    (sel : Fin k → Fin n) (z : Z) :
    Fin.snoc a z ∘ Fin.snoc (Fin.castSucc ∘ sel) (Fin.last n) = Fin.snoc (a ∘ sel) z := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Function.comp_def]

/-- Restrict/repeat variables without consuming rounds. This is used
to read the definable unary tag of any already selected index. -/
theorem game_select {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop}
    {d n k : ℕ} {a : Fin n → X} {b : Fin n → Y} (sel : Fin k → Fin n)
    (g : Game R S d a b) : Game R S d (a ∘ sel) (b ∘ sel) := by
  have atoms {d n k : ℕ} {a : Fin n → X} {b : Fin n → Y} (sel : Fin k → Fin n)
      (g : Game R S d a b) : Atomic R S (a ∘ sel) (b ∘ sel) :=
    ⟨fun i j => g.atomic.1 (sel i) (sel j),fun i j => g.atomic.2.1 (sel i) (sel j),
      fun k l is => g.atomic.2.2 k l (sel ∘ is)⟩
  induction d generalizing n k with
  | zero => exact atoms sel g
  | succ d ih =>
    refine ⟨atoms sel g,?_,?_⟩
    · intro x
      obtain ⟨y,move⟩ := g.2.1 x
      refine ⟨y,?_⟩
      simpa only [snoc_select] using ih (Fin.snoc (Fin.castSucc ∘ sel) (Fin.last n)) move
    · intro y
      obtain ⟨x,move⟩ := g.2.2 y
      refine ⟨x,?_⟩
      simpa only [snoc_select] using ih (Fin.snoc (Fin.castSucc ∘ sel) (Fin.last n)) move


section MarkLimits

open ReflectionPinnedType

def emptyRows (X : Type*) : List X → ℕ → Prop := fun _ _ => False

def IsFirstOrLimit {X : Type*} [LT X] (x : X) : Prop :=
  ∀ q<x, ∃ y, q<y ∧ y<x

noncomputable def limitTag {X : Type*} [LT X] (x : X) : ℕ := by
  classical
  exact if IsFirstOrLimit x then 1 else 0

private def limitTest : language.BoundedFormula Empty 1 :=
  cofinalBelow Symbol.lt ⊤

private theorem limitTest_rank : qrank limitTest=2 := rfl

private theorem limitTest_realize {Z : Type*} [LT Z] (x : Z) :
    @Holds language Empty Z (structureOf (emptyRows Z)) limitTest Empty.elim x ↔
      IsFirstOrLimit x := by
  letI := structureOf (emptyRows Z)
  unfold limitTest
  rw [holds_cofinalBelow]
  simp [Holds,ReflectionPinnedType.Rel,IsFirstOrLimit]
  rfl

private theorem pure_tag_eq {d n : ℕ} {a : Fin n → X} {b : Fin n → Y}
    (g : Game (emptyRows X) (emptyRows Y) (d+2) a b) (i : Fin n) :
    limitTag (a i)=limitTag (b i) := by
  classical
  have cp := game_select (fun _ : Fin 1 => i) g
  have e := game_realize limitTest (by rw [limitTest_rank]; omega) cp
  change (@Holds language Empty X (structureOf (emptyRows X)) limitTest Empty.elim (a i) ↔
    @Holds language Empty Y (structureOf (emptyRows Y)) limitTest Empty.elim (b i)) at e
  rw [limitTest_realize,limitTest_realize] at e
  simp only [limitTag,e]

/-- The first-or-left-limit tag costs only two extra pure-order rounds.
This allows the ordinary finite-rank well-order game to supply the
tags used in the expanded canonical wave sum. -/
theorem tagged_of_pure {d n : ℕ} {a : Fin n → X} {b : Fin n → Y}
    (g : Game (emptyRows X) (emptyRows Y) (d+2) a b) :
    Game (indexRows limitTag) (indexRows limitTag) d a b := by
  have atomic {d n : ℕ} {a : Fin n → X} {b : Fin n → Y}
      (g : Game (emptyRows X) (emptyRows Y) (d+2) a b) :
      Atomic (indexRows limitTag) (indexRows limitTag) a b := by
    refine ⟨g.atomic.1,g.atomic.2.1,?_⟩
    intro k l ids
    cases k with
    | zero => simp [indexRows,List.ofFn_zero]
    | succ k =>
      cases k with
      | zero =>
        simpa [indexRows,List.ofFn_succ,Function.comp_def] using
          (show limitTag (a (ids 0))=l ↔ limitTag (b (ids 0))=l by rw [pure_tag_eq g])
      | succ k => simp [indexRows,List.ofFn_succ]
  induction d generalizing n with
  | zero => exact atomic g
  | succ d ih =>
    refine ⟨atomic g,?_,?_⟩
    · intro x
      obtain ⟨y,move⟩ := g.2.1 x
      exact ⟨y,ih move⟩
    · intro y
      obtain ⟨x,move⟩ := g.2.2 y
      exact ⟨x,ih move⟩

end MarkLimits


/-- Pull a game back through structure isomorphisms. For the ordinal
application the isomorphisms may be chosen separately for each
finite tuple (by placing the cut above its noncap parameters). -/
structure RowIso {X' : Type*} [LT X'] (R : List X → ℕ → Prop)
    (T : List X' → ℕ → Prop) where
  equiv : X ≃ X'
  order : ∀ a b, a < b ↔ equiv a < equiv b
  rows : ∀ xs l, R xs l ↔ T (xs.map equiv) l

theorem game_pullback {X' Y' : Type*} [LT X'] [LT Y']
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop}
    {T : List X' → ℕ → Prop} {V : List Y' → ℕ → Prop}
    (ix : RowIso R T) (iy : RowIso S V) {d n : ℕ}
    {a : Fin n → X} {b : Fin n → Y}
    (g : Game T V d (ix.equiv ∘ a) (iy.equiv ∘ b)) : Game R S d a b := by
  have pa {d n : ℕ} {a : Fin n → X} {b : Fin n → Y}
      (g : Game T V d (ix.equiv ∘ a) (iy.equiv ∘ b)) : Atomic R S a b := by
    refine ⟨?_,?_,?_⟩
    · intro i j
      simpa using g.atomic.1 i j
    · intro i j
      exact (ix.order ..).trans ((g.atomic.2.1 i j).trans (iy.order ..).symm)
    · intro k l ids
      rw [ix.rows,iy.rows,List.map_ofFn,List.map_ofFn]
      exact g.atomic.2.2 k l ids
  induction d generalizing n with
  | zero => exact pa g
  | succ d ih =>
    refine ⟨pa g,?_,?_⟩
    · intro x
      obtain ⟨y,move⟩ := g.2.1 (ix.equiv x)
      refine ⟨iy.equiv.symm y,ih ?_⟩
      simpa only [Fin.comp_snoc,Equiv.apply_symm_apply] using move
    · intro y
      obtain ⟨x,move⟩ := g.2.2 (iy.equiv y)
      refine ⟨ix.equiv.symm x,ih ?_⟩
      simpa only [Fin.comp_snoc,Equiv.apply_symm_apply] using move

/-- Pure order games on the tail, plus two spare moves, suffice
for all expanded moves with frozen prefix and cap parameters. -/
theorem fenced_sum_game_from_pure {I J U : Type*} [LT I] [LT J] [LT U]
    (permits : ℕ → U → Prop) (R : ℕ → List U → ℕ → Prop)
    {d n : ℕ} (a : Fin n → Cell (Fenced I) U (Fenced.tag limitTag) permits)
    (b : Fin n → Cell (Fenced J) U (Fenced.tag limitTag) permits)
    (tags : ∀ i, ((a i).idx=Fenced.lower ∧ (b i).idx=Fenced.lower) ∨
      ((a i).idx=Fenced.upper ∧ (b i).idx=Fenced.upper))
    (coords : ∀ i, (a i).pos=(b i).pos)
    (tail : Game (emptyRows I) (emptyRows J) (d+2) Fin.elim0 Fin.elim0) :
    Game (sumRows R) (sumRows R) d a b := by
  classical
  let sel (i : Fin n) : Fenced (Fin 0) := if (a i).idx=Fenced.lower then .lower else .upper
  have pa : Fenced.lift Fin.elim0 ∘ sel = Cell.idx ∘ a := by
    funext i
    rcases tags i with ⟨ha,_⟩ | ⟨ha,_⟩ <;> simp [sel,ha]
  have pb : Fenced.lift Fin.elim0 ∘ sel = Cell.idx ∘ b := by
    funext i
    rcases tags i with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [sel,ha,hb]
  have g := fence_game sel (tagged_of_pure tail)
  rw [pa,pb] at g
  exact sum_game R g coords

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TaggedSumGame

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TaggedSumGame.game_realize
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TaggedSumGame.elementaryOfGames

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TaggedSumGame.sum_game


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TaggedSumGame.fence_game


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TaggedSumGame.fenced_sum_realize


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TaggedSumGame.tagged_of_pure


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TaggedSumGame.game_pullback
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TaggedSumGame.fenced_sum_game_from_pure
