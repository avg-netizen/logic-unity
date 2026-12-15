import LogicUnity.CrossRepo.ReflectionTaggedSumGame

/-! Finite pure-order game types. Elementary equivalence suffices
for arbitrary finite games in this fixed finite reduct, even
though the expanded row language has unbounded arities. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureGameTypes

open FirstOrder FirstOrder.Language DiagramLanguage TaggedSumGame

abbrev AtomicType (n : ℕ) := Fin n → Fin n → Bool × Bool

def Colour : ℕ → ℕ → Type
  | 0,n => AtomicType n
  | d+1,n => AtomicType n × Finset (Colour d (n+1))

@[implicit_reducible] noncomputable def colourFinite : ∀ d n, Fintype (Colour d n)
  | 0,n => inferInstanceAs (Fintype (AtomicType n))
  | d+1,n => by
    letI := colourFinite d (n+1)
    exact inferInstanceAs (Fintype (AtomicType n × Finset (Colour d (n+1))))

noncomputable def atomicType {X : Type*} [LT X] {n : ℕ} (a : Fin n → X) : AtomicType n := by
  classical
  exact fun i j => (decide (a i=a j),decide (a i<a j))

noncomputable def colour {X : Type*} [LT X] : ∀ (d : ℕ) {n}, (Fin n → X) → Colour d n
  | 0,_,a => atomicType a
  | d+1,n,a => by
    classical
    letI := colourFinite d (n+1)
    exact (atomicType a, Finset.univ.filter (fun t => ∃ x, colour d (Fin.snoc a x)=t))

private theorem colour_succ_class {X : Type*} [LT X] {d n : ℕ} (a : Fin n → X)
    (t : Colour d (n+1)) :
    t ∈ (colour (d+1) a : AtomicType n × Finset (Colour d (n+1))).2 ↔
      ∃ x, colour d (Fin.snoc a x)=t := by
  classical
  simp [colour]

private theorem atomic_of_type {X Y : Type*} [LT X] [LT Y] {n : ℕ}
    {a : Fin n → X} {b : Fin n → Y} (h : atomicType a=atomicType b) :
    Atomic (emptyRows X) (emptyRows Y) a b := by
  classical
  refine ⟨?_,?_,fun _ _ _ => Iff.rfl⟩
  · intro i j
    have e := congrArg (fun f : AtomicType n => (f i j).1) h
    simpa [atomicType] using e
  · intro i j
    have e := congrArg (fun f : AtomicType n => (f i j).2) h
    simpa [atomicType] using e

theorem game_of_colour {X Y : Type*} [LT X] [LT Y] {d n : ℕ}
    {a : Fin n → X} {b : Fin n → Y} (h : colour d a=colour d b) :
    Game (emptyRows X) (emptyRows Y) d a b := by
  induction d generalizing n with
  | zero => exact atomic_of_type h
  | succ d ih =>
    have he : (colour (d+1) a : AtomicType n × Finset (Colour d (n+1))).2 =
        (colour (d+1) b : AtomicType n × Finset (Colour d (n+1))).2 := congrArg Prod.snd h
    refine ⟨atomic_of_type (congrArg Prod.fst h),?_,?_⟩
    · intro x
      have ex := (colour_succ_class (d:=d) a _).mpr ⟨x,rfl⟩
      rw [he] at ex
      obtain ⟨y,hy⟩ := (colour_succ_class (d:=d) b _).mp ex
      exact ⟨y,ih hy.symm⟩
    · intro y
      have ex := (colour_succ_class (d:=d) b _).mpr ⟨y,rfl⟩
      rw [←he] at ex
      obtain ⟨x,hx⟩ := (colour_succ_class (d:=d) a _).mp ex
      exact ⟨x,ih hx⟩

abbrev BF (n : ℕ) := language.BoundedFormula Empty n

def eqAtom {n : ℕ} (i j : Fin n) : BF n :=
  .equal (.var (.inr i)) (.var (.inr j))

def ltAtom {n : ℕ} (i j : Fin n) : BF n :=
  .rel Symbol.lt ![.var (.inr i),.var (.inr j)]

def sign {n : ℕ} (truth : Bool) (φ : BF n) : BF n :=
  if truth then φ else φ.not

theorem sign_realize {X : Type*} [LT X] {n : ℕ}
    (value : Bool) (φ : BF n) (a : Fin n → X) :
    letI := structureOf (emptyRows X)
    (sign value φ).Realize Empty.elim a ↔ (φ.Realize Empty.elim a ↔ value=true) := by
  letI := structureOf (emptyRows X)
  cases value <;> simp [sign]

/-- All atoms at a finite tuple, expressed as a finite conjunction. -/
def atomicFormula {n : ℕ} (c : AtomicType n) : BF n :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j =>
    sign (c i j).1 (eqAtom i j) ⊓ sign (c i j).2 (ltAtom i j)).foldr (· ⊓ ·) ⊤

theorem atomicFormula_realize {X : Type*} [LT X] {n : ℕ}
    (t : AtomicType n) (a : Fin n → X) :
    letI := structureOf (emptyRows X)
    (atomicFormula t).Realize Empty.elim a ↔ atomicType a=t := by
  classical
  letI := structureOf (emptyRows X)
  rw [atomicFormula,BoundedFormula.realize_foldr_inf]
  constructor
  · intro h
    funext i j
    have sign' := h _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
      List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩)
    rw [BoundedFormula.realize_inf,sign_realize,sign_realize] at sign'
    apply Prod.ext
    · have e : a i=a j ↔ (t i j).1=true := sign'.1
      cases hb : (t i j).1 <;> simpa [atomicType,hb] using e
    · have e : a i<a j ↔ (t i j).2=true := sign'.2
      cases hb : (t i j).2 <;> simpa [atomicType,hb] using e
  · intro h φ hf
    obtain ⟨i,_,j,_,rfl⟩ := by simpa only [List.mem_flatMap,List.mem_map] using hf
    rw [BoundedFormula.realize_inf,sign_realize,sign_realize]
    rw [←h]
    change (a i=a j ↔ _) ∧ (a i<a j ↔ _)
    simp [atomicType]

/-- State which one-point extension types occur, and which do not.
There are only finitely many candidate types, regardless of the
size of the underlying order. -/
noncomputable def colourFormula : ∀ {d n}, Colour d n → BF n
  | 0,_,c => atomicFormula c
  | d+1,n,c => by
    classical
    letI := colourFinite d (n+1)
    let p : AtomicType n × Finset (Colour d (n+1)) := c
    exact atomicFormula p.1 ⊓
      (Finset.univ.toList.map fun t => sign (decide (t ∈ p.2))
        ((colourFormula t).ex)).foldr (· ⊓ ·) ⊤

theorem colourFormula_realize {X : Type*} [LT X] {d n : ℕ}
    (t : Colour d n) (a : Fin n → X) :
    letI := structureOf (emptyRows X)
    (colourFormula t).Realize Empty.elim a ↔ colour d a=t := by
  classical
  letI := structureOf (emptyRows X)
  induction d generalizing n with
  | zero => exact atomicFormula_realize t a
  | succ d ih =>
    rw [colourFormula,BoundedFormula.realize_inf,atomicFormula_realize,BoundedFormula.realize_foldr_inf]
    have aux (u : Colour d (n+1)) :
        ((colourFormula u).ex).Realize Empty.elim a ↔
        u ∈ (colour (d+1) a : AtomicType n × Finset (Colour d (n+1))).2 := by
      rw [BoundedFormula.realize_ex,colour_succ_class]
      exact exists_congr (fun x => ih u (Fin.snoc a x))
    constructor
    · rintro ⟨e,hs⟩
      apply Prod.ext e
      apply Finset.ext
      intro u
      have yes := hs _ (List.mem_map.mpr ⟨u,by simp,rfl⟩)
      simpa only [sign_realize,aux,decide_eq_true_eq] using yes
    · intro h
      refine ⟨congrArg Prod.fst h,?_⟩
      intro φ hφ
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hφ
      rw [sign_realize,aux,h,decide_eq_true_eq]

/-- Elementary equivalence of the pure order reduct supplies every
finite game needed by the tagged-sum lifting theorem. -/
theorem game_of_equivalent_orders {X Y : Type*} [LT X] [LT Y]
    (equiv : ∀ (φ : language.Sentence),
      @BoundedFormula.Realize language X (structureOf (emptyRows X)) Empty 0 φ Empty.elim Fin.elim0 ↔
      @BoundedFormula.Realize language Y (structureOf (emptyRows Y)) Empty 0 φ Empty.elim Fin.elim0)
    (d : ℕ) : Game (emptyRows X) (emptyRows Y) d Fin.elim0 Fin.elim0 := by
  let t : Colour d 0 := colour d (Fin.elim0 : Fin 0 → X)
  have a := (colourFormula_realize t (Fin.elim0 : Fin 0 → X)).mpr rfl
  have b := (equiv _).mp a
  exact game_of_colour ((colourFormula_realize t (Fin.elim0 : Fin 0 → Y)).mp b).symm


/-- A local presentation of two masked diagrams as the paper's
fixed-prefix / indexed tail / fixed-cap sums. The presentation is
allowed to depend on the chosen finite parameter list. -/
structure LocalFencedChart {X Y : Type*} [LT X] [LT Y]
    (R : List X → ℕ → Prop) (S : List Y → ℕ → Prop)
    {n : ℕ} (a : Fin n → X) (b : Fin n → Y) where
  I : Type u
  J : Type u
  U : Type u
  orderI : LT I
  orderJ : LT J
  orderU : LT U
  allowed : ℕ → U → Prop
  data : ℕ → List U → ℕ → Prop
  source : letI := orderI; letI := orderU;
    RowIso R (sumRows (I:=Fenced I) (tag:=Fenced.tag limitTag) (permits:=allowed) data)
  target : letI := orderJ; letI := orderU;
    RowIso S (sumRows (I:=Fenced J) (tag:=Fenced.tag limitTag) (permits:=allowed) data)
  pins : letI := orderI; letI := orderJ; letI := orderU;
    ∀ i, (((source.equiv (a i)).idx=Fenced.lower) ∧
      ((target.equiv (b i)).idx=Fenced.lower)) ∨
      (((source.equiv (a i)).idx=Fenced.upper) ∧
      ((target.equiv (b i)).idx=Fenced.upper))
  same : letI := orderI; letI := orderJ; letI := orderU;
    ∀ i, (source.equiv (a i)).pos=(target.equiv (b i)).pos
  pure_equiv : letI := orderI; letI := orderJ;
    ∀ φ : language.Sentence,
      @BoundedFormula.Realize language I (structureOf (emptyRows I)) Empty 0 φ Empty.elim Fin.elim0 ↔
      @BoundedFormula.Realize language J (structureOf (emptyRows J)) Empty 0 φ Empty.elim Fin.elim0

theorem LocalFencedChart.game {X Y : Type*} [LT X] [LT Y]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop}
    {d n : ℕ} {a : Fin n → X} {b : Fin n → Y}
    (chart : LocalFencedChart R S a b) : Game R S d a b := by
  letI := chart.orderI
  letI := chart.orderJ
  letI := chart.orderU
  apply game_pullback chart.source chart.target
  exact fenced_sum_game_from_pure chart.allowed chart.data _ _ chart.pins chart.same
    (game_of_equivalent_orders chart.pure_equiv (d+2))

/-- Final model-theoretic adapter: one local chart per finite
parameter tuple is enough to prove that the proposed map is
elementary. Neither one global splitting cut nor an ordinal
isomorphism of the two moving tails is required. -/
noncomputable def elementary_of_local_charts {X Y : Type*} [LT X] [LT Y]
    (R : List X → ℕ → Prop) (S : List Y → ℕ → Prop) (f : X → Y)
    (chart : ∀ (n : ℕ) (a : Fin n → X), Nonempty (LocalFencedChart R S a (f ∘ a))) :
    @ElementaryEmbedding language X Y (structureOf R) (structureOf S) :=
  elementaryOfGames R S f (fun d n a => (Classical.choice (chart n a)).game (d:=d))

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureGameTypes

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureGameTypes.game_of_colour
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureGameTypes.colourFormula_realize
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureGameTypes.game_of_equivalent_orders

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PureGameTypes.elementary_of_local_charts
