import LogicUnity.CrossRepo.ReflectionDoubleLimitFold

/-! Finiteness of game types in the full row language when rows are
determined by order and the ternary step-two reduct. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TripleGameTypes

open TaggedSumGame
open AllFiniteScales FiniteScaleGeometry

def Determined {X : Type*} [LT X] (R : List X → ℕ → Prop) : Prop :=
  ∀ k l (a : Fin k → X), R (List.ofFn a) l ↔
    (∀ i j, i<j → a i<a j) ∧ k=l+1 ∧ 2≤l ∧
      ∀ i j t : Fin k, i.val=0 → j.val=1 → t.val=l → R [a i,a j,a t] 2

abbrev AtomicType (n : ℕ) := (Fin n → Fin n → Bool × Bool) ×
  (Fin n → Fin n → Fin n → Bool)

def Colour : ℕ → ℕ → Type
  | 0,n => AtomicType n
  | d+1,n => AtomicType n × Finset (Colour d (n+1))

@[implicit_reducible] noncomputable def colourFinite : ∀ d n, Fintype (Colour d n)
  | 0,n => inferInstanceAs (Fintype (AtomicType n))
  | d+1,n => by
    letI := colourFinite d (n+1)
    exact inferInstanceAs (Fintype (AtomicType n × Finset (Colour d (n+1))))

noncomputable def atomicType {X : Type*} [LT X] (R : List X → ℕ → Prop)
    {n : ℕ} (a : Fin n → X) : AtomicType n := by
  classical
  exact (fun i j => (decide (a i=a j),decide (a i<a j)),
    fun i j k => decide (R [a i,a j,a k] 2))

noncomputable def colour {X : Type*} [LT X] (R : List X → ℕ → Prop) :
    ∀ (d : ℕ) {n}, (Fin n → X) → Colour d n
  | 0,_,a => atomicType R a
  | d+1,n,a => by
    classical
    letI := colourFinite d (n+1)
    exact (atomicType R a, Finset.univ.filter (fun t => ∃ x, colour R d (Fin.snoc a x)=t))

private theorem colour_succ_class {X : Type*} [LT X] (R : List X → ℕ → Prop)
    {d n : ℕ} (a : Fin n → X) (t : Colour d (n+1)) :
    t ∈ (colour R (d+1) a : AtomicType n × Finset (Colour d (n+1))).2 ↔
      ∃ x, colour R d (Fin.snoc a x)=t := by
  classical
  simp [colour]

private theorem atomic_of_type {X Y : Type*} [LT X] [LT Y]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop}
    (hr : Determined R) (hs : Determined S) {n : ℕ}
    {a : Fin n → X} {b : Fin n → Y} (h : atomicType R a=atomicType S b) :
    Atomic R S a b := by
  classical
  have eq (i j : Fin n) : a i=a j ↔ b i=b j := by
    have e := congrArg (fun f : AtomicType n => (f.1 i j).1) h
    simpa [atomicType] using e
  have lt (i j : Fin n) : a i<a j ↔ b i<b j := by
    have e := congrArg (fun f : AtomicType n => (f.1 i j).2) h
    simpa [atomicType] using e
  have tr (i j k : Fin n) : R [a i,a j,a k] 2 ↔ S [b i,b j,b k] 2 := by
    have e := congrArg (fun f : AtomicType n => f.2 i j k) h
    simpa [atomicType] using e
  refine ⟨eq,lt,?_⟩
  intro k l ids
  rw [hr,hs]
  refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  · exact ⟨fun hab i j p => (lt _ _).mp (hab i j p),fun hab i j p => (lt _ _).mpr (hab i j p)⟩
  · exact ⟨fun hab i j t hi hj ht => (tr _ _ _).mp (hab i j t hi hj ht),
      fun hab i j t hi hj ht => (tr _ _ _).mpr (hab i j t hi hj ht)⟩

theorem game_of_colour {X Y : Type*} [LT X] [LT Y]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop}
    (hr : Determined R) (hs : Determined S) {d n : ℕ}
    {a : Fin n → X} {b : Fin n → Y} (h : colour R d a=colour S d b) :
    Game R S d a b := by
  induction d generalizing n with
  | zero => exact atomic_of_type hr hs h
  | succ d ih =>
    have he : (colour R (d+1) a : AtomicType n × Finset (Colour d (n+1))).2 =
        (colour S (d+1) b : AtomicType n × Finset (Colour d (n+1))).2 := congrArg Prod.snd h
    refine ⟨atomic_of_type hr hs (congrArg Prod.fst h),?_,?_⟩
    · intro x
      have ex := (colour_succ_class R (d:=d) a _).mpr ⟨x,rfl⟩
      rw [he] at ex
      obtain ⟨y,hy⟩ := (colour_succ_class S (d:=d) b _).mp ex
      exact ⟨y,ih hy.symm⟩
    · intro y
      have ex := (colour_succ_class S (d:=d) b _).mpr ⟨y,rfl⟩
      rw [←he] at ex
      obtain ⟨x,hx⟩ := (colour_succ_class R (d:=d) a _).mp ex
      exact ⟨x,ih hx⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TripleGameTypes

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TripleGameTypes.game_of_colour
