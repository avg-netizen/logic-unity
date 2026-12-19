import LogicUnity.CrossRepo.RealizeTapeRecognition

/-!
# Least top, colexicographic choice and pointwise minimality

We minimize over all finite charts of dyadic indices and all generated
row witnesses. No syntactic label is held fixed. Cofinality of the
dyadic points in the ambient order is unnecessary.
-/

namespace LogicUnity.CrossRepo.RealizeTapeMinimum

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppDyadicCritical AppMixedSuffix RealizeTapeRecognition RealizeAbstractTables OmegaLinedSeeds

def pool (P : Pat) (n : ℕ) : List (List ℕ) :=
  (List.sublistsLen (P.length+2) (List.range (n+1))).filter (check P)

variable {P : Pat} {xs ys : List ℕ} {n : ℕ}

theorem in_pool :
    xs ∈ pool P n ↔ Admitted P xs ∧ ∀ i ∈ xs, i ≤ n := by
  rw [pool,List.mem_filter,List.mem_sublistsLen,check_iff]
  constructor
  · exact fun h => ⟨h.2,fun i m => Nat.le_of_lt_succ (List.mem_range.mp (h.1.1.subset m))⟩
  · rintro ⟨a,m⟩
    have s : xs ⊆ List.range (n+1) := fun _ h => List.mem_range.mpr (Nat.lt_succ_of_le (m _ h))
    exact ⟨⟨List.sublist_of_subperm_of_pairwise (a.sorted.nodup.subperm s) a.sorted
      List.pairwise_lt_range,a.length⟩,a⟩

def last (xs : List ℕ) := xs.reverse.headD 0

theorem last_mem (a : Admitted P xs) : last xs ∈ xs := by
  have p : 0 < xs.reverse.length := by rw [List.length_reverse,a.length];omega
  rw [← List.mem_reverse]
  unfold last
  generalize xs.reverse = ys at p ⊢
  cases ys with
  | nil => contradiction
  | cons => simp

theorem le_last (a : Admitted P xs) {i : ℕ} (m : i ∈ xs) : i ≤ last xs := by
  have r := List.pairwise_reverse.mpr a.sorted
  rw [← List.mem_reverse] at m
  unfold last
  generalize xs.reverse = ys at r m ⊢
  cases ys with
  | nil => contradiction
  | cons y ys =>
    rcases List.mem_cons.mp m with rfl|h
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp r).1 _ h)

theorem last_le (a : Admitted P xs) (b : Admitted P ys) (e : xs.reverse ≤ ys.reverse) :
    last xs ≤ last ys := by
  have p : 0 < xs.reverse.length := by rw [List.length_reverse,a.length];omega
  have q : 0 < ys.reverse.length := by rw [List.length_reverse,b.length];omega
  unfold last
  generalize xs.reverse = l at p e ⊢
  generalize ys.reverse = r at q e ⊢
  cases l with
  | nil => contradiction
  | cons =>
    cases r with
    | nil => contradiction
    | cons =>
      rcases e.lt_or_eq with l|l
      · exact List.head_le_of_lt l
      · rw [l]

theorem pool_iff : xs ∈ pool P n ↔ Admitted P xs ∧ last xs ≤ n := by
  rw [in_pool]
  exact ⟨fun h => ⟨h.1,h.2 _ (last_mem h.1)⟩,
    fun h => ⟨h.1,fun _ m => (le_last h.1 m).trans h.2⟩⟩

def select (P : Pat) (n : ℕ) (e : pool P n ≠ []) := (pool P n).minOn List.reverse e

variable (e : pool P n ≠ [])

theorem selected : Admitted P (select P n e) ∧ last (select P n e) ≤ n :=
  pool_iff.mp List.minOn_mem

theorem global (b : Admitted P ys) : (select P n e).reverse ≤ ys.reverse := by
  rcases le_total (select P n e).reverse ys.reverse with k|k
  · exact k
  have h := selected e
  have m := (last_le b h.1 k).trans h.2
  exact List.apply_minOn_le_of_mem (f:=List.reverse) (pool_iff.mpr ⟨b,m⟩)

theorem unique (f : pool P n ≠ []) {m : ℕ} (g : pool P m ≠ []) :
    select P n f = select P m g :=
  List.reverse_injective (le_antisymm (global f (selected g).1) (global g (selected f).1))

theorem pointwise_lex (h : List.Forall₂ (· ≤ ·) xs ys) : xs ≤ ys := by
  induction h with
  | nil => exact le_rfl
  | cons d _ ih =>
    rcases d.lt_or_eq with l|rfl
    · exact le_of_lt (List.Lex.rel l)
    · exact List.cons_le_cons _ ih

theorem pointwise_minimal (b : Admitted P ys)
    (h : List.Forall₂ (· ≤ ·) ys (select P n e)) : ys = select P n e :=
  List.reverse_injective (le_antisymm (pointwise_lex (List.forall₂_reverse_iff.mpr h)) (global e b))

theorem least_top : IsLeast {k | ∃ xs, Admitted P xs ∧ last xs = k} (last (select P n e)) := by
  refine ⟨⟨_,(selected e).1,rfl⟩,?_⟩
  rintro _ ⟨ys,b,rfl⟩
  exact last_le (selected e).1 b (global e b)

variable (H : Leveled)

theorem exists_pool (h : Valid P) : pool P (cap H P) ≠ [] :=
  List.ne_nil_of_mem (in_pool.mpr ⟨initial_fits H h,in_cap H P⟩)

def minimum (P : Pat) (h : Valid P) := select P (cap H P) (exists_pool H h)

def solve (P : Pat) : Option (List ℕ × List LTerm) :=
  if h : patternSyntax P then
    let xs := minimum H P (valid_iff_syntax.mpr h)
    some (xs,output P xs)
  else none

theorem defined (P : Pat) : (solve H P).isSome = true ↔ Valid P := by
  rw [solve,valid_iff_syntax]
  split <;> simp_all

theorem specification {ws : List LTerm} (h : solve H P = some (xs,ws)) :
    Admitted P xs ∧ ws = output P xs ∧
      (∀ ys, Admitted P ys → xs.reverse ≤ ys.reverse) ∧
      (∀ ys, Admitted P ys → List.Forall₂ (· ≤ ·) ys xs → ys = xs) ∧
      IsLeast {k | ∃ ys, Admitted P ys ∧ last ys = k} (last xs) := by
  rw [solve] at h
  split at h
  · rename_i v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    let f := exists_pool H (valid_iff_syntax.mpr v)
    exact ⟨(selected f).1,rfl,fun _ => global f,fun _ => pointwise_minimal f,least_top f⟩
  · contradiction

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

theorem map_lex (h : xs ≤ ys) : xs.map (gamma E j) ≤ ys.map (gamma E j) := by
  rcases h.lt_or_eq with l|rfl
  · apply le_of_lt
    clear h
    change List.Lex (· < ·) xs ys at l
    induction l with
    | nil => exact .nil
    | cons _ ih => exact .cons ih
    | rel d => exact .rel (strict E j d)
  · exact le_rfl

theorem model {ws : List LTerm} (h : solve H P = some (xs,ws)) :
    Rows E (gamma E j ∘ RealizeTapeRecognition.read xs) P (ws.map (term E j)) ∧
    ∀ ys, Admitted P ys → (xs.map (gamma E j)).reverse ≤ (ys.map (gamma E j)).reverse := by
  obtain ⟨a,rfl,u,_⟩ := specification H h
  refine ⟨sound E j a,fun ys b => ?_⟩
  rw [← List.map_reverse,← List.map_reverse]
  exact map_lex E j (u ys b)

end LogicUnity.CrossRepo.RealizeTapeMinimum

#print axioms LogicUnity.CrossRepo.RealizeTapeMinimum.global
#print axioms LogicUnity.CrossRepo.RealizeTapeMinimum.pointwise_minimal
#print axioms LogicUnity.CrossRepo.RealizeTapeMinimum.unique
#print axioms LogicUnity.CrossRepo.RealizeTapeMinimum.specification
#print axioms LogicUnity.CrossRepo.RealizeTapeMinimum.model
