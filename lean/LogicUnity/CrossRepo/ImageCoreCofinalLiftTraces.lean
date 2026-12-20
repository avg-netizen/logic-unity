import LogicUnity.CrossRepo.ImageCoreCofinalLiftActiveRoofs

/-!
# The finite terminal conditions seen from a reached interval

Consider a reflection test on a finite set H above a stopped d. Let A
consist of those arguments sent strictly below d. For the other
arguments all that matters about A is which positive rows on A have
to survive, and which rows on A need a terminal extension to d.

For one fixed H there is a single finite parameter set below d that
simultaneously decides these requirements for every possible A.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

/-- A crossing with both proper entries in A. -/
def Through (H A : Finset Ω) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ H, z ∉ A ∧ Fact [x,y,z] 1

/-- A lower realization must respect all tests on F, all positive
facts internal to A and all extensions with a single last point outside A. -/
structure Trace (d : Ω) (H A F : Finset Ω) (f : Ω → Ω) : Prop where
  strict : ∀ x ∈ A, ∀ y ∈ A, x < y → f x < f y
  low : ∀ x ∈ A, f x < d
  high : ∀ x ∈ A, ∀ y ∈ F, y < f x
  test : ∀ x ∈ A, Tests F d (f x)
  positive : ∀ xs l, (∀ x ∈ xs, x ∈ A) → Fact xs l → Fact (xs.map f) l
  endrow : ∀ xs l, (∀ x ∈ xs, x ∈ A) → ∀ z ∈ H, z ∉ A →
    Fact (xs ++ [z]) l → Fact (xs.map f ++ [d]) l

def Echo (d : Ω) (H A : Finset Ω) : Prop :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < d) → ∃ f, Trace d H A F f

/-- Only nontrivial terminal demands need comparison. The other
demands are discharged directly by local positive copying. -/
def TraceLe (d e : Ω) : Prop :=
  ∀ H A : Finset Ω, A ⊆ H → Through H A → Echo d H A → Echo e H A

theorem TraceLe.refl (d : Ω) : TraceLe d d := fun _ _ _ _ h => h

theorem TraceLe.trans (h : TraceLe d e) (j : TraceLe e p) : TraceLe d p :=
  fun H A s t b => j H A s t (h H A s t b)

theorem Echo.contact (t : Echo d H A) (u : Through H A) : Contact d := by
  obtain ⟨x,i,y,j,z,v,w,b⟩ := u
  intro F low
  obtain ⟨f,l⟩ := t F low
  exact ⟨_,_,l.endrow [x,y] 1 (by simp [i,j]) z v w b,l.high _ i,
    fun _ _ q => ⟨l.test _ i _ _ q,l.test _ j _ _ q⟩⟩

theorem traceLe_of_no_contact (h : ¬ Contact d) : TraceLe d e :=
  fun _ _ _ u t => (h (t.contact u)).elim

theorem Trace.restrict (t : Trace d H A F f) (s : G ⊆ F) : Trace d H A G f := by
  refine ⟨t.strict,t.low,fun _ i _ j => t.high _ i _ (s j),?_,t.positive,t.endrow⟩
  exact fun _ i xs l h => ⟨h.1,(t.test _ i xs l ⟨fun _ a => s (h.1 _ a),h.2⟩).2⟩

theorem trace_guard (d : Ω) (H : Finset Ω) :
    ∃ L : Finset Ω, (∀ x ∈ L, x < d) ∧
      ∀ A ⊆ H, ∀ f, Trace d H A L f → Echo d H A := by
  classical
  have separate (A : Finset Ω) :
      ∃ F : Finset Ω, (∀ x ∈ F, x < d) ∧ ∀ f, Trace d H A F f → Echo d H A := by
    by_cases v : Echo d H A
    · exact ⟨∅,by simp,fun _ _ => v⟩
    unfold Echo at v
    push Not at v
    obtain ⟨F,t,u⟩ := v
    exact ⟨F,t,fun _ j => (u _ j).elim⟩
  choose W w using separate
  refine ⟨H.powerset.biUnion W,?_,?_⟩
  · intro x i
    obtain ⟨A,_,j⟩ := Finset.mem_biUnion.mp i
    exact (w A).1 x j
  exact fun A s f t => (w A).2 f (t.restrict (fun _ j =>
    Finset.mem_biUnion.mpr ⟨A,Finset.mem_powerset.mpr s,j⟩))

theorem through_of_long (sub : ∀ x ∈ xs, x ∈ A) (i : z ∈ H) (j : z ∉ A)
    (v : Fact (xs ++ [z]) l) (n : l+2 ≤ (xs ++ [z]).length) : Through H A := by
  have len : l < xs.length := by simp only [List.length_append,List.length_singleton] at n;omega
  have t := pivot_triple v n (c:=z) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left len] at t
  exact ⟨_,sub _ (List.getElem_mem _),_,sub _ (List.getElem_mem _),z,i,j,t⟩

theorem trace_of_no_through (v : ¬Through H A) (l : ∀ x ∈ A, f x < d)
    (m : ∀ x ∈ A, ∀ y ∈ A, x < y → f x < f y)
    (sub : ∀ x ∈ xs, x ∈ A) (i : z ∈ H) (j : z ∉ A)
    (u : Fact (xs ++ [z]) n) : Fact (xs.map f ++ [d]) n := by
  have len : (xs ++ [z]).length < n+2 := lt_of_not_ge
    (fun w => v (through_of_long sub i j u w))
  have sh := fact_shape u
  apply (fact_iff_shape_of_len_lt (by simpa using len)).mpr
  refine ⟨List.pairwise_append.mpr ⟨?_,by simp,?_⟩,by simpa using sh.2⟩
  · exact List.pairwise_map.mpr ((List.pairwise_append.mp sh.1).1.imp_of_mem
      (fun a b => m _ (sub _ a) _ (sub _ b)))
  intro y p t q
  obtain ⟨a,b,rfl⟩ := List.mem_map.mp p
  rw [List.mem_singleton.mp q]
  exact l _ (sub _ b)

theorem echo_of_no_through (s : Stopped d) (reach : Reach d c)
    (v : ¬Through H A) (high : ∀ x ∈ A, d ≤ h x ∧ h x < c)
    (mono : ∀ x ∈ A, ∀ y ∈ A, x < y → h x < h y)
    (positive : ∀ xs l, (∀ x ∈ xs, x ∈ A) → Fact xs l → Fact (xs.map h) l) :
    Echo d H A := by
  intro F low
  have sf : F ⊆ F ∪ A.image h := Finset.subset_union_left
  have sa (x) (i : x ∈ A) : h x ∈ F ∪ A.image h :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ i)
  have lim (x) (i : x ∈ F ∪ A.image h) : x < c := by
    rcases Finset.mem_union.mp i with j|j
    · exact (low _ j).trans_le reach.1
    obtain ⟨a,b,rfl⟩ := Finset.mem_image.mp j
    exact (high _ b).2
  obtain ⟨f,t,l⟩ := reach.2 _ lim
  have strict (x) (i : x ∈ A) (y) (j : y ∈ A) (u : x < y) : (f ∘ h) x < (f ∘ h) y :=
    t.1 _ (sa _ i) _ (sa _ j) (mono _ i _ j u)
  have lo (x) (i : x ∈ A) : (f ∘ h) x < d := l _ (sa _ i)
  refine ⟨_,strict,lo,?_,?_,?_,fun _ _ sub _ i j u => trace_of_no_through v lo strict sub i j u⟩
  · intro x i y j
    exact (t.2.1 _ (sf j) (low _ j)).symm.trans_lt
      (t.1 _ (sf j) _ (sa _ i) ((low _ j).trans_le (high _ i).1))
  · intro x i
    have k : Tests F d (h x) := by
      unfold Tests
      rw [low_type s low reach (high _ i).1 (high _ i).2.le]
      exact fun _ _ => id
    exact k.transfer t sf low (sa _ i)
  intro xs n sub u
  rw [← List.map_map]
  apply t.2.2 _ _ _ (positive _ _ sub u)
  intro y j
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp j
  exact sa _ (sub _ i)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.traceLe_of_no_contact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.trace_guard
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.echo_of_no_through

