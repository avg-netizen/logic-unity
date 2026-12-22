import LogicUnity.CrossRepo.ImageCoreCrossingClosureCases

/-!
# Pulling reflection back through a change of right pins

Only a finite positive map is needed for each test. Neither a
single global endomorphism nor negative signs are required.
The stripping argument from ImageCoreCofinalLiftStripRoof is
used here before coinduction, with just the basic clauses.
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
variable {U V W : List Ω} {s t o : Ω}

theorem stripBasicRefl (h : Basic (BelowR Fact d) d (xs ++ [b] ++ [d]) l) (n : l ≤ xs.length) :
    Refl (BelowR Fact b) xs b l := by
  have pos := h.1.2.1
  have a (z) (i : z ∈ xs ++ [b]) := (List.pairwise_append.mp h.1.1).2.2 z i d
    (List.mem_singleton_self _)
  have bd := a b (List.mem_append_right _ (List.mem_singleton_self _))
  have pw := (List.pairwise_append.mp h.1.1).1
  have before (x) (i : x ∈ xs) :=
    (List.pairwise_append.mp pw).2.2 _ i b (List.mem_singleton_self _)
  have r := h.2.1
  rw [List.dropLast_concat] at r
  intro F s
  have lim (x) (i : x ∈ insert b F) : x < d :=
    (Finset.mem_insert.mp i).elim (fun e => e.trans_lt bd) (fun j => (s _ j).trans bd)
  obtain ⟨f,_,m,e,t,k⟩ := bounded_refl a r lim
  have i : b ∈ insert b F := Finset.mem_insert_self ..
  have sub := Finset.subset_insert b F
  have v : f b = xs[xs.length-l]'(by omega) :=
    t (xs.length-l) _ _ (by rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem _])
      (by rw [Nat.sub_add_cancel n,List.getElem?_append_right le_rfl,Nat.sub_self];rfl) i
  have w := v.trans_lt (before _ (List.getElem_mem _))
  refine ⟨f,fun _ j _ g => m _ (sub j) _ (sub g),?_,?_,?_⟩
  · intro x j u
    apply e _ (sub j)
    intro y q
    exact (List.mem_append.mp q).elim (u _) (fun z => (s _ j).trans_eq (List.mem_singleton.mp z).symm)
  · intro j x y u v o
    exact t j _ _ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp u).1,u])
      (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp v).1,v]) (sub o)
  intro ys q old o
  refine ⟨k _ _ old.1 (fun _ j => sub (o _ j)),?_⟩
  intro x j
  obtain ⟨y,t,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? j)
  exact (m _ (sub (o _ t)) _ i (s _ (o _ t))).trans w

theorem stripBasicEven (h : Basic (BelowR Fact d) d (xs ++ [b] ++ [d]) l)
    (n : (xs ++ [b]).length = 2*l) (w : 4 ≤ l) : Fact (xs ++ [b]) l := by
  have len := n
  rw [List.length_append,List.length_singleton] at len
  refine fact_of_basic (c:=b) List.getLast?_concat ?_
    (fun s => by have := s.1;omega)
  exact ⟨⟨(List.pairwise_append.mp h.1.1).1,h.1.2.1,by omega⟩,
    by rw [List.dropLast_concat]; exact stripBasicRefl h (by omega),by omega⟩

/-- Finite positive tests with prescribed values at the right pins. -/
def MatchAt (p d : Ω) (V : List Ω) (f : Ω → Ω) : Prop :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < d) →
    ∃ g, PosCopy p F g ∧ (∀ z ∈ F, g z < d) ∧ ∀ z ∈ V, z ∈ F → g z = f z

theorem MatchAt.reflect (m : MatchAt p d V f)
    (hp : U.head? = some p) (sz : V.length = U.length)
    (h : Fact (U ++ V.map f ++ [d]) U.length) :
    Refl (BelowR Fact d) (U ++ V) d U.length := by
  have pw := (List.pairwise_append.mp (fact_shape h).1).1
  have r := (fact_unfold (c:=d) List.getLast?_concat h).1.2.1
  rw [List.dropLast_concat] at r
  intro F low
  obtain ⟨g,w,v,t⟩ := m F low
  have sub (z) (i : z ∈ F) := Finset.mem_image_of_mem g i
  have lm (z) (i : z ∈ F.image g) : z < d := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact v y j
  obtain ⟨k,b,mono,fx,pin,pr⟩ := bounded_refl (before_last h) r lm
  refine ⟨k ∘ g,fun _ i _ j u => mono _ (sub _ i) _ (sub _ j) (w.1 _ i _ j u),?_,?_,?_⟩
  · intro z i a
    have ip := List.mem_of_head? hp
    have zp := a p (List.mem_append_left _ ip)
    have eq := w.2.1 z i zp
    refine (fx _ (sub _ i) ?_).trans eq
    intro y j
    rw [eq]
    rcases List.mem_append.mp j with s|s
    · exact a _ (List.mem_append_left _ s)
    · exact zp.trans ((List.pairwise_append.mp pw).2.2 _ ip _ s)
  · intro j x y u e o
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel] at e
    have len := (List.getElem?_eq_some_iff.mp e).1
    rw [List.getElem?_append_left (by omega)] at u
    exact pin j x (g y) (by rw [List.getElem?_append_left (by omega),u])
      (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel,List.getElem?_map,
        e,Option.map_some,t y (List.mem_of_getElem? e) o]) (sub y o)
  intro ys n old onF
  refine ⟨?_,?_⟩
  · rw [←List.map_map]
    refine pr _ _ (w.2.2 ys n onF old.1) ?_
    intro z j
    obtain ⟨u,i,rfl⟩ := List.mem_map.mp j
    exact sub _ (onF _ i)
  intro z e
  obtain ⟨u,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  exact b _ (sub _ (onF _ i))


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stripBasicEven
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.MatchAt.reflect
