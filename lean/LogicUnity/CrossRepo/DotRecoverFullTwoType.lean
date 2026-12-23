import LogicUnity.CrossRepo.DotRecoverFullGapMove
import LogicUnity.CrossRepo.DotRecoverFullCutBoundary
import Mathlib.Data.Fintype.Basic

namespace LogicUnity.CrossRepo.DotRecoverFullTwoType
open Function
open DotRecoverFullGapMove DotRecoverFullCutBoundary

variable {n m : ℕ}

/-- Comparison between two ordered tuple types, with specified
primary priority positions and equivariance under any increasing
rational reindexing. No assumption about cross-type order. -/
structure Cross (n m : ℕ) where
  p : Fin n
  q : Fin m
  rel : (Fin n → ℚ) → (Fin m → ℚ) → Prop
  left : ∀ {a a' b},StrictMono a → StrictMono a' → StrictMono b → a p < a' p → rel a' b → rel a b
  right : ∀ {a b b'},StrictMono a → StrictMono b → StrictMono b' → b q < b' q → rel a b → rel a b'
  equiv : ∀ {a b} (f : ℚ → ℚ),StrictMono a → StrictMono b → StrictMono f → (rel a b↔rel (f∘a) (f∘b))

namespace Cross
variable (G : Cross n m)

def fiber (b : Fin m → ℚ) (r : ℚ) : Prop :=
  ∀ a : Fin n → ℚ,StrictMono a → a G.p=r → G.rel a b

def anchors (b : Fin m → ℚ) : Finset ℚ := Finset.univ.image b

theorem tuple_at (p : Fin n) (r : ℚ) : ∃ a : Fin n → ℚ,StrictMono a ∧ a p=r := by
  let a (i : Fin n) := r+(i.val:ℚ)-p.val
  refine ⟨a,?_,?_⟩
  · intro i j H
    dsimp [a]
    have K : (i.val:ℚ) < j.val := by exact_mod_cast H
    linarith
  · dsimp [a];ring

theorem fiber_down {b : Fin m → ℚ} (B : StrictMono b) {r s : ℚ}
    (L : r≤s) (H : G.fiber b s) : G.fiber b r := by
  rcases L.eq_or_lt with rfl|L
  · exact H
  · intro a A E
    obtain ⟨a',A',E'⟩ := tuple_at G.p s
    exact G.left A A' B (by rw [E,E'];exact L) (H a' A' E')

theorem fiber_gap {b : Fin m → ℚ} (B : StrictMono b) {r s : ℚ}
    (H : ∀ x∈anchors b,x < min r s ∨ max r s < x) :
    G.fiber b r↔G.fiber b s := by
  constructor
  · intro R a A S
    obtain ⟨f,F,V,Fix⟩ := gap_move (anchors b) s r
      (by intro x X;rw [min_comm,max_comm];exact H x X)
    have E : f∘b=b := funext fun j=>Fix (b j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    apply (G.equiv f A B F).mpr
    rw [E]
    exact R (f∘a) (F.comp A) (by change f (a G.p)=r;rw [S,V])
  · intro R a A S
    obtain ⟨f,F,V,Fix⟩ := gap_move (anchors b) r s H
    have E : f∘b=b := funext fun j=>Fix (b j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    apply (G.equiv f A B F).mpr
    rw [E]
    exact R (f∘a) (F.comp A) (by change f (a G.p)=s;rw [S,V])

/-- If a fixed B tuple has both an A predecessor and an A successor,
its A-primary cut is at one of B's own coordinate values. -/
theorem fixed_boundary {b : Fin m → ℚ} (B : StrictMono b)
    (Low : ∃ a,StrictMono a ∧ G.rel a b) (High : ∃ a,StrictMono a ∧ ¬G.rel a b) :
    ∃ j : Fin m, ∀ a : Fin n → ℚ,StrictMono a →
      (a G.p < b j → G.rel a b) ∧ (b j < a G.p → ¬G.rel a b) := by
  obtain ⟨a,A,L⟩ := Low
  obtain ⟨a',A',R⟩ := High
  have S : ∃ r,G.fiber b r := by
    refine ⟨a G.p-1,fun x X Eq=>?_⟩
    exact G.left X A B (by rw [Eq];linarith) L
  have T : ∃ r,¬G.fiber b r := ⟨a' G.p,fun H=>R (H a' A' rfl)⟩
  obtain ⟨c,C,Down,Up⟩ := boundary (anchors b) (fun _ _ L=>G.fiber_down B L)
    (fun _ _ H=>G.fiber_gap B H) S T
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp C
  refine ⟨j,fun x X=>⟨fun H=>Down _ H x X rfl,?_⟩⟩
  intro H E
  have P : G.fiber b ((b j+x G.p)/2) := by
    intro y Y Eq
    exact G.left Y X B (by rw [Eq];linarith) E
  exact (Up _ (by linarith)) P

private theorem forall2_map_eq {l r : List ℚ} {f : ℚ → ℚ}
    (H : List.Forall₂ (fun x y=>f x=y) l r) : l.map f=r := by
  induction H with
  | nil => rfl
  | cons h _ IH => simp [h,IH]

/-- Transport any increasing finite rational tuple exactly to another
one by an increasing surjection. -/
theorem tuple_reindex {b b' : Fin m → ℚ} (B : StrictMono b) (B' : StrictMono b') :
    ∃ f : ℚ → ℚ,StrictMono f ∧ Function.Surjective f ∧ f∘b=b' := by
  have L : List.Pairwise (·<·) ((List.finRange m).map b) := by
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j I J H
    apply B
    simpa using H
  have R : List.Pairwise (·<·) ((List.finRange m).map b') := by
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j I J H
    apply B'
    simpa using H
  obtain ⟨f,F,S,Maps⟩ := finite_reindex L R (by simp)
  have E := forall2_map_eq Maps
  refine ⟨f,F,S,?_⟩
  funext j
  have T := congrArg (fun l : List ℚ=>l[j.val]?) E
  rw [List.getElem?_eq_getElem (by simpa using j.prop),
    List.getElem?_eq_getElem (by simpa using j.prop)] at T
  simp only [List.getElem_map,List.getElem_finRange,Function.comp_apply] at T
  change some (f (b j))=some (b' j) at T
  exact Option.some.inj T

theorem preimage_tuple {a : Fin n → ℚ} (A : StrictMono a)
    {f : ℚ → ℚ} (F : StrictMono f) (S : Function.Surjective f) :
    ∃ x : Fin n → ℚ,StrictMono x∧f∘x=a := by
  choose x E using fun i=>S (a i)
  exact ⟨x,fun i j L=>F.lt_iff_lt.mp (by rw [E i,E j];exact A L),funext E⟩

/-- The cut index found for one tuple is the SAME index for
every B tuple, because the whole comparison is equivariant. -/
theorem boundary_uniform {b : Fin m → ℚ} (B : StrictMono b) {j : Fin m}
    (H : ∀ a : Fin n → ℚ,StrictMono a →
      (a G.p < b j → G.rel a b) ∧ (b j < a G.p → ¬G.rel a b)) :
    ∀ b' : Fin m → ℚ,StrictMono b' → ∀ a' : Fin n → ℚ,StrictMono a' →
      (a' G.p < b' j → G.rel a' b') ∧ (b' j < a' G.p → ¬G.rel a' b') := by
  intro b' B' a' A'
  obtain ⟨f,F,S,E⟩ := tuple_reindex B B'
  obtain ⟨a,A,T⟩ := preimage_tuple A' F S
  have Comp := G.equiv f A B F
  rw [T,E] at Comp
  have N := congrFun T G.p
  have M := congrFun E j
  constructor
  · intro L
    apply Comp.mp
    apply (H a A).1
    exact F.lt_iff_lt.mp (by change f (a G.p) < f (b j);rw [show f (a G.p)=a' G.p from N,show f (b j)=b' j from M];exact L)
  · intro L X
    apply (H a A).2 _ (Comp.mpr X)
    exact F.lt_iff_lt.mp (by change f (b j) < f (a G.p);rw [show f (a G.p)=a' G.p from N,show f (b j)=b' j from M];exact L)

/-- If the cross-type cut is not a constant block relation, it
must track B's PRIMARY coordinate, not any lower-priority one.
Otherwise two B tuples with increasing primary and decreasing
cut coordinate violate mixed transitivity. -/
theorem boundary_primary {j : Fin m}
    (H : ∀ b : Fin m → ℚ,StrictMono b → ∀ a : Fin n → ℚ,StrictMono a →
      (a G.p < b j → G.rel a b) ∧ (b j < a G.p → ¬G.rel a b)) : j=G.q := by
  by_contra N
  let b (i : Fin m) := 3*(i.val:ℚ)+(if i=j then 1 else 0)
  let b' (i : Fin m) := 3*(i.val:ℚ)+(if i=G.q then 1 else 0)
  have B : StrictMono b := by
    intro i k K
    have T : (i.val:ℚ)+1≤k.val := by exact_mod_cast Nat.succ_le_of_lt K
    unfold b;split <;> split <;> linarith
  have B' : StrictMono b' := by
    intro i k K
    have T : (i.val:ℚ)+1≤k.val := by exact_mod_cast Nat.succ_le_of_lt K
    unfold b';split <;> split <;> linarith
  have L : b G.q < b' G.q := by simp [b,b',Ne.symm N]
  have R : b' j < b j := by simp [b,b',N]
  obtain ⟨a,A,E⟩ := tuple_at G.p ((b j+b' j)/2)
  have Rel := (H b B a A).1 (by rw [E];linarith)
  have Not := (H b' B' a A).2 (by rw [E];linarith)
  exact Not (G.right A B B' L Rel)

/-- The two-type cross comparison is either a fixed block order,
or the comparison of the primary coordinates whenever these
coordinates are unequal. The equal-coordinate residual is where
the recursive finite-label priority tree must continue. -/
theorem two_type_trichotomy :
    (∀ a b,StrictMono a → StrictMono b → G.rel a b) ∨
    (∀ a b,StrictMono a → StrictMono b → ¬G.rel a b) ∨
    (∀ a b,StrictMono a → StrictMono b →
      (a G.p < b G.q → G.rel a b) ∧ (b G.q < a G.p → ¬G.rel a b)) := by
  classical
  let b (i : Fin m) : ℚ := i.val
  have B : StrictMono b := by intro i j L;change (i.val:ℚ)<(j.val:ℚ);exact_mod_cast L
  by_cases Low : ∃ a,StrictMono a∧G.rel a b
  · by_cases High : ∃ a,StrictMono a∧¬G.rel a b
    · obtain ⟨j,H⟩ := fixed_boundary G B Low High
      have W := boundary_uniform G B H
      have E := boundary_primary G W
      subst j
      exact Or.inr (Or.inr (fun a b A B=>W b B a A))
    · left
      intro a' b' A' B'
      obtain ⟨f,F,S,E⟩ := tuple_reindex B B'
      obtain ⟨a,A,T⟩ := preimage_tuple A' F S
      have Rel : G.rel a b := by by_contra N;exact High ⟨a,A,N⟩
      have H := (G.equiv f A B F).mp Rel
      simpa only [T,E] using H
  · right;left
    intro a' b' A' B' H
    obtain ⟨f,F,S,E⟩ := tuple_reindex B B'
    obtain ⟨a,A,T⟩ := preimage_tuple A' F S
    have Rel := (G.equiv f A B F).mpr (by simpa only [T,E] using H)
    exact Low ⟨a,A,Rel⟩

#print axioms fixed_boundary
#print axioms boundary_uniform
#print axioms boundary_primary
#print axioms two_type_trichotomy
end Cross
end LogicUnity.CrossRepo.DotRecoverFullTwoType
