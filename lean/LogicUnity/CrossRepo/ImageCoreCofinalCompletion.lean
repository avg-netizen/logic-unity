import LogicUnity.CrossRepo.ImageCoreUnaryCriterion

/-!
# Cofinal terminal facts with completion

At a positive core, a terminal fact recurs arbitrarily close below.
The converse for all rows with a fixed head holds exactly when
each request on each recurring suitable row has one recurring answer.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


def Recurs (d : Ω) (xs : List Ω) (l : ℕ) :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < d) →
    ∃ y < d, (∀ x ∈ F, x < y) ∧ Fact (xs ++ [y]) l

theorem before_last (h : Fact (xs ++ [d]) l) : ∀ x ∈ xs, x < d :=
  fun _ s => (List.pairwise_append.mp (fact_shape h).1).2.2 _ s _ List.mem_cons_self

theorem recurs (v : PosCoreI d) (h : Fact (xs ++ [d]) l) : Recurs d xs l := by
  classical
  intro F t
  let G := insert d (xs.toFinset ∪ F)
  obtain ⟨f,k,b⟩ := v G
  have m : d ∈ G := Finset.mem_insert_self _ _
  have w : ∀ x ∈ xs, x ∈ G := fun _ s =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr s))
  have a : xs.map f = xs := (List.map_congr_left (g:=id)
    (fun _ s => k.2.1 _ (w _ s) (before_last h _ s))).trans (List.map_id _)
  refine ⟨_,b _ m,?_,?_⟩
  · intro x s
    have i : x ∈ G := Finset.mem_insert_of_mem (Finset.mem_union_right _ s)
    exact (k.2.1 _ i (t x s)).symm.trans_lt (k.1 _ i _ m (t _ s))
  have e := k.2.2 _ _ (by
    intro y s
    rcases List.mem_append.mp s with r|r
    · exact w _ r
    rwa [List.mem_singleton.mp r]) h
  rwa [List.map_append,a,List.map_singleton] at e

theorem Recurs.first (h : Recurs d xs l) : ∃ y < d, Fact (xs ++ [y]) l := by
  obtain ⟨y,u,_,e⟩ := h ∅ (by simp)
  exact ⟨y,u,e⟩

theorem Recurs.below (h : Recurs d xs l) : ∀ x ∈ xs, x < d := by
  obtain ⟨y,u,e⟩ := h.first
  exact fun _ s => (before_last e _ s).trans u

theorem Recurs.shape (h : Recurs d xs l) : ShapedFacts.Shape (xs ++ [d]) l := by
  obtain ⟨y,_,e⟩ := h.first
  exact shape_smaller (fact_shape e) h.below

theorem Recurs.reflect (h : Recurs d xs l) : Refl (BelowR Fact d) xs d l := by
  intro F s
  obtain ⟨y,w,u,e⟩ := h F s
  have z := (fact_unfold (c:=y) (by simp) e).1.2.1
  rw [List.dropLast_concat] at z
  obtain ⟨f,i,j,k,g⟩ := z F u
  refine ⟨f,i,j,k,?_⟩
  intro ys m e t
  have r := g ys m ⟨e.1,fun _ v => u _ (t _ (List.mem_of_getLast? v))⟩ t
  exact ⟨r.1,fun _ v => (r.2 _ v).trans w⟩

theorem Recurs.basic (h : Recurs d xs l) : Basic (BelowR Fact d) d (xs ++ [d]) l := by
  refine ⟨h.shape,by rw [List.dropLast_concat];exact h.reflect,?_⟩
  intro e s
  have len : xs.length = 5 := by simp at s; omega
  have r : Recurs d (xs.drop 3) 1 := by
    intro F t
    obtain ⟨y,w,u,g⟩ := h F t
    have b := (fact_unfold (c:=y) (by simp) g).1.2.2 e (by simp [len])
    rw [List.drop_append_of_le_length (by omega)] at b
    refine ⟨y,w,u,fact_of_basic (c:=y) (by simp) ⟨b.1,b.2,by omega⟩ (fun v => ?_)⟩
    have := v.2
    omega
  rw [List.drop_append_of_le_length (by omega),List.dropLast_concat]
  exact ⟨r.shape,r.reflect⟩

theorem Recurs.nonsuitable (h : Recurs d xs l) (v : ¬Suitable (xs ++ [d]) l) :
    Fact (xs ++ [d]) l := fact_of_basic (c:=d) (by simp) h.basic v

def StableAnswers (d p : Ω) := ∀ (xs : List Ω) (l : ℕ), xs.head? = some p →
  Recurs d xs l → Suitable (xs ++ [d]) l → ∀ us, ReqAt (xs ++ [d]) l us →
    ∃ ys, Answer (BelowR Fact d) (xs ++ [d]) l us ys ∧
      Recurs d (expand xs us ys l) (l + us.length)

def ClosedHead (d p : Ω) := ∀ (xs : List Ω) (l : ℕ), xs.head? = some p →
  Recurs d xs l → Fact (xs ++ [d]) l

theorem StableAnswers.closed (k : StableAnswers d p) : ClosedHead d p := by
  intro xs l e r
  let G : Set (List Ω × ℕ) := {w | ∃ z : List Ω,
    w.1 = z ++ [d] ∧ z.head? = some p ∧ Recurs d z w.2}
  suffices h : G ≤ Φ (BelowR Fact d) d G from
    coinduct d G h (xs ++ [d],l) ⟨xs,rfl,e,r⟩
  rintro ⟨_,m⟩ ⟨z,rfl,h,u⟩
  refine ⟨by simp,u.basic,?_⟩
  intro t us g
  obtain ⟨ys,y,w⟩ := k z m h u t us g
  have n : z.length = 2*m := by simpa using t.1
  exact ⟨ys,y,_,final_eq n,expand_head (by have := t.2;omega) h,w⟩

theorem ClosedHead.stable (v : PosCoreI d) (h : ClosedHead d p) : StableAnswers d p := by
  intro xs l e r s us t
  obtain ⟨ys,y,w⟩ := (fact_unfold (c:=d) (by simp) (h _ _ e r)).2 s us t
  rw [final_eq (by simpa using s.1)] at w
  exact ⟨ys,y,recurs v w⟩

theorem closed_iff_stable (v : PosCoreI d) : ClosedHead d p ↔ StableAnswers d p :=
  ⟨ClosedHead.stable v,StableAnswers.closed⟩


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.recurs
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Recurs.reflect
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Recurs.basic
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Recurs.nonsuitable
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.StableAnswers.closed
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.ClosedHead.stable
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.closed_iff_stable
