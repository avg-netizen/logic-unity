import LogicUnity.CrossRepo.ImageCoreCofinalLiftPermanent

/-!
# A positive test that fails in every copy through a higher split

A split beyond D gives signed copies through its endpoint. They
cannot in general respect prescribed positive tests below D. A
single finite pair of diagrams suffices to witness the conflict
even against positive copies of the upper diagram.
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


open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

def Demand (d : Ω) (F H : Finset Ω) : Prop :=
  (∀ x ∈ F, x < leastPosCoreI reg) ∧
  (∀ x ∈ H, leastPosCoreI reg ≤ x ∧ x < d) ∧
  ∀ f, PosCopy (botI reg) (insert d H) f → f d = leastPosCoreI reg →
    (∀ x ∈ H, ∀ z ∈ F, z < f x) → ∃ x ∈ H, ¬ Tests F (leastPosCoreI reg) (f x)

theorem Separates.demand (s : Separates d Set.univ) (e : D < d) :
    ∃ F H, Demand reg d F H := by
  by_contra no
  have step := cov_step reg d
  have h : Fact [D,d,run reg d 1] 1 := by
    apply (triple_iff e step.1).mpr
    intro A i m
    let F := A.filter (· < D)
    let H := (A.erase d).filter (D ≤ ·)
    have bound (x) (j : x ∈ A) : x ≤ d := le_of_not_gt fun b => step.2 b (m _ j)
    have low (x) (j : x ∈ F) : x < D := (Finset.mem_filter.mp j).2
    have high (x) (j : x ∈ H) : D ≤ x ∧ x < d := by
      obtain ⟨j',t⟩ := Finset.mem_filter.mp j
      obtain ⟨b,a⟩ := Finset.mem_erase.mp j'
      exact ⟨t,(bound _ a).lt_of_ne b⟩
    have u : ¬∀ f, PosCopy O (insert d H) f → f d = D →
        (∀ x ∈ H, ∀ z ∈ F, z < f x) → ∃ x ∈ H, ¬ Tests F D (f x) :=
      fun w => no ⟨F,H,low,high,w⟩
    push Not at u
    obtain ⟨f,k,p,r,t⟩ := u
    have hi (x) (j : x ∈ insert d H) : D ≤ x :=
      (Finset.mem_insert.mp j).elim (fun w => e.le.trans_eq w.symm) (fun w => (high _ w).1)
    have small (x) (j : x ∈ insert d H) : f x ≤ D := by
      rcases Finset.mem_insert.mp j with rfl|w
      · exact p.le
      exact ((k.1 _ j _ (Finset.mem_insert_self _ _) (high _ w).2).trans_eq p).le
    have v (x) (j : x ∈ F) (y) (l : y ∈ insert d H) : x < f y := by
      rcases Finset.mem_insert.mp l with rfl|w
      · exact (low _ j).trans_eq p.symm
      exact r _ w _ j
    have term (x) (j : x ∈ insert d H) : Tests F x (f x) := by
      unfold Tests
      rw [least_type reg low (hi _ j)]
      rcases Finset.mem_insert.mp j with rfl|w
      · rw [p]; exact fun _ _ => id
      exact t _ w
    have k' : PosCopy D (insert d H) f :=
      ⟨k.1,fun _ j l => ((hi _ j).not_gt l).elim,k.2.2⟩
    have j := pos_paste ((least_blocks reg).stopped reg) low hi v k' term
    have sub : A ⊆ F ∪ insert d H := by
      intro x a
      rcases lt_or_ge x D with l|l
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,l⟩)
      apply Finset.mem_union_right
      rcases (bound _ a).eq_or_lt with rfl|b
      · exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨b.ne,a⟩,l⟩)
    refine ⟨_,posCopy_mono_subset j sub,(if_neg e.not_gt).trans p,?_⟩
    intro x a
    rcases Finset.mem_union.mp (sub a) with l|l
    · rw [if_pos (low _ l)]
      exact (low _ l).trans (e.trans step.1)
    rw [if_neg (hi _ l).not_gt]
    exact (small _ l).trans_lt (e.trans step.1)
  exact (lt_irrefl d) (s.below (fun _ _ => trivial) h (by simp)
    ⟨D,by simp,e⟩ d (by simp))

theorem Demand.fails (v : Demand reg d F H) (t : TailSplit reg d) (e : D ≤ d) (w : b < D) :
    ∃ f, Copy O (insert d H) f ∧ f d = D ∧ (∀ x ∈ H, b < f x ∧ f x < D) ∧
      ∃ x ∈ H, ¬Tests F D (f x) := by
  let L := insert b F
  have n : L.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have lt : L.max' n < D := (Finset.mem_insert.mp (L.max'_mem n)).elim
    (fun j => j.trans_lt w) (v.1 _)
  obtain ⟨f,k,p,j⟩ := t.anchor reg e v.2.1 lt
  have h (x) (i : x ∈ H) (y) (m : y ∈ L) : y < f x :=
    (L.le_max' y m).trans_lt (j _ i).1
  exact ⟨f,k,p,fun _ i => ⟨h _ i _ (Finset.mem_insert_self _ _),(j _ i).2⟩,
    v.2.2 f (posCopy_of_copy k) p (fun _ i _ m => h _ i _ (Finset.mem_insert_of_mem m))⟩

theorem TailSplit.fails (t : TailSplit reg d) (e : D < d) :
    ∃ F : Finset Ω, (∀ x ∈ F, x < D) ∧ ∀ b < D, ∃ y < D, b < y ∧ ¬Tests F D y := by
  obtain ⟨F,H,h⟩ := (t.separates reg e.le).demand reg e
  refine ⟨F,h.1,?_⟩
  intro b v
  obtain ⟨f,_,_,k,x,i,m⟩ := h.fails reg t e.le v
  exact ⟨f x,(k _ i).2,(k _ i).1,m⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Separates.demand
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Demand.fails
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TailSplit.fails

