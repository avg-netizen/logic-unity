import LogicUnity.CrossRepo.ImageCoreCofinalLiftSixPoint

/-!
# Moving only the leading component

The first linked component has no true triples crossing its right
cut. A clear realization below D therefore extends by the identity
on the full remaining suffix, however complicated that suffix is.
The extension retains every requested positive low-parameter test.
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


theorem leading_component (i : d ∈ G) (h : ∀ x ∈ G, d ≤ x) :
    ∃ L R, G = L ∪ R ∧ d ∈ L ∧ Linked L ∧ Before L R ∧ Separate L R := by
  classical
  let A (n : ℕ) := ∃ L R, G = L ∪ R ∧ d ∈ L ∧ Before L R ∧ Separate L R ∧ L.card = n
  have v : ∃ n, A n := ⟨_,G,∅,by simp,i,by simp [Before],by simp [Separate],rfl⟩
  obtain ⟨L,R,u,k,e,p,m⟩ := Nat.find_spec v
  refine ⟨L,R,u,k,?_,e,p⟩
  intro F H eq a b w
  by_contra! no
  have j : d ∈ F := by
    rcases Finset.mem_union.mp (eq ▸ k : d ∈ F ∪ H) with t|t
    · exact t
    obtain ⟨x,l⟩ := a
    have xg : x ∈ G := by rw [u,eq];exact Finset.mem_union_left _ (Finset.mem_union_left _ l)
    exact ((w _ l _ t).not_ge (h _ xg)).elim
  have sub : F ⊆ L := by rw [eq];exact Finset.subset_union_left
  have first : Before F (H ∪ R) := by
    intro x hx y hy
    exact (Finset.mem_union.mp hy).elim (w _ hx _) (e _ (sub hx) _)
  have cut : Separate F (H ∪ R) := by
    intro x hx y hy z hz t
    have all : y ∈ L ∪ R := by rw [eq,Finset.union_assoc];exact hy
    rcases Finset.mem_union.mp hz with l|l
    · have yz := (triple_shape t).2
      have zl : z ∈ L := by rw [eq];exact Finset.mem_union_right _ l
      exact no _ hx _ ((Finset.mem_union.mp all).resolve_right
        (fun k => yz.asymm (e _ zl _ k))) _ l t
    exact p _ (sub hx) _ all _ l t
  have q : A F.card := ⟨F,H ∪ R,by rw [u,eq,Finset.union_assoc],j,first,cut,rfl⟩
  have lt : F.card < L.card := by
    apply Finset.card_lt_card
    obtain ⟨x,l⟩ := b
    have xl : x ∈ L := by rw [eq];exact Finset.mem_union_right _ l
    exact ⟨sub,fun t => (w _ (t xl) _ l).false⟩
  exact (lt.trans_eq m).not_ge (Nat.find_min' v q)

theorem Clear.after (k : Clear d L) (s : Separates d Set.univ)
    (low : ∀ x ∈ L, x < d) (high : ∀ x ∈ R, d ≤ x) : Separate L R := by
  intro x i y j z l t
  have a := low _ i
  have b : y < d := s.below (fun _ _ => trivial) t (by simp) ⟨x,by simp,a⟩ y (by simp)
  have v := (Finset.mem_union.mp j).resolve_right (fun q => b.not_ge (high _ q))
  exact k _ i _ v ((s.terminal (xs:=[x,y]) (by simp [a,b]) (high _ l) trivial le_rfl trivial).mp t)

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem ClearLift.leading (k : ClearLift D L) (low : ∀ x ∈ F, x < D)
    (high : ∀ x ∈ L ∪ R, D ≤ x) (t : Before L R) (n : Separate L R) (bd : b < D) :
    ∃ f, PosCopy D (F ∪ (L ∪ R)) f ∧ Copy D (L ∪ R) f ∧
      (∀ x ∈ L, b < f x ∧ f x < D) ∧ ∀ x ∈ R, f x = x := by
  classical
  obtain ⟨g,j,c,m,u⟩ := k F low b bd
  let f (x) := if x ∈ R then x else g x
  have right (x) (i : x ∈ R) : f x = id x := if_pos i
  have left (x) (i : x ∈ L) : f x = g x := if_neg (fun w => (t _ i _ w).false)
  have after (x) (i : x ∈ R.image id) : D ≤ x := by
    rw [Finset.image_id] at i
    exact high _ (Finset.mem_union_right _ i)
  have before (x) (i : x ∈ L.image g) : x < D := by
    obtain ⟨_,v,rfl⟩ := Finset.mem_image.mp i
    exact (m _ v).2
  have cp := copy_separate t n c (copy_id D R) left right
    (fun _ i _ v => (before _ i).trans_le (after _ v)) (u.after (separates_D reg) before after)
  have fix (x) (i : x ∈ F) : f x = x := by
    have ex : x ∉ R := fun q => (low _ i).not_ge (high _ (Finset.mem_union_right _ q))
    exact (if_neg ex).trans (j.2.1 _ (Finset.mem_union_left _ i) (low _ i))
  refine ⟨f,pos_join ((least_blocks reg).stopped reg) low high (posCopy_of_copy cp) ?_ ?_,cp,
    fun x i => by rw [left _ i];exact m _ i,right⟩
  · apply pos_congr j
    intro x i
    rcases Finset.mem_union.mp i with a|a
    · exact (fix _ a).trans (j.2.1 _ i (low _ a)).symm
    exact left _ a
  apply pos_congr (posCopy_id D _)
  intro x i
  rcases Finset.mem_union.mp i with a|a
  exacts [fix _ a,right _ a]

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.leading_component
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Clear.after
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ClearLift.leading
