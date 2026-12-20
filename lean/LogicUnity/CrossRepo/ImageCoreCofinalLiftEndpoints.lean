import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstGap

/-!
# Endpoints to test for the two signed closure questions

For both questions, it suffices to check roofs strictly below the
least signed core. At the first failure the new positive test, if
one is needed, can be taken entirely above D when the roof is above
D. Otherwise a suitable row on the actual diagram fails while
recurring simultaneously with every finite positive test.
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
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg
local notation "O" => botI reg

theorem FreshPos.high (v : FreshPos p F) (l : D < p) :
    FreshPos p (insert D (F.filter (D ≤ ·))) := by
  let H := insert D (F.filter (D ≤ ·))
  have high (x) (i : x ∈ F) (k : D ≤ x) : x ∈ H :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨i,k⟩)
  refine ⟨fun _ i => (Finset.mem_insert.mp i).elim (fun t => t.trans_lt l)
    (fun t => v.1 _ (Finset.mem_filter.mp t).1),?_⟩
  intro y b u t
  have dy := u D (Finset.mem_insert_self _ _)
  have above (x) (i : x ∈ F) : x < y := by
    rcases lt_or_ge x D with e|e
    exacts [e.trans dy,u _ (high _ i e)]
  apply v.2 y b above
  intro xs n h
  refine ⟨h.1,?_⟩
  by_cases a : ∀ x ∈ xs, D ≤ x
  · exact (t xs n ⟨fun _ i => high _ (h.1 _ i) (a _ i),h.2⟩).2
  rcases lt_or_ge (xs ++ [p]).length (n+2) with j|j
  · exact (fact_iff_shape_of_len_lt (by simpa using j)).mpr
      (shape_smaller (fact_shape h.2) (fun _ i => above _ (h.1 _ i)))
  push Not at a
  obtain ⟨x,i,k⟩ := a
  have low := (least_blocks reg).below reg h.2 j ⟨x,List.mem_append_left _ i,k⟩
  rw [List.dropLast_concat] at low
  exact (least_terminal reg dy.le low).mpr ((least_terminal reg l.le low).mp h.2)

theorem FreshPos.terminal (t : FreshPos p F) (a : y < p)
    (b : ∀ x ∈ F, x < y) : ∃ x ∈ F, ∃ z ∈ F, Fact [x,z,p] 1 := by
  by_contra k
  apply t.2 _ a b
  intro xs n u
  refine ⟨u.1,(fact_iff_shape_of_len_lt ?_).mpr
    (shape_smaller (fact_shape u.2) (fun _ i => b _ (u.1 _ i)))⟩
  by_contra! j
  have len : n < xs.length := by simp only [List.length_append,List.length_singleton] at j; omega
  have w := pivot_triple u.2 (by simpa using j) (c:=p) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left len] at w
  exact k ⟨_,u.1 _ (List.getElem_mem _),_,u.1 _ (List.getElem_mem _),w⟩

theorem inactive_high (u : D < p) (v : ¬ Active p) :
    ∃ F : Finset Ω, D ∈ F ∧ (∀ x ∈ F, D ≤ x) ∧ FreshPos p F := by
  obtain ⟨F,t⟩ := (inactive_iff reg).mp v
  exact ⟨_,Finset.mem_insert_self _ _,fun _ i => (Finset.mem_insert.mp i).elim
    (fun t => t.ge) (fun t => (Finset.mem_filter.mp t).2),t.high reg u⟩

theorem stage_gap : S < C ↔
    ∃ p, S ≤ p ∧ p < C ∧ FirstGap O S (Set.Iio S) p := by
  have e := botI_lt_stageOneI reg
  have sc := stageOneI_le_leastCoreI reg
  refine ⟨fun n => ?_,fun ⟨_,u,v,_⟩ => u.trans_lt v⟩
  have k : ¬CoreI S := fun h => n.ne ((stageOneI_eq_leastCoreI_iff reg).mpr h)
  unfold CoreI at k
  push Not at k
  obtain ⟨G,t⟩ := k
  have ne : (insert S G).Nonempty := ⟨S,Finset.mem_insert_self _ _⟩
  have g : Gap O S (Set.Iio S) ((insert S G).max' ne) := by
    refine ⟨G,fun x i => ⟨botI_le reg x,Finset.le_max' _ _ (Finset.mem_insert_of_mem i)⟩,?_⟩
    intro f c lim
    obtain ⟨x,i,u⟩ := t _ c
    exact u.not_gt (lim _ i)
  obtain ⟨p,_,v⟩ := g.first
  refine ⟨p,?_,v.below (leastCoreI_spec reg).2.2.1 sc (e.trans_le sc),v⟩
  by_contra! l
  obtain ⟨H,h,j⟩ := v.1
  exact j id (copy_id _ _) (fun _ i => (h _ i).2.trans_lt l)

theorem cofinal_gap : ¬ CofinalSignedCopy reg D ↔
    ∃ b < D, ∃ p, D < p ∧ p < C ∧ FirstGap D O (Set.Ioo b D) p := by
  constructor
  · intro v
    unfold CofinalSignedCopy at v
    push Not at v
    obtain ⟨G,high,b,bd,no⟩ := v
    have k : NoSignedCopyIn reg b D G := by
      intro f c lim
      obtain ⟨x,i,u⟩ := no _ c
      exact (u (lim _ i).1).not_gt (lim _ i).2
    have dc := (leastPosCoreI_le_leastCoreI reg).lt_of_ne fun h =>
      (highLoss_singleton_of_noSignedCopyIn reg bd high k).impossible
        (h.symm ▸ (leastCoreI_spec reg).2.2.1)
    have ne : (insert D G).Nonempty := ⟨D,Finset.mem_insert_self _ _⟩
    have g : Gap D O (Set.Ioo b D) ((insert D G).max' ne) :=
      ⟨G,fun _ i => ⟨high _ i,Finset.le_max' _ _ (Finset.mem_insert_of_mem i)⟩,k⟩
    obtain ⟨p,_,t⟩ := g.first
    refine ⟨b,bd,p,t.1.ge.lt_of_ne ?_,t.below (leastCoreI_spec reg).2.2.1 (botI_le reg _) dc,t⟩
    intro e
    obtain ⟨H,m,k'⟩ := t.1
    have sub : H ⊆ {D} := fun _ i => Finset.mem_singleton.mpr
      (le_antisymm ((m _ i).2.trans_eq e.symm) (m _ i).1)
    have n := highLoss_four reg
      (highLoss_singleton_of_noSignedCopyIn reg bd (fun _ i => (m _ i).1) k')
    have u := Finset.card_le_card sub
    rw [Finset.card_singleton] at u
    omega
  rintro ⟨b,bd,p,_,_,⟨⟨G,m,k⟩,_⟩⟩ t
  obtain ⟨f,c,u⟩ := t _ (fun _ i => (m _ i).1) _ bd
  exact k f c u

theorem cofinal_obstruction (h : ¬CofinalSignedCopy reg D) :
    ∃ b < D, ∃ p, D < p ∧ p < C ∧ FirstGap D O (Set.Ioo b D) p ∧
      ((∃ F, D ∈ F ∧ (∀ x ∈ F, D ≤ x) ∧ FreshPos p F) ∨
        (Active p ∧ ∃ G : Finset Ω, (∀ x ∈ G, D ≤ x ∧ x ≤ p) ∧
          NoSignedCopyIn reg b D G ∧ p ∈ G ∧
          ∃ xs l, (∀ x ∈ xs, x ∈ G ∧ D < x ∧ x < p) ∧ LostCompletion p xs l)) := by
  obtain ⟨b,j,p,t,l,w⟩ := (cofinal_gap reg).mp h
  refine ⟨_,j,p,t,l,w,?_⟩
  rcases w.stopped_alt t (botI_le reg _) ((least_blocks reg).stopped reg) reg with ⟨_,r⟩|u
  · exact .inl (inactive_high reg t r.inactive)
  exact .inr u

theorem stage_obstruction (h : S < C) :
    ∃ p, S ≤ p ∧ p < C ∧ FirstGap O S (Set.Iio S) p ∧
      ((∃ F, FreshPos p F) ∨
        (Active p ∧ ∃ G : Finset Ω, (∀ x ∈ G, O ≤ x ∧ x ≤ p) ∧
          (∀ f, Copy S G f → (∀ x ∈ G, f x < S) → False) ∧ p ∈ G ∧
          ∃ xs l, (∀ x ∈ xs, x ∈ G ∧ O < x ∧ x < p) ∧ LostCompletion p xs l)) := by
  obtain ⟨p,t,l,w⟩ := (stage_gap reg).mp h
  exact ⟨p,t,l,w,w.stopped_alt ((botI_lt_stageOneI reg).trans_le t) t
    (stopped_botI reg) reg⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.inactive_high
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stage_gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cofinal_gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cofinal_obstruction
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stage_obstruction

