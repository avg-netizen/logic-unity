import LogicUnity.CrossRepo.ImageCoreCofinalLiftTargetRoofs

/-!
# Positive coverage including the threshold as a proper label

A positive copy fixing everything strictly below q suffices
to lower terminal truths on proper labels through q itself.
Only the completion case needs a safety hypothesis. In particular,
at the first uncovered signed parameter the true terminal types
on this entire closed prefix decrease above the first signed
stage when that stage is at most the least positive core.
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


theorem lower_weak (k : Fact (xs ++ [z]) l) (lim : ∀ y ∈ xs, y ≤ q)
    (safe : ∀ a, xs.head? = some a → Safe a p)
    (qp : q < p) (pz : p ≤ z) (u : Local q p z) : Fact (xs ++ [p]) l := by
  have ne : xs ≠ [] := by
    intro h
    have n := (fact_shape k).2
    simp [h] at n
    omega
  have pw := (List.pairwise_append.mp (fact_shape k).1).1
  by_cases s : Suitable (xs ++ [z]) l
  · have n : xs.length = 2*l := by simpa using s.1
    have t := s.2
    have hd := List.head?_eq_some_head ne
    exact lower_suitable k s hd (safe _ hd) ⟨by omega,lim _ (List.getElem_mem _)⟩ pz u
  have t := targets_weak pw ne (fact_shape k).2.1 lim
  have ptr (_ : l = 3) (n : xs.length = 5) : Targets q (xs.drop 3) 1 :=
    targets_weak (pw.sublist (List.drop_sublist ..))
      (by intro a;have := congrArg List.length a;simp [n] at this)
      (by decide) (fun _ j => lim _ (List.mem_of_mem_drop j))
  have r := t.basic ptr (fun _ i => (lim _ i).trans_lt qp) pz u
    (fact_unfold (c:=z) (by simp) k).1
  exact fact_of_basic (c:=p) (by simp) r (fun o => s ⟨by simpa using o.1,o.2⟩)

theorem lower_weak_at_cut (s : Cut a) (v : PosCovers q a) (qa : q < a)
    (ap : a ≤ p) (pz : p ≤ z) (lim : ∀ y ∈ xs, y ≤ q) (k : Fact (xs ++ [z]) l) :
    Fact (xs ++ [p]) l := by
  refine lower_weak k lim ?_ (qa.trans_le ap) pz
    (Local.of_covers (posCovers_mono_right ap v))
  intro t h ys c n e w m y i
  exact (s.safe ((lim _ (List.mem_of_head? h)).trans_lt qa) e w m _ i).trans_le ap

theorem triple_threshold (v : PosCovers q p) (aq : a < q) (bp : b < p) (pz : p ≤ z)
    (k : Fact [a,b,z] 1) : Fact [a,b,p] 1 := by
  have ab := (triple_shape k).1
  refine (triple_iff ab bp).mpr ?_
  intro F j t
  obtain ⟨f,w,m,_⟩ := (triple_iff ab (bp.trans_le pz)).mp k F j
    (fun _ i => (t _ i).trans_le pz)
  obtain ⟨g,u,r⟩ := v (F.image f)
  have sub (y) (i : y ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨g ∘ f,posCopy_comp le_rfl w sub (posCopy_mono_param aq.le u),
    (u.2.1 _ (sub _ j) (m.trans_lt aq)).trans m,fun _ i => r _ (sub _ i)⟩

variable {reg : Reg Ω}
local notation "S" => stageOneI reg
local notation "D" => leastPosCoreI reg

theorem ParameterGap.decreasing (v : ParameterGap S q) (sd : S ≤ D)
    (sp : S ≤ p) (pz : p ≤ z) (lim : ∀ y ∈ xs, y ≤ q)
    (k : Fact (xs ++ [z]) l) : Fact (xs ++ [p]) l :=
  lower_weak_at_cut (cut_of_stopped ((stopped_stage_iff reg).mpr sd))
    (posCovers_of_covers v.2.1) v.1 sp pz lim k

theorem ParameterGap.triples (v : ParameterGap S q)
    (sp : S ≤ p) (pz : p ≤ z) (aq : a < q) (bp : b < p)
    (k : Fact [a,b,z] 1) : Fact [a,b,p] 1 :=
  triple_threshold (posCovers_mono_right sp (posCovers_of_covers v.2.1)) aq bp pz k

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.lower_weak_at_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.triple_threshold
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ParameterGap.decreasing
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ParameterGap.triples

