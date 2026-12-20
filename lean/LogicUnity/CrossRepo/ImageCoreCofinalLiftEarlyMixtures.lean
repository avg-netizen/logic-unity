import LogicUnity.CrossRepo.ImageCoreCofinalLiftPositiveHoles

/-!
# Mixed placements over the closed threshold at a stopped stage

Only the high diagram needs signed placements in every tail.
For the low diagram, positive bounds for parameters strictly
below q give a mixed placement fixing every label through q.
The first signed stage supplies all such high placements.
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


open ImageCoreEscapeBandAndSignedLimit
variable {reg : Reg Ω}
local notation "D" => leastPosCoreI reg
local notation "S" => stageOneI reg
local notation "J" => jumpThreshold reg

theorem EarlyCoverage.mixed (v : EarlyCoverage reg d q)
    (u : CofinalSignedCopy reg d) (lo : ∀ x ∈ F, x ≤ q) (hi : ∀ y ∈ G, d ≤ y)
    (pd : p < d) :
    ∃ g, PosCopy d (F ∪ G) g ∧ Copy d G g ∧ ∀ y ∈ G, p < g y ∧ g y < d := by
  obtain ⟨b,t,r,k⟩ := v.tests lo
  obtain ⟨f,c,j⟩ := u _ hi _ (max_lt t pd)
  have m (y) (i : y ∈ G) := (le_max_left b p).trans_lt (j _ i).1
  have w : Copy d G f := ⟨c.1,fun _ i l => (l.not_ge (hi _ i)).elim,c.2.2⟩
  let g (x) := if x < d then x else f x
  have a : PosCopy d (F ∪ G) g :=
    pos_paste v.stop (fun _ i => (lo _ i).trans_lt v.lt) hi
      (fun _ i _ e => ((lo _ i).trans r).trans_lt (m _ e)) (posCopy_of_copy w)
      (fun _ i => k _ (m _ i) _ ((j _ i).2.le.trans (hi _ i)))
  have eq (x) (i : x ∈ G) : g x = f x := if_neg (hi _ i).not_gt
  have sub : G ⊆ F ∪ G := Finset.subset_union_right
  have h := posCopy_mono_subset a sub
  refine ⟨g,a,⟨h.1,h.2.1,?_⟩,?_⟩
  · intro xs l i
    rw [List.map_congr_left (fun _ j => eq _ (i _ j))]
    exact w.2.2 _ _ i
  intro y i
  rw [eq _ i]
  exact ⟨(le_max_right ..).trans_lt (j _ i).1,(j _ i).2⟩

theorem EarlyCoverage.no_loss (v : EarlyCoverage reg d q)
    (u : CofinalSignedCopy reg d) (lo : ∀ x ∈ F, x ≤ q) : ¬HighLoss d F G := by
  intro h
  obtain ⟨f,k,c,w⟩ := v.mixed u lo h.2.1 v.lt
  have lim (x) (i : x ∈ F ∪ G) : f x < d :=
    (Finset.mem_union.mp i).elim
      (fun t => (k.2.1 _ i (h.1 _ t)).trans_lt (h.1 _ t))
      (fun t => (w _ t).2)
  exact (no_add_iff (posCopy_of_copy c)).mpr c (h.2.2 _ k lim)

theorem signed_stage_mixed (sd : S ≤ D) (qs : q < S) (t : ∀ r < q, posNext r < S)
    (lo : ∀ x ∈ F, x ≤ q) (hi : ∀ y ∈ G, S ≤ y) (ps : p < S) :
    ∃ g, PosCopy S (F ∪ G) g ∧ Copy S G g ∧ ∀ y ∈ G, p < g y ∧ g y < S :=
  (early_signed reg sd qs t).mixed (signed_stage_cofinal reg) lo hi ps

theorem signed_stage_no_loss (sd : S ≤ D) (qs : q < S) (t : ∀ r < q, posNext r < S)
    (lo : ∀ x ∈ F, x ≤ q) : ¬HighLoss S F G :=
  (early_signed reg sd qs t).no_loss (signed_stage_cofinal reg) lo

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.EarlyCoverage.mixed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.EarlyCoverage.no_loss
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_stage_mixed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_stage_no_loss

