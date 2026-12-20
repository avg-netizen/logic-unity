import LogicUnity.CrossRepo.JointPinsClosureInsert

/-!
# Successor closure over a reach with finite predecessor sets

For the successor of a point reaching a least top, a failed
parameter entails infinitely many intermediate reach predecessors
at one roof in its sliding interval, provided the initial point has
a finite lower test.
The proof resets the successor in every simultaneous positive test.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsCoreHardWalls (Min1E)
open JointPinsSuccInsertInduction (leastTrap canSlideUp_stageOne_leastFailParam
  reach_iff_at_leastTrap)
open JointPinsLeastTrapAndHardRowStructure (intervalAt_stageOne_of_succ_leastFailParam)

theorem StartReach.fixed (T : StartReach (o) q p t) (L : FewFrom q d) (l : p < a)
    (A : ∀ F : Finset Ω, ∃ f, PosCopy a p F f ∧ f p < d) : FixedParam a p := by
  classical
  intro b u
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j k g
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact l
  · intro i j k g
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact l.trans_le u
  · intro i j
    interval_cases i
    exacts [le_rfl,u]
  intro F low
  let G := insert q (insert p F)
  have Q : q ∈ G := by simp [G]
  have P : p ∈ G := by simp [G]
  have z : F ⊆ G := fun _ m => by simp [G,m]
  obtain ⟨f,H,g⟩ := A G
  have k := H.fix _ Q T.next.lt
  have m := update_order T.next H.mono Q P k
  refine ⟨Function.update f p p,fun _ j _ d => m _ (z j) _ (z d),?_,?_,?_,?_⟩
  · intro r v h
    exact (Function.update_of_ne (show r < p from h).ne _ _).trans (H.fix _ (z v) h)
  · intro i j d
    interval_cases i
    · exact Function.update_self _ _ _
    exact (lt_irrefl b (low _ d)).elim
  · intro r v
    by_cases h : r = p
    · subst r; simpa [cons] using l
    rw [Function.update_of_ne h]
    exact H.bound _ (z v)
  intro m X Y e on'
  have M : On G m X Y := fun _ j => ⟨z (on' _ j).1,z (on' _ j).2⟩
  exact T.keep hreg e M H Q P k g (T.insertBefore hreg L (H.keep _ _ _ e M))

theorem successor_infinite_nested (gap : S < C) (w : q ⋖ leastFailParam hreg gap)
    (D : ∃ A, FloorTest q A) (U : q < t) (L : Level t) (R : Reach q t) :
    ∃ r, q < r ∧ r < leastTrap (leastFailParam_lt_stageOne hreg gap).le ∧
      (Between q r).Infinite := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let p := leastFailParam hreg gap
  have ps : p < S := leastFailParam_lt_stageOne hreg gap
  let d := leastTrap ps.le
  have pt : p ≤ t := le_of_not_gt (w.2 U)
  have T : StartReach (o) q p t :=
    ⟨w,pt,L,D,R,predecessor_rigid hreg gap w⟩
  have I := intervalAt_stageOne_of_succ_leastFailParam hreg gap w
  have k := canSlideUp_stageOne_leastFailParam hreg gap ((lowerPin_of_covBy w).below (S))
  have V : Reach q d := (reach_iff_at_leastTrap ps.le k w.lt).mp (R.lower w.le pt)
  by_contra! h
  have B : FewFrom q d := by
    intro r j b
    exact ⟨V.lower j.le b.le,h r j b⟩
  refine leastFailParam_not_fixedParam hreg gap (T.fixed hreg B ps ?_)
  intro F
  obtain ⟨f,H,A⟩ := I.slide (insert p F) I.lt
  have K : PosCopy S p (insert p F) f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  exact ⟨f,K.restrict (Finset.subset_insert _ _),
    (A p (Finset.mem_insert_self _ _) le_rfl I.lt).2⟩

theorem successor_nested (gap : S < C) (w : q ⋖ leastFailParam hreg gap)
    (D : Min1E q) (U : q < t) (L : Level t) (R : Reach q t) :
    ∃ v r, q < v ∧ v < r ∧ r < leastTrap (leastFailParam_lt_stageOne hreg gap).le ∧
      Reach v r := by
  have B : (Earlier q).Finite :=
    Set.finite_empty.subset (fun _ m => (D _ m.1 m.2).elim)
  obtain ⟨r,_,u,A⟩ := successor_infinite_nested hreg gap w (finite_floor_test B) U L R
  obtain ⟨v,h,j,k⟩ := A.nonempty
  exact ⟨v,r,h,j,u,k⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_nested

#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_infinite_nested
