import LogicUnity.CrossRepo.JointPinsClosureSlideSameUp

/-!
# Pulling an input back to a sliding successor

Any motion with output strictly below p and input in the closed
interval from p to its first trap pulls back to a motion into p.
The argument lifts every positive test on the finite support.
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


open JointPinsSuccInsertInduction (CanSlideUp leastTrap)
open JointPinsLeastTrapAndHardRowStructure (incoming_row_const_on_leastTrap_interval)
variable {r s' : Ω}

include hreg in
theorem slide_up_top (A : CanSlideUp a p) (w : q ⋖ p) (I : InputRigid (o) q)
    (l : p ≤ a) (u : p ≤ c) (v : c ≤ leastTrap l)
    (e : E n x y) (B : y n ≤ p) :
    E n (Function.update id p c ∘ x) (Function.update id p c ∘ y) := by
  have L (i) (h : i < n) := (e.shape.right _ _ h le_rfl).trans_le B
  have K (i) (h : i < n) := (e.shape.le _ h.le).trans_lt (L _ h)
  rcases B.eq_or_lt with Y|Y
  case inr =>
    refine e.congr ?_ ?_
    · intro i h
      rcases h.eq_or_lt with rfl|h
      exacts [(Function.update_of_ne ((e.shape.le _ le_rfl).trans_lt Y).ne c id).symm,
        (Function.update_of_ne (K _ h).ne c id).symm]
    intro i h
    rcases h.eq_or_lt with rfl|h
    exacts [(Function.update_of_ne Y.ne c id).symm,(Function.update_of_ne (L _ h).ne c id).symm]
  have V (i) (h : i ≤ n) : Function.update y n c i = (Function.update id p c ∘ y) i := by
    rcases h.eq_or_lt with rfl|h
    · simp [Y]
    simp [h.ne,(L i h).ne]
  rcases ((e.shape.le _ le_rfl).trans_eq Y).eq_or_lt with X|X
  · refine E.congr (slide_same_up hreg A w I l u v e X Y) ?_ V
    intro i h
    rcases h.eq_or_lt with rfl|h
    · simp [X]
    simp [h.ne,(K i h).ne]
  have W := (incoming_row_const_on_leastTrap_interval l A u v X L).mpr
    (by simpa only [←Y,Function.update_eq_self] using e)
  refine W.congr ?_ V
  intro i h
  rcases h.eq_or_lt with rfl|h
  exacts [(Function.update_of_ne X.ne c id).symm,(Function.update_of_ne (K i h).ne c id).symm]

include hreg in
theorem pull_slide (A : CanSlideUp a p) (w : q ⋖ p) (I : InputRigid (o) q)
    (l : p ≤ a) (u : p ≤ c) (v : c ≤ leastTrap l)
    (M : Motion (o) b r c) (h : r < p) (s : p ⋖ s') : Motion (o) s' r p := by
  classical
  refine ⟨h,unfold_E.mpr ⟨trip_shape M.lo h.le s.lt,?_⟩⟩
  intro F low
  let g := Function.update id p c
  have K (z) (m : z ∈ F) := s.le_of_lt (low _ m)
  have G (z) (m : z ∈ F) : g z ≤ c := by
    rcases (K z m).eq_or_lt with rfl|t
    · simp [g]
    simpa [g,t.ne] using t.le.trans u
  obtain ⟨f,H,Z,Y⟩ := M.copy hreg (F:=insert c (F.image g)) (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact M.hi
    obtain ⟨t,k,rfl⟩ := Finset.mem_image.mp m
    exact (G _ k).trans_lt M.hi)
  have D (z) (m : z ∈ F) : g z ∈ insert c (F.image g) := Finset.mem_insert_of_mem (Finset.mem_image_of_mem g m)
  have O : OrderOn F g := OrderOn.top (f:=id) (fun _ _ _ _ d => d) K u
  refine ⟨f ∘ g,fun _ i _ j k => H.mono _ (D _ i) _ (D _ j) (O _ i _ j k),
    fun z _ t => (no_bottom hreg z t).elim,?_,?_,?_⟩
  · intro i j m
    interval_cases i
    · exact (congrArg f (Function.update_of_ne (M.lo.trans h).ne _ _)).trans Z
    · exact (congrArg f (Function.update_self ..)).trans Y
    exact (lt_irrefl s' (low _ m)).elim
  · intro z m
    change f (g z) < s'
    rcases (K z m).eq_or_lt with rfl|k
    · exact ((congrArg f (Function.update_self ..)).trans Y).trans_lt (h.trans s.lt)
    rw [show g z = z from Function.update_of_ne k.ne _ _]
    exact ((H.mono _ (by simpa [g,k.ne] using D _ m) _ (Finset.mem_insert_self _ _)
      (k.trans_le u)).trans_eq Y).trans (h.trans s.lt)
  intro m x y e J
  exact H.keep _ _ _ (slide_up_top hreg A w I l u v e (K _ (J _ le_rfl).2))
    (fun _ t => ⟨D _ (J _ t).1,D _ (J _ t).2⟩)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.pull_slide
