import LogicUnity.CrossRepo.JointPinsClosurePriorCompress

/-!
# Raising a sliding successor up to its first trap

At a rigid predecessor, every moving row with roofs both at its
successor has all earlier inputs strictly below the predecessor.
After lowering its source roof, the whole interval law for incoming
rows applies. Hence the successor as a maximum can be replaced by
any point through the first trap.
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
variable {i : ℕ}

include hreg in
theorem slide_low (A : CanSlideUp a p) (w : q ⋖ p) (I : InputRigid (o) q)
    (e : E n x y) (Y : y n = p) (D : ∃ j < n, x j < y j) (h : i < n) :
    y i < q := by
  obtain ⟨j,k,g⟩ := D
  refine (w.le_of_lt ((e.shape.right _ _ h le_rfl).trans_eq Y)).lt_of_ne ?_
  intro V
  have X : x i = q := by
    refine ((e.shape.le _ h.le).trans_eq V).eq_or_lt.resolve_right ?_
    intro t
    have M := descend hreg e (JointPinsCoreHardWalls.reach_refl _) h
      (e.shape.right _ _ h le_rfl) (t.trans_eq V.symm)
    exact I _ _ (V ▸ M)
  rcases lt_trichotomy j i with s|rfl|s
  · exact g.ne (slide_before A w e s h X V)
  · exact g.ne (X.trans V.symm)
  exact w.2 (V.symm.trans_lt (e.shape.right _ _ s k.le))
    ((e.shape.right _ _ k le_rfl).trans_eq Y)

include hreg in
theorem slide_same_up (A : CanSlideUp a p) (w : q ⋖ p) (I : InputRigid (o) q)
    (l : p ≤ a) (u : p ≤ c) (v : c ≤ leastTrap l)
    (e : E n x y) (X : x n = p) (Y : y n = p) :
    At n x y c c := by
  have L (i) (h : i < n) := (e.shape.right _ _ h le_rfl).trans_eq Y
  by_cases D : ∃ j < n, x j < y j
  · have M := slide_lower A w e X Y (fun _ h => slide_low hreg A w I e Y D h) D
    have B := (incoming_row_const_on_leastTrap_interval l A u v
      (x:=Function.update x n q) ((Function.update_self n q x).trans_lt w.lt) L).mpr
      (by simpa only [←Y,Function.update_eq_self] using M)
    obtain ⟨j,k,_⟩ := D
    have T := B.weaken ((Function.update_self n q x).le.trans (w.le.trans u)) le_rfl
      (Function.update_self n c y).ge (fun _ h => B.shape.right _ _ h le_rfl |>.trans_eq
        (Function.update_self n c y)) (.inl (Nat.zero_lt_of_lt k))
    simpa only [At,Function.update_idem] using T
  have J : ∀ i j, i < j → j ≤ n →
      Function.update y n c i < Function.update y n c j := by
    intro i j h t
    rw [Function.update_of_ne (h.trans_le t).ne]
    rcases t.eq_or_lt with rfl|t
    · rw [Function.update_self]
      exact (L _ h).trans_le u
    rw [Function.update_of_ne t.ne]
    exact e.shape.right _ _ h t.le
  refine (E.refl J).congr ?_ (fun _ _ => rfl)
  intro i h
  rcases h.eq_or_lt with rfl|h
  · simp
  rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
  exact ((e.shape.le _ h.le).eq_or_lt.resolve_right fun g => D ⟨_,h,g⟩).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.slide_same_up
