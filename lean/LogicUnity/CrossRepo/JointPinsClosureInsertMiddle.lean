import LogicUnity.CrossRepo.JointPinsClosureActiveTerminal

/-!
# Recording an additional fixed position in the middle of a row

A point fixed by some response on every finite test can be inserted
as an explicit pair without disturbing the remaining pins.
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


open JointPinsSuccInsertInduction (insertAt insertAt_lt insertAt_self insertAt_gt)
variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

theorem insert_middle_inc (idx : i ≤ n) (inc : ∀ u v, u < v → v ≤ n → x u < x v)
    (lo : ∀ j < i, x j < q) (hi : q < x i) :
    ∀ u v, u < v → v ≤ n+1 → insertAt i q x u < insertAt i q x v := by
  intro u v h k
  rcases lt_trichotomy v i with l|rfl|l
  · rw [insertAt_lt l,insertAt_lt (h.trans l)]
    exact inc _ _ h (by omega)
  · rw [insertAt_self,insertAt_lt h]
    exact lo _ h
  rw [insertAt_gt l]
  have W : q < x (v-1) := by
    rcases (show i ≤ v-1 by omega).eq_or_lt with g|g
    · exact hi.trans_eq (congrArg x g)
    exact hi.trans (inc _ _ g (by omega))
  rcases lt_trichotomy u i with m|rfl|m
  · rw [insertAt_lt m]
    exact (lo _ m).trans W
  · rwa [insertAt_self]
  rw [insertAt_gt m]
  exact inc _ _ (by omega) (by omega)

theorem ExactImage.insert_middle (Z : ExactImage n x y q q) (e : E n x y)
    (l : 0 < i) (k : i ≤ n) (lo : ∀ j < i, y j < q) (hi : q < x i) :
    E (n+1) (insertAt i q x) (insertAt i q y) := by
  have t := Nat.lt_succ_of_le k
  refine unfold_E.mpr ⟨⟨insert_middle_inc k e.shape.left
    (fun _ g => (e.shape.le _ (g.le.trans k)).trans_lt (lo _ g)) hi,
    insert_middle_inc k e.shape.right lo (hi.trans_le (e.shape.le _ k)),?_⟩,?_⟩
  · intro j h
    rcases lt_trichotomy j i with g|rfl|g
    · rw [insertAt_lt g,insertAt_lt g]
      exact e.shape.le _ (g.le.trans k)
    · simp
    rw [insertAt_gt g,insertAt_gt g]
    exact e.shape.le _ (by omega)
  intro F low
  rw [insertAt_gt t] at low
  obtain ⟨f,H,Y⟩ := Z F low
  refine ⟨f,H.mono,?_,?_,?_,H.keep⟩
  · rw [insertAt_lt l]
    exact H.fix
  · intro j h
    rcases lt_trichotomy j i with g|rfl|g
    · rw [insertAt_lt g,insertAt_lt g]
      exact H.pin _ (g.le.trans k)
    · rw [insertAt_self,insertAt_self]
      exact fun _ => Y
    rw [insertAt_gt g,insertAt_gt g]
    exact H.pin _ (by omega)
  rw [insertAt_gt t]
  exact H.bound

theorem ExactImage.carry (Z : ExactImage n x y q q) (e : E n x y)
    (l : 0 < i) (k : i ≤ n) (lo : ∀ j < i, y j < q) (hi : q < x i)
    (H : PosCopy a b F f) (M : On F n x y) (Q : q ∈ F) :
    ExactImage n (f ∘ x) (f ∘ y) (f q) (f q) := by
  classical
  have t := Nat.lt_succ_of_le k
  have W := H.keep _ _ _ (Z.insert_middle e l k lo hi) (by
    intro j h
    rcases lt_trichotomy j i with g|rfl|g
    · rw [insertAt_lt g,insertAt_lt g]
      exact M _ (g.le.trans k)
    · simp [Q]
    rw [insertAt_gt g,insertAt_gt g]
    exact M _ (by omega))
  have N := (fixed_test_of_pin W t (by simp)).exact W
  intro G low
  obtain ⟨r,V,P⟩ := N G (by simpa [insertAt_gt t] using low)
  refine ⟨r,⟨V.mono,?_,?_,?_,V.keep⟩,?_⟩
  · simpa [insertAt_lt l] using V.fix
  · intro j h
    rcases lt_or_ge j i with g|g
    · simpa [insertAt_lt g] using V.pin j (Nat.le_succ_of_le h)
    simpa [insertAt_gt (Nat.lt_succ_of_le g)] using V.pin (j+1) (Nat.succ_le_succ h)
  · simpa [insertAt_gt t] using V.bound
  simpa using P

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ExactImage.carry
