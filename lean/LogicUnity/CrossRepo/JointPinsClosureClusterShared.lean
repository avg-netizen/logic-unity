import LogicUnity.CrossRepo.JointPinsClosureClusterStop

/-!
# A common endpoint for the starts below a moving accumulation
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
include U D hreg

/-- All starts reaching the limit have a common minimum reach maximum.
Above a suitable earlier start, their reach maxima agree. -/
structure SharedReach (d j a l : Ω) : Prop where
  above : d < a
  below : a < j
  to_limit : Reach a j
  top : IsGreatest {u | Reach a u} l
  common : ∀ b, d < b → b < j → Reach b j → Reach b l

omit hreg in
theorem GuardLimit.shared : ∃ a l, SharedReach d j a l ∧ l ≤ t := by
  let T := {l | ∃ a, d < a ∧ a < j ∧ Reach a j ∧ IsGreatest {u | Reach a u} l}
  have X (z) (g : d < z) (b : z < j) (u) (R : Reach z u) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1
      (U.limit.1.trans g).le (b.le.trans D.bound)) R)
  obtain ⟨r,g,h,R⟩ := D.cofinal _ D.low
  obtain ⟨w,W⟩ := bounded_reach_top (X r g h)
  obtain ⟨l,⟨a,A,B,C',L⟩,Y⟩ := (@wellFounded_lt Ω _ _).has_min T ⟨w,r,g,h,R,W⟩
  refine ⟨_,_,⟨A,B,C',L,?_⟩,X _ A B _ L.1⟩
  intro b p q M
  obtain ⟨k,K⟩ := bounded_reach_top (X b p q)
  exact Reach.lower K.1 (q.le.trans (L.2 C')) (le_of_not_gt (Y _ ⟨_,p,q,M,K⟩))

omit U D hreg in
theorem SharedReach.sub (T : SharedReach d j a l) (G : a ≤ v)
    (b : v ≤ j) (R : Reach v w) : w ≤ l :=
  T.top.2 (reach_trans (T.to_limit.lower G b) R)

omit U hreg in
theorem GuardLimit.retop (T : SharedReach d j a l) (P : PosCopy s' b F f)
    (H : ∀ z ∈ F, z ≤ w) (K : ∀ z ∈ F, z < w → f z < j)
    (W : f w ≤ l) (J : j ≤ f w) :
    ∀ n x y, E n x y → On F n x y →
      E n (Function.update f w j ∘ x) (Function.update f w j ∘ y) := by
  classical
  let B := insert d ((F.filter (· < w)).image f)
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have L : B.max' m < j := by
    rcases Finset.mem_insert.mp (B.max'_mem m) with e|i
    · exact e.trans_lt D.low
    obtain ⟨z,p,u⟩ := Finset.mem_image.mp i
    obtain ⟨i,h⟩ := Finset.mem_filter.mp p
    exact u.symm.trans_lt (K _ i h)
  obtain ⟨r,g,h,R⟩ := D.cofinal _ L
  have A := (B.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  have Y := (T.common _ A h R).lower (h.le.trans J) W
  have Z : OrderOn F (Function.update f w r) := by
    intro z i u p b
    have c := b.trans_le (H _ p)
    rw [Function.update_of_ne c.ne]
    rcases (H _ p).eq_or_lt with rfl|v
    · rw [Function.update_self]
      exact (B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨i,c⟩)))).trans_lt g
    rw [Function.update_of_ne v.ne]
    exact P.mono _ i _ p b
  intro n x y e q
  have X := top_iff Z H q (show Reach (Function.update f w r w) j from
    by rw [Function.update_self]; exact R)
  have U' := top_iff Z H q (show Reach (Function.update f w r w) (f w) from
    by rw [Function.update_self]; exact Y)
  rw [Function.update_idem] at X
  rw [Function.update_idem,Function.update_eq_self] at U'
  exact X.mpr (U'.mp (P.keep _ _ _ e q))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.shared
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SharedReach.sub
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.retop
