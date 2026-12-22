import LogicUnity.CrossRepo.DotJointPinsReachLimitPivot
import LogicUnity.CrossRepo.DotJointPinsReachLimitHeight

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOrigins
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitHeight
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d v k a : Ω}

/-- Closure of the set of pin origins below a fixed image. The finite
response for a smaller origin is retopped along its genuine Reach edge. -/
theorem origins_closed (K : v ⋖ k) (A : a < v) (D : d < a)
    (H : ∀ x < a, ∃ b, x < b ∧ b < a ∧ PinnedFrom d b v) :
    PinnedFrom d a v := by
  classical
  refine ⟨D,A,k,unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact A.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [A.le,le_rfl]
  intro F LF
  let S := insert d (F.filter (· < a))
  have NE := Finset.insert_nonempty d (F.filter (· < a))
  have L : S.max' NE < a := (Finset.mem_insert.mp (S.max'_mem NE)).elim
    (fun e => e.trans_lt D) (fun e => (Finset.mem_filter.mp e).2)
  obtain ⟨b,G,B,P⟩ := H _ L
  have Y := P.pin.choose_spec.pull (reach_refl _) P.lt K
  let Q := insert v F
  have V : v ∈ Q := Finset.mem_insert_self _ _
  have I : F ⊆ Q := Finset.subset_insert _ _
  obtain ⟨f,C⟩ := Y.respond Q (fun z h => (Finset.mem_insert.mp h).elim
    (fun e => e.trans_lt K.lt) (LF _))
  have fv : f v = b := C.pin 0 (by decide) V
  have O : OrderOn F f := fun _ m _ n h => C.mono _ (I m) _ (I n) h
  have W (z) (m : z ∈ F) := K.le_of_lt (LF _ m)
  have FA : f v ≤ a := fv.trans_le B.le
  let g := Function.update f v a
  refine ⟨g,O.top W FA,?_,?_,?_,?_⟩
  · intro z m T
    have U := (S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,T⟩))).trans_lt G
    exact (Function.update_of_ne (T.trans A).ne _ _).trans (C.fix _ (I m) U)
  · intro i r m
    interval_cases i
    · exact Function.update_self ..
    exact (lt_irrefl k (LF _ m)).elim
  · intro z m
    rcases (W _ m).eq_or_lt with rfl|h
    · exact (show g _ = a from Function.update_self ..).trans_lt (A.trans K.lt)
    exact (show g z = f z from Function.update_of_ne h.ne _ _).trans_lt
      ((C.mono _ (I m) _ V h).trans (FA.trans_lt (A.trans K.lt)))
  intro n x y e m
  have R : Reach (f v) a := fv.symm ▸ P.reach.lower B.le A.le
  exact (top_iff O W m R).mpr (C.keep _ _ _ e (fun _ r => ⟨I (m _ r).1,I (m _ r).2⟩))

include hreg in
/-- Any earlier origin of a common image is an origin of the later
origin. This gives a linear ancestry, not merely a graph of tests. -/
theorem origin_of_origin (A : PinnedFrom d a v) (B : PinnedFrom d b v) (H : a < b) :
    PinnedFrom d a b := A.trim hreg H B.reach

theorem PinHeight.has_origin_set {n : ℕ} (H : PinHeight (o) d n v) :
    ∃ A : Finset Ω, A.card = n ∧ ∀ a ∈ A, PinnedFrom d a v := by
  classical
  induction H with
  | root M => exact ⟨∅,by simp,by simp⟩
  | @link n b v T P ih =>
    obtain ⟨A,C,H⟩ := ih
    have NA : b ∉ A := fun m => lt_irrefl b (H b m).lt
    refine ⟨insert b A,by rw [Finset.card_insert_of_notMem NA,C],?_⟩
    intro a m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact P
    exact pinned_trans hreg (H _ m) P

theorem pin_height_of_origin_set {n : ℕ} (A : Finset Ω) (AC : A.card = n)
    (M : AnyMotion (o) d v) (H : ∀ a ∈ A, PinnedFrom d a v) :
    PinHeight (o) d n v := by
  classical
  induction n generalizing v A with
  | zero => exact .root M
  | succ n ih =>
    have N : A.Nonempty := Finset.card_pos.mp (AC.symm ▸ Nat.succ_pos n)
    let a := A.max' N
    have m : a ∈ A := A.max'_mem N
    have T := H _ m
    have Ne (b) (B : b ∈ A.erase a) : b < a :=
      (A.le_max' _ (Finset.mem_of_mem_erase B)).lt_of_ne (Finset.ne_of_mem_erase B)
    have E : (A.erase a).card = n := by rw [Finset.card_erase_of_mem m,AC,Nat.succ_sub_one]
    exact .link (ih (A.erase a) E (T.above hreg M) (fun b m =>
      origin_of_origin hreg (H _ (Finset.mem_of_mem_erase m)) T (Ne _ m))) T

theorem pin_height_iff_origin_set {n : ℕ} (M : AnyMotion (o) d v) :
    PinHeight (o) d n v ↔ ∃ A : Finset Ω, A.card = n ∧ ∀ a ∈ A, PinnedFrom d a v :=
  ⟨PinHeight.has_origin_set hreg,fun ⟨A,E,H⟩ => pin_height_of_origin_set hreg A E M H⟩

#print axioms origins_closed
#print axioms origin_of_origin
#print axioms pin_height_iff_origin_set

end LogicUnity.CrossRepo.DotJointPinsReachLimitOrigins

