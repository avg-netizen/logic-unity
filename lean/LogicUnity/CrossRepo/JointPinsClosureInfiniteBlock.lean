import LogicUnity.CrossRepo.JointPinsClosureTwoReaches

/-!
# Four points prevent lowering throughout the first infinite reach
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
variable (D : InfiniteBase hreg q d a p c t δ b r u w v j)
include D

theorem InfiniteBase.first_double (L : LayerEnd j k) (H : k ⋖ l)
    (g : u < z') (p : z' < l) (R : TwoReaches z') : z' = j := by
  rcases lt_trichotomy z' j with h|h|h
  · exact (D.finite _ g h R.infinite).elim
  · exact h
  rcases (H.le_of_lt p).eq_or_lt with e|e
  · subst z'
    obtain ⟨y,w',m,n,Q,W⟩ := R
    have T := (D.exact_limit hreg L H).2 (JointPinsCoreHardWalls.reach_trans Q W)
    exact (H.2 m (n.trans_le T)).elim
  obtain ⟨y,_,m,_,Q,_⟩ := R
  exact (((L.all _ e).resolve_left h.not_gt).no_reach h m Q).elim

theorem InfiniteBase.lock (L : LayerEnd j k) (H : k ⋖ l)
    (P : PosCopy s' d F f) (U : u ∈ F) (J : j ∈ F) (K : k ∈ F) (B : l ∈ F)
    (Y : u ≤ f u) : j ≤ f j ∧ k ≤ f k ∧ l ≤ f l := by
  have R := two_reaches_of_copy P J K B L.lt H.lt
    (show Reach j l from (D.exact_reach hreg L H).1) (D.limit_step hreg L H)
  have g := Y.trans_lt (P.mono _ U _ J D.roof.lt)
  have Q := le_of_not_gt fun h => D.finite _ g h R.infinite
  have r := Q.trans_lt (P.mono _ J _ K L.lt)
  have V : Reach (f k) (f l) := P.keep _ _ _
    (D.limit_step hreg L H) (fun _ _ => ⟨K,B⟩)
  have m := P.mono _ K _ B H.lt
  have T := le_of_not_gt fun h => ((L.all _ h).resolve_left r.not_gt).no_reach r m V
  exact ⟨Q,T,le_of_not_gt (H.2 (T.trans_lt m))⟩

theorem InfiniteBase.blocks (L : LayerEnd j k) (H : k ⋖ l) (g : u ≤ z') (p : z' ≤ l) :
    BlockThrough d u z' l := by
  classical
  rcases lt_or_ge z' j with h|h
  · exact (D.tested _ g h).enlarge (L.lt.le.trans H.le)
  have Q (x) (b : x = j ∨ x = k ∨ x = l) : BlockThrough d u x l := by
    let A : Finset Ω := {u,j,k,l}
    refine ⟨A,?_,?_⟩
    · intro z m
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl
      exacts [g.trans p,L.lt.le.trans H.le,H.le,le_rfl]
    intro F I s f P _ Y
    have T := D.lock hreg L H P (I (by simp [A])) (I (by simp [A])) (I (by simp [A]))
      (I (by simp [A])) Y
    rcases b with rfl|rfl|rfl
    exacts [T.1,T.2.1,T.2.2]
  rcases p.eq_or_lt with rfl|p
  · exact Q _ (.inr (.inr rfl))
  rcases (H.le_of_lt p).eq_or_lt with rfl|p
  · exact Q _ (.inr (.inl rfl))
  exact (Q _ (.inl rfl)).finite ((L.all _ p).resolve_left h.not_gt) (p.le.trans H.le)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.first_double
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.lock
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.blocks
