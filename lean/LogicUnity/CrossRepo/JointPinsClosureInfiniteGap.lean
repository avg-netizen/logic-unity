import LogicUnity.CrossRepo.JointPinsClosureInfiniteBlock

/-!
# The first infinite block is insufficient to break the restart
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

open JointPinsClosureOverlapWide

theorem InfiniteBase.exit (D : InfiniteBase hreg q d a p c t δ b r u w v j)
    (L : LayerEnd j k) (H : k ⋖ l)
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j) :
    ∃ m, ShieldedExit hreg q d a p c t δ b r u w v j l m := by
  obtain ⟨m,M⟩ := D.active
  have V := D.capped hreg (show Reach j l from (D.exact_reach hreg L H).1)
  have G := D.roof.lt
  have K := le_of_not_gt ((D.stuck.immediate hreg M).2 (L.lt.trans H.lt))
  refine ⟨_,D.double_exit hreg G M J K V
    ((D.blocks hreg L H (G.le.trans (L.lt.le.trans H.le)) le_rfl).level
      D.motion.1 (G.le.trans (L.lt.le.trans H.le)))
    (fun _ g h => D.blocks hreg L H g h.le) ?_⟩
  intro x g h R
  exact (D.first_double hreg L H g h R).symm ▸ D.active

theorem InfiniteBase.beyond (D : InfiniteBase hreg q d a p c t δ b r u w v j)
    (L : LayerEnd j k) (H : k ⋖ l)
    (A : ∀ z, HasShields hreg q d a p c t δ b r z → z ≤ u) (N : ¬WideDoubled d t δ) :
    ∃ z, l < z ∧ z ≤ v ∧ AnyMotion (o) d z := by
  by_contra! B
  have T (z) (M : AnyMotion (o) d z) (V : z ≤ v) : z ≤ j := by
    refine le_of_not_gt fun h => D.stationary hreg h (Reach.lower
      (show Reach j l from (D.exact_reach hreg L H).1) h.le ?_) M
    exact le_of_not_gt fun g => B _ g V M
  obtain ⟨_,P⟩ := D.exit hreg L H T
  exact N (P.forces_wide hreg A)

theorem infinite_base_in_gap (gap : S < C) :
    ∃ q d a p c t δ b r u w v j k l, δ ≤ S ∧ LeastObstructionBound δ ∧
      ¬WideDoubled d t δ ∧ InfiniteBase hreg q d a p c t δ b r u w v j ∧
      Reach u j ∧ LayerEnd j k ∧ k ⋖ l ∧
      IsGreatest {z | Reach j z} l ∧ IsGreatest {z | Reach k z} l ∧
      PrefixLevel u l ∧ (∀ z, j < z → z ≤ l → ¬AnyMotion (o) d z) ∧
      ∃ z, l < z ∧ z ≤ v ∧ AnyMotion (o) d z := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := first_unwide hreg V.minimal V.base e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨b,r,x,w,z,y,D,A⟩ := B.infinite_of_failure hreg U M J K N
  obtain ⟨k,_,L⟩ := D.limit_above hreg
  obtain ⟨l,H⟩ := exists_covBy_of_noMaxOrder k
  have Y := D.roof.lt.le.trans (L.lt.le.trans H.le)
  have R := D.exact_reach hreg L H
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,J,N,D,D.reached hreg,L,H,R,
    D.exact_limit hreg L H,(D.blocks hreg L H Y le_rfl).level D.motion.1 Y,
    fun _ g p => D.stationary hreg g (Reach.lower R.1 g.le p),D.beyond hreg L H A N⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.exit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.beyond
#print axioms LogicUnity.CrossRepo.JointPinsClosure.infinite_base_in_gap
