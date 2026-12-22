import LogicUnity.CrossRepo.JointPinsClosureTwinShield

/-!
# A response fixing both origins for rows with a protected output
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

variable (U : QuietObstruction q d t δ) (D : TwinGuard (botElem hreg) d b j k l t δ)
include hreg U D

theorem TwinGuard.response (e : E n x y) (h : k < y n) (V : y n ≤ l) (s : i < n)
    (g : j ≤ y i) (M : Marked (Response n x y E E) (y n) d d)
    (N : Marked (Response n x y E E) (y n) b b)
    (A : RootPin b k n x) (L : ∀ z ∈ F, z < y n) :
    ∃ f, PosCopy (x n) b F f ∧ f b = b ∧ k ≤ f k ∧
      ∀ i ≤ n, y i ∈ F → k < y i → f (y i) = x i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,p,u,w⟩ := A
  obtain ⟨c,C'⟩ := exists_covBy_of_noMaxOrder b
  have j' := D.step.lt.trans h
  have b' := D.pin.lt.trans j'
  have d' := D.pin.low.trans b'
  let G := {d,b,c,j,k,y r} ∪ F
  have U' (z) (a : z ∈ G) : z < y n := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with (rfl|rfl|rfl|rfl|rfl|rfl)|a
    exacts [d',b',(le_of_not_gt (C'.2 D.pin.lt)).trans_lt j',j',h,
      e.shape.right _ _ p le_rfl,L _ a]
  obtain ⟨a,H,_,t',R,Y,I,W,E',Z⟩ :=
    D.support hreg U (fun _ z => (U' _ z).le.trans V)
  have X := (V.trans D.bound).trans_lt U.base.bound
  have T := (e.shape.right _ _ s le_rfl).le.trans V
  have B := T.trans D.bound
  have O := reach_trans R (reach_trans D.pin.reach (D.reach.lower g T))
  obtain ⟨A₀,L₀,Q₀⟩ := (Y e X s (reach_le O) B O M).1
  obtain ⟨A₁,L₁,Q₁⟩ := (D.row e V s g M N).1
  obtain ⟨A₂,L₂,Q₂⟩ := N
  let H' := H ∪ (A₀ ∪ (A₁ ∪ A₂))
  have H₀ : H ⊆ H' := Finset.subset_union_left
  have Y' : G ⊆ H' := I.trans H₀
  obtain ⟨f,P,Q,fd⟩ := U.local_respond e X s (D.pin.low.le.trans (D.pin.lt.le.trans g)) B M
    H' (by
      intro z m
      simp only [H',Finset.mem_union] at m
      rcases m with m|m|m|m
      · exact (E' _ m).elim (U' _) (fun r => r.trans b')
      exacts [L₀ _ m,L₁ _ m,L₂ _ m])
  have fa := Q₀ _ _ P (fun _ m => by simp [H',m])
  have fj := Q₁ _ _ P (fun _ m => by simp [H',m])
  have fb := Q₂ _ _ P (fun _ m => by simp [H',m])
  have J : j ∈ H' := Y' (by simp [G])
  have K : k ∈ H' := Y' (by simp [G])
  have B' : b ∈ H' := Y' (by simp [G])
  have V' : y r ∈ H' := Y' (by simp [G])
  have fk := le_of_not_gt (D.step.2 (fj.trans_lt (Q.mono _ J _ K D.step.lt)))
  have hb : f b ≤ k := by
    have h' := (P.pin _ p.le V').le.trans w
    exact (u.trans (e.shape.le _ p.le)).eq_or_lt.elim
      (fun t => (congrArg f t).le.trans h') (fun t => (P.mono _ B' _ V' t).le.trans h')
  have eb := D.fixed_origin hreg Q B' J K fj fb hb
  have ed := D.fixed_bottom hreg U Q (Y' (by simp [G])) B' C' (Y' (by simp [G])) eb fd
  obtain ⟨f',P',E⟩ := Z (Q.restrict H₀) ed fa
    (fun _ m => (Q.bound _ (H₀ m)).le.trans ((e.shape.le _ le_rfl).trans V))
  have G' : F ⊆ G := Finset.subset_union_right
  have bk := D.pin.lt.le.trans D.step.le
  exact ⟨_,P'.restrict G',(E _ le_rfl).trans eb,fk.trans_eq (E _ bk).symm,
    fun _ l i h => (E _ (bk.trans h.le)).trans (P.pin _ l (Y' (G' i)))⟩

#print axioms TwinGuard.response

end LogicUnity.CrossRepo.JointPinsClosure
