import LogicUnity.CrossRepo.JointPinsClosureBeforeRestore

/-!
# Raising a fixed prefix through the nonmoving levels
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

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.raise (A : a < j) (J : j < u) (L : PrefixLevel a j)
    (e : E n x y) (V : y n < δ) (W : ∀ z < y n, z ≤ v)
    (k : j < x n) (T : FixThrough a n x y)
    (R : RestoreBelow (o) q d a j t δ v (x n)) : FixThrough j n x y := by
  classical
  obtain ⟨B,E'⟩ := D.stuck.base.out
  obtain ⟨C',s,Y⟩ := L
  have L : PrefixLevel a j := ⟨C',s,Y⟩
  intro F low
  let G := insert (o) (insert q (insert d (insert a (insert j (C' ∪ (B ∪ F))))))
  have U : F ⊆ G := fun _ h => by simp [G,h]
  have M : a ∈ G := by simp [G]
  have N : j ∈ G := by simp [G]
  have h := A
  have z := k.trans_le (e.shape.le _ le_rfl)
  have b' := D.first.1.trans (h.trans z)
  have q' := D.stuck.limit.1.trans b'
  have K : ∀ x ∈ G, x < y n := by
    intro x m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m|m|m
    exacts [D.first.lo.trans b',q',b',h.trans z,z,(s _ m).trans_lt z,
      (E'.1 _ m).trans_lt q',low _ m]
  obtain ⟨f,H,Z⟩ := T G K
  have Q : PosCopy (x n) a G f := ⟨H.mono,fun _ i l => Z _ i l.le,H.bound,H.keep⟩
  have v' := Y _ (fun _ i => by simp [G,i]) _ _ _ Q Z
  have P : WideCopy (o) q d j t δ (x n) G f :=
    ⟨⟨H.mono,fun _ i l => Z _ i (l.trans D.first.1).le,H.bound,H.keep⟩,by simp [G],
      by simp [G],by simp [G],N,v',fun _ m => (K _ m).trans V,
      B,E',fun _ i => by simp [G,i]⟩
  have I := (R G f P M Z (fun _ i => W _ (K _ i))).restrict U
  refine ⟨_,⟨I.mono,?_,?_,I.bound,I.keep⟩,fun _ _ l => if_pos l⟩
  · intro x i p
    by_cases g : x ≤ j
    · exact if_pos g
    exact (show restoreThrough j f x = f x from if_neg g).trans (H.fix _ (U i) p)
  intro i p m
  by_cases g : y i ≤ j
  · have l := p.lt_of_ne fun t => z.not_ge (t ▸ g)
    exact (show restoreThrough j f (y i) = y i from if_pos g).trans
      (D.lock hreg L J e T z l ((e.shape.le _ p).trans g)).symm
  exact (show restoreThrough j f (y i) = f (y i) from if_neg g).trans (H.pin _ p (U m))

theorem MovingInterval.restore (g : w < v) (A : a < j) (J : j < u) (L : PrefixLevel a j)
    (N : ¬AnyMotion (o) d j) (V : ∀ z < l, z ≤ v) :
    RestoreBelow (o) q d a j t δ v l := by
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    refine D.restore_one hreg g A J L N V ?_
    intro n x y e X Y k h
    have t' := (V _ h).trans_lt (D.upper.trans_lt D.stuck.base.bound)
    have K := (e.shape.le _ le_rfl).trans_lt h
    exact D.raise hreg A J L e t' (fun _ i => V _ (i.trans h)) k
      (through_head e (X.trans Y.symm) X.ge) (ih _ K (fun _ i => V _ (i.trans K)))

theorem MovingInterval.align (g : w < v) (e : E n x y) (V : y n < δ)
    (W : ∀ z < y n, z ≤ v) (k : u ≤ x n) (T : FixThrough a n x y) (h : j < u) :
    FixThrough j n x y := by
  obtain ⟨s,X,A,J,L,N⟩ := D.levels hreg h
  have H := D.raise hreg A J L e V W (J.trans_le k) T
    (D.restore hreg g A J L N (fun _ i => W _ (i.trans_le (e.shape.le _ le_rfl))))
  intro F low
  obtain ⟨f,P,Z⟩ := H F low
  exact ⟨f,P,fun _ i l => Z _ i (l.trans X)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.raise
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.restore
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.align
