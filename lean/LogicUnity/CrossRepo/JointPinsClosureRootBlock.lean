import LogicUnity.CrossRepo.JointPinsClosureRootHigh

/-!
# Every protected moving base has a finite test at its reach maximum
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

theorem lower_of_unblocked (N : ¬BlockThrough d u j l) (W : ∀ z ∈ F, z ≤ l) :
    ∃ s f, PosCopy s d F f ∧ f d = d ∧ u ≤ f u ∧ f j < j := by
  by_contra! H
  refine N ⟨F,W,?_⟩
  intro G I s f P X Y
  exact H _ _ (P.restrict I) X Y

def EarlierLifts (d u j : Ω) :=
  ∀ z, u < z → z < j → AnyMotion (o) d z → ¬Step z → LiftableRoof u z

variable (D : ControlledBase hreg q d a p c t δ b r u w v j)
include D

theorem ControlledBase.extend (U : EarlierLifts hreg d u j) (R : Reach j l)
    (X : j < l) (H : l ⋖ s') (N : ¬BlockThrough d u j l) : Reach j s' := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder j
  have Z := le_of_not_gt (K.2 X)
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => X.le.trans H.le⟩,?_⟩
  intro F low
  let B := insert u (F.filter (· < j))
  have I : B.Nonempty := Finset.insert_nonempty _ _
  let z₀ := B.max' I
  have g₀ : u ≤ z₀ := B.le_max' _ (Finset.mem_insert_self _ _)
  have h₀ : z₀ < j := (Finset.mem_insert.mp (B.max'_mem I)).elim
    (fun e => e.trans_lt D.roof.lt) (fun p => (Finset.mem_filter.mp p).2)
  obtain ⟨z,v,h,A,L,T⟩ := D.tests _ g₀ h₀
  have g := g₀.trans v
  let G := {o,d,u,z,j,k,l} ∪ F
  have O : o ∈ G := by simp [G]
  have D' : d ∈ G := by simp [G]
  have Y : u ∈ G := by simp [G]
  have B' : z ∈ G := by simp [G]
  have J : j ∈ G := by simp [G]
  have K' : k ∈ G := by simp [G]
  have L' : l ∈ G := by simp [G]
  have W : F ⊆ G := fun _ m => by simp [G,m]
  have q := D.roof.lt.trans X
  have a := D.motion.1.trans q
  have b := D.first.lo.trans a
  have V (x) (m : x ∈ G) : x ≤ l := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [b.le,a.le,q.le,(h.trans X).le,X.le,Z,le_rfl,H.le_of_lt (low _ m)]
  have C' (x) (m : x ∈ G) (p : x < j) : x ≤ z := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [(D.first.lo.trans D.motion.1).le.trans g,D.motion.1.le.trans g,g,le_rfl,
      (lt_irrefl _ p).elim,(K.lt.not_gt p).elim,(X.not_gt p).elim,
      (B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,p⟩))).trans v]
  obtain ⟨s,f,P,fd,fu,fj⟩ := lower_of_unblocked N (F:=G ∪ A) (fun _ m =>
    (Finset.mem_union.mp m).elim (V _) (fun w => (L _ w).trans X.le))
  have fz := T _ Finset.subset_union_right _ _ P fd fu
  have Q := P.restrict (show G ⊆ G ∪ A from Finset.subset_union_left)
  obtain ⟨_,M⟩ := D.active
  have M' := (M.trim K).map Q O D' J K'
  rw [Q.fix _ O D.first.lo,fd] at M'
  have S' := D.stuck.immediate hreg M'
  have r := fu.trans_lt (Q.mono _ Y _ J D.roof.lt)
  have R' : Reach (f j) (f l) := Q.keep _ _ _ R (fun _ _ => ⟨J,L'⟩)
  have P' := U _ r fj ⟨_,M'⟩ (no_step_of_reach R' (Q.mono _ J _ L' X))
  have fl := lt_of_not_ge fun v => D.roof.zero _ r fj (R'.lower fj.le v)
  have E (x) (m : x ∈ G) : f x < j := (V _ m).eq_or_lt.elim
    (fun e => (congrArg f e).trans_lt fl) (fun g => (Q.mono _ m _ L' g).trans fl)
  refine ⟨restoreThrough z f,fun _ m _ n => restore_order Q.mono B' fz _ (W m) _ (W n),
    fun _ m p => if_pos (C' _ (W m) p),fun _ _ m => (lt_irrefl _ (low _ m)).elim,?_,?_⟩
  · intro x m
    rcases le_or_gt x z with y|y
    · exact (show restoreThrough z f x = x from if_pos y).trans_lt (y.trans_lt h)
    exact (show restoreThrough z f x = f x from if_neg y.not_ge).trans_lt (E _ (W m))
  exact fun _ _ _ e m => D.lower_all hreg K R Q B' J K' g h fz C' V P' S' E
    e (fun _ w => ⟨W (m _ w).1,W (m _ w).2⟩)

theorem ControlledBase.block (U : EarlierLifts hreg d u j) (X : j < l)
    (R : IsGreatest {z | Reach j z} l) : BlockThrough d u j l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s',H⟩ := exists_covBy_of_noMaxOrder l
  exact Classical.byContradiction fun N =>
    H.lt.not_ge (R.2 (D.extend hreg U R.1 X H N))

omit D in
theorem MovingBase.block (A : MovingBase hreg q d a p c t δ b r u w v j)
    (U : EarlierLifts hreg d u j) (X : j < l) (R : IsGreatest {z | Reach j z} l) :
    BlockThrough d u j l := (A.controlled hreg).block hreg U X R

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.block

#print axioms LogicUnity.CrossRepo.JointPinsClosure.lower_of_unblocked
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.extend
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.block
