import LogicUnity.CrossRepo.JointPinsClosureClusterFirstPin
import LogicUnity.CrossRepo.JointPinsClosureClusterCap

/-!
# Recovering a finite lower bound at an isolated moving accumulation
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
variable (T : ClusterTests d p j c) (M : AnyMotion (botElem hreg) d j)
include U D T M hreg

theorem ClusterTests.isolated_direct (N : IsolatedCluster (o) d j) (H : DirectPin j w k)
    (h : j < w) (K : w ⋖ k) : ClusterBound d p j j c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,B⟩ := exists_covBy_of_noMaxOrder j
  have X := le_of_not_gt (B.2 h)
  have Z := T.low (D.direct_reach hreg U M H h K)
  have g := T.base.trans_lt T.smaller
  obtain ⟨z,v,N⟩ := N
  obtain ⟨u,H₁,U₁,R₁⟩ := D.cofinal _ (max_lt T.smaller v)
  obtain ⟨_,I₁,A₁,B₁,Q₁⟩ := T.earlier _ ((le_max_left _ _).trans_lt H₁) U₁ R₁
  let G : Finset Ω := {o,d,p,j,r,w,k,u} ∪ A₁
  refine ⟨G,?_,?_⟩
  · intro z m
    have V := K.lt.trans Z
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [(botElem_le hreg _).trans_lt Z,g.trans (h.trans V),T.smaller.trans (h.trans V),
      h.trans V,X.trans_lt V,V,Z,U₁.trans (h.trans V),(B₁ _ m).trans_lt I₁]
  intro F s f I P A Y
  apply le_of_not_gt
  intro L
  have W : w ∈ F := I (by simp [G])
  have R : r ∈ F := I (by simp [G])
  have E' : j ∈ F := I (by simp [G])
  have O : o ∈ F := I (by simp [G])
  have p' : p ∈ F := I (by simp [G])
  have Q := H.map P E' W (I (by simp [G]))
  have m := P.mono _ E' _ W h
  have V := U.base.top.2 (reach_trans
    (Reach.lower U.base.top.1 (U.limit.1.trans_le T.base |>.trans_le
      (Y.trans (P.mono _ p' _ E' T.smaller).le)).le (L.le.trans D.bound)) Q.reach)
  have V' := X.eq_or_lt.elim (fun e => (congrArg f e).le.trans V)
    (fun v => (P.mono _ R _ W v).le.trans V)
  have M' := (M.choose_spec.trim B).map P O (I (by simp [G])) E' R
  rw [P.fix _ O M.choose_spec.lo] at M'
  have a := Y.trans_lt (P.mono _ p' _ E' T.smaller)
  have S' := D.rows _ T.base T.smaller T.path _ (reach_refl _)
  have b := V'.trans_lt U.base.bound
  have U' := S' M'.2 b (i:=1) (by decide) a.le L.le
    (T.path.lower a.le L.le)
  have D' := (QuietObstruction.exceptional hreg U M'.2 b (i:=1) (by decide)
    (T.base.trans a.le) (L.le.trans D.bound) (fun z => M'.1.ne
      ((U' z).2 1 (by decide) A))).motion
  have fU := Q₁ (fun _ i => I (by simp [G,i])) P A Y
  exact N _ (((le_max_right _ _).trans_lt H₁).trans_le fU |>.trans
    (P.mono _ (I (by simp [G])) _ E' U₁)) L ⟨_,D'⟩ (Q.cofinal m)

theorem ClusterTests.isolated_anchor (N : IsolatedCluster (o) d j) : AnchoredBefore d p j c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have X (v) (R : Reach j v) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D.low).le D.bound) R)
  obtain ⟨v,V⟩ := bounded_reach_top X
  obtain ⟨w,⟨h,Y⟩,Z⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | j ≤ w ∧ ClusterBound d p j w c}
    ⟨v,reach_le V.1,T.at_end hreg U D M V⟩
  have B := le_of_not_gt (Z _ ⟨reach_le V.1,T.at_end hreg U D M V⟩)
  refine ClusterBound.anchor ?_ (T.low (reach_refl j))
  rcases h.eq_or_lt with rfl|h
  · exact Y
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder w
  have H := T.first_pin hreg U D M (Reach.lower V.1 h.le B) h K Y
    (fun _ g q b => Z _ ⟨g,b⟩ q)
  exact T.isolated_direct hreg U D M N H h K

theorem ClusterTests.by_direct (_J : LeastObstructionBound δ)
    (N : NoMovingCluster (o) d j) (H : DirectPin j w k)
    (h : j < w) (K : w ⋖ k) : ClusterBound d p j j c :=
  T.isolated_direct hreg U D M (N.isolated D.low) H h K

theorem ClusterTests.anchor (_J : LeastObstructionBound δ)
    (N : NoMovingCluster (o) d j) : AnchoredBefore d p j c :=
  T.isolated_anchor hreg U D M (N.isolated D.low)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.isolated_direct
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.isolated_anchor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.by_direct
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.anchor
