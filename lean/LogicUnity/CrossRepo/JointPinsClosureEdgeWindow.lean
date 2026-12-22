import LogicUnity.CrossRepo.JointPinsClosureEdgeChild

/-!
# Intervals in which strict pinned inputs are reach children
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

def EarlierEdgeTests (z d j t δ : Ω) :=
  ∀ v < j, ¬Step v → ∀ u, ChainActive z d u → ReachParent u v →
    ∃ l, EdgeChild z d u v t δ l

theorem EarlierEdgeTests.tail (D : EarlierEdgeTests (o) d j t δ)
    (B : j ≤ t) (K : v ≤ j) (M : AnyMotion (o) d v) (Q : ReachCofinal v v) :
    GuardTail d v t δ := by
  apply Q.guard_tail M.choose_spec.1 (K.trans B)
  intro a u b g A V R h
  have Y := ChainActive.before hreg (.inr M) (reach_trans V.reach R) (g.trans A.lt).le
  obtain ⟨_,T⟩ := D _ (h.trans_le K) (no_step_of_reach R h) _ Y V
  exact (T.test.resolve_right fun ⟨_,_,P,_⟩ => A.no_cofinal (P.cofinal V.lt)).1

theorem EarlierEdgeTests.rows (D : EarlierEdgeTests (o) d j t δ)
    (U : QuietObstruction q d t δ) (N : EarlierSiblings (o) d j) (B : j ≤ t)
    (v) (K : v < j) (X : ¬Step v) (M : ChainActive (o) d v) :
    SpineRow (o) d v t δ := by
  rcases M with rfl|H
  · exact (RowGuard.base U).spine_row _
  have g := H.choose_spec.1
  have V := K.le.trans B
  have R := (U.limit.reach hreg U.lt.le).2.lower g.le V
  by_cases Q : ReachCofinal v v
  · have I : EarlierSiblings (o) d v := fun _ h => N _ (h.trans K)
    exact (D.tail hreg B K.le H Q).spine hreg U H (I.spine_stop hreg U V H Q) (N _ K H)
  obtain ⟨u,G,A⟩ := reach_parent_of_gap hreg R g Q
  obtain ⟨_,T⟩ := D _ K X _ (ChainActive.before hreg (Or.inr H) A.reach G) A
  exact T.row

structure EdgeWindow (z d p j t δ : Ω) : Prop where
  active : ChainActive z d p
  parent : ReachParent p j
  bound : j ≤ t
  ends : EarlierSiblings z d j
  earlier : EarlierEdgeTests z d j t δ

variable (U : QuietObstruction q d t δ) (D : EdgeWindow (botElem hreg) d p j t δ)
include D

theorem EdgeWindow.node (N : ¬Step v) (K : v < j)
    (L : ChainActive (o) d u) (A : ReachParent u v) (G : p ≤ u) :
    ∃ l, EdgeChild (o) d u v t δ l ∧ l < j := by
  obtain ⟨l,T⟩ := D.earlier _ K N _ L A
  exact ⟨l,T,lt_of_not_ge fun h => D.parent.gap _ (G.trans_lt A.lt) K
    (Reach.lower T.top.1 K.le h)⟩

include U

theorem EdgeWindow.parent_row : SpineRow (o) d p t δ :=
  D.earlier.rows hreg U D.ends D.bound _ D.parent.lt
    (no_step_of_reach D.parent.reach D.parent.lt) D.active

theorem EdgeWindow.stop_active (G : p ≤ v) (K : v < j)
    (M : ChainActive (o) d v) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  rcases G.eq_or_lt with rfl|g
  · exact .base _ _ _
  have X := M.resolve_left (D.active.low.trans_lt g).ne'
  exact D.ends.stop_active hreg U D.bound D.active.low X g K W Z

theorem EdgeWindow.split (G : p ≤ v) (K : v < j) :
    ChainActive (o) d v ∨ ∃ u b, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u b ∧
      Reach b v ∧ ¬AnyMotion (o) d b := by
  have R := D.parent.reach.lower G K.le
  rcases G.eq_or_lt with rfl|g
  · exact Or.inl D.active
  by_cases N : AnyMotion (o) d v
  · exact Or.inl (Or.inr N)
  have h := D.active.low
  have L := (U.limit.reach hreg U.lt.le).2.lower (h.trans G) (K.le.trans D.bound)
  have nz : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨u,M⟩ := moving_maximum hreg nz L
  have Y : p ≤ u := D.active.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := (reach_le M.reaches).lt_of_ne fun e => N
    (e ▸ M.moves ((h.trans_lt g).trans_eq e.symm))
  obtain ⟨b,B,F,T⟩ := first_reaching X
  have V : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  exact Or.inr ⟨u,b,Y,V,⟨B,M.reaches.lower B.le (reach_le T),F⟩,T,
    fun Q => B.not_ge (M.greatest _ T Q)⟩

omit U D in
theorem EdgeChild.relative (U : QuietObstruction q d t δ)
    (D : EdgeChild (o) d p j t δ l) (G : d ≤ p)
    (N : ¬AnyMotion (o) d j) : RelativeBlock j l l := by
  have h := G.trans_lt D.parent.lt
  have T := D.row.ordinary hreg N h
  exact (T.control hreg U h N D.top.1 D.bound).last_test hreg
    ((botElem_le hreg _).trans_lt h) D.longer.le D.top

#print axioms EarlierEdgeTests.rows
#print axioms EdgeWindow.stop_active
#print axioms EdgeWindow.split
#print axioms EdgeChild.relative

end LogicUnity.CrossRepo.JointPinsClosure
