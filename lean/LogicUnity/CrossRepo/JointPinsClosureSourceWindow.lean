import LogicUnity.CrossRepo.JointPinsClosureSourceChild

/-!
# A reach interval with arbitrary earlier pin origins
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

def EarlierSourceTests (z d j t δ : Ω) :=
  ∀ v < j, ¬Step v → ∀ u, ChainActive z d u → ReachParent u v →
    ∃ l, SourceChild z d u v t δ l

theorem EarlierSourceTests.plain (D : EarlierSourceTests (o) d j t δ) :
    PlainChildren (o) d j t δ := by
  intro v k X b M A N
  obtain ⟨_,T⟩ := D _ k X _ M A
  exact T.row.plain hreg N A.no_cofinal

/-- What the interval proof uses from the input families. -/
structure SourceSupply (z d j t δ : Ω) : Prop where
  guards : GoodLimits z d j t δ
  last_plain : ∀ b < j, AnyMotion z d b → ∀ v < j, ¬IncomingPin d v → LastAt b v
  last_step : ∀ ⦃b v c⦄, AnyMotion z d b → v ⋖ c → c ≤ j → LastAt b c
  pinned : ∀ ⦃b r v⦄, SpineTests d r b j → GuardTail d b t δ → AnyMotion z d b →
    PinnedFrom d b v → AnchoredBefore d r v j
  markers : ∀ ⦃p⦄, ChainActive z d p → ReachParent p j → SourceMarkers d p j

theorem PinInitial.supply (N : PinInitial (o) d j) (U : QuietObstruction q d t δ)
    (T : EarlierSourceTests (o) d j t δ) (B : j ≤ t) : SourceSupply (o) d j t δ := by
  have H := N.limits hreg U (T.plain hreg) B
  have G := H.clear hreg U
  exact ⟨H,fun _ l M _ h _ => N _ l M _ h,fun {_ _ _} => N.last_succ,
    fun {_ _ _} W D M => W.source_child hreg U D M G N,
    fun {_} Z _ {_ _} V C₀ {_ _ _ _} => V.mark hreg C₀ G N Z⟩

structure SourceWindow (z d p j t δ : Ω) : Prop where
  active : ChainActive z d p
  parent : ReachParent p j
  bound : j ≤ t
  supply : SourceSupply z d j t δ
  earlier : EarlierSourceTests z d j t δ

variable (U : QuietObstruction q d t δ) (D : SourceWindow (botElem hreg) d p j t δ)
include D

theorem SourceWindow.node (N : ¬Step v) (K : v < j)
    (L : ChainActive (o) d u) (A : ReachParent u v) (G : p ≤ u) :
    ∃ l, SourceChild (o) d u v t δ l ∧ l < j := by
  obtain ⟨l,T⟩ := D.earlier _ K N _ L A
  exact ⟨l,T,lt_of_not_ge fun h => D.parent.gap _ (G.trans_lt A.lt) K
    (Reach.lower T.top.1 K.le h)⟩

include U

theorem SourceWindow.clear : ClearLimits (o) d j :=
  D.supply.guards.clear hreg U

theorem SourceWindow.pivot (h : p < c) (b : c ≤ j)
    (N : ∀ a < j, AnyMotion (o) d a → LastAt a c) : ∃ r, SourcePivot d p c r :=
  (D.clear hreg U).pivot hreg N D.active h b (D.parent.reach.lower h.le b)

theorem SourceWindow.parent_row : SourceRow (o) d p t δ := by
  have K := D.parent.lt
  rcases D.active with e|H
  · subst p
    exact SourceRow.base U
  by_cases Q : ReachCofinal p p
  · exact (D.supply.guards _ K H Q).source_row hreg U H
      (fun _ h => D.clear hreg U _ (h.trans K))
  have g := H.choose_spec.1
  have R := (U.limit.reach hreg U.lt.le).2.lower g.le (K.le.trans D.bound)
  obtain ⟨u,G,A⟩ := reach_parent_of_gap hreg R g Q
  obtain ⟨_,T⟩ := D.earlier _ K (no_step_of_reach D.parent.reach K) _
    (ChainActive.before hreg (.inr H) A.reach G) A
  exact T.row

theorem SourceWindow.stop_active (G : p ≤ v) (K : v < j)
    (M : ChainActive (o) d v) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  rcases G.eq_or_lt with rfl|g
  · exact .base _ _ _
  have X := M.resolve_left (D.active.low.trans_lt g).ne'
  exact (D.clear hreg U).stop_active hreg U D.bound D.parent D.active.low X g K W Z

theorem SourceWindow.split (G : p ≤ v) (K : v < j) :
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
theorem SourceChild.relative (U : QuietObstruction q d t δ)
    (D : SourceChild (o) d p j t δ l) (G : d ≤ p)
    (N : ¬AnyMotion (o) d j) : RelativeBlock j l l := by
  have h := G.trans_lt D.parent.lt
  have T := D.row.ordinary hreg N h
  exact (T.control hreg U h N D.top.1 D.bound).last_test hreg
    ((botElem_le hreg _).trans_lt h) D.longer.le D.top

#print axioms EarlierSourceTests.plain
#print axioms SourceWindow.clear
#print axioms SourceWindow.parent_row
#print axioms SourceWindow.stop_active
#print axioms SourceWindow.split

end LogicUnity.CrossRepo.JointPinsClosure
