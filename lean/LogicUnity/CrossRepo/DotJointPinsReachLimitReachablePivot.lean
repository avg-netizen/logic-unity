import LogicUnity.CrossRepo.DotJointPinsReachLimitFirstActualRemote
import LogicUnity.CrossRepo.DotJointPinsReachLimitSiteFreeBand
import LogicUnity.CrossRepo.JointPinsLaneThresholds

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitReachablePivot
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPastStabilizes DotJointPinsReachLimitPivot DotJointPinsReachLimitPlan
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d p q r t δ j v x : Ω}

/-- A last past input in the ancestor graph of the actual left
input. Later exterior past inputs are deliberately ignored. -/
structure ReachablePivot (d p x r : Ω) : Prop where
  low : p ≤ r
  high : r ≤ x
  reaches : Reach r x
  site : r = p ∨ PastInput d p r
  last : ∀ v, p < v → Reach v x → PastInput d p v → v ≤ r

include hreg in
/-- The greatest reachable past input exists. At an apparent
limit of distinct sources, the least past origin propagates
to cofinally many inputs and is closed at the limit. -/
theorem exists_reachable_pivot
    (U : QuietObstruction q d t δ) (J : EarlierSourceTests (o) d j t δ)
    (B : j ≤ t) (X : x < j) (A : ChainActive (o) d p) (R : Reach p x) :
    ∃ r, ReachablePivot d p x r := by
  classical
  let T := {v | p < v ∧ Reach v x ∧ PastInput d p v}
  by_cases H : T.Nonempty
  · let S := {a | ∀ v ∈ T, v ≤ a}
    have XX : x ∈ S := fun _ m => reach_le m.2.1
    obtain ⟨a,AA,Min⟩ := (@wellFounded_lt Ω _ _).has_min S ⟨x,XX⟩
    have AX := le_of_not_gt (Min _ XX)
    suffices Front : a ∈ T by
      exact ⟨a,Front.1.le,AX,Front.2.1,.inr Front.2.2,fun v p R P => AA _ ⟨p,R,P⟩⟩
    by_contra No
    have PA : p < a := by
      obtain ⟨v,m⟩ := H
      exact m.1.trans_le (AA _ m)
    have Cof (z) (Z : z < a) : ∃ v, z < v ∧ v < a ∧ v ∈ T := by
      have N : ¬∀ v ∈ T, v ≤ z := fun P => Min _ P Z
      push Not at N
      obtain ⟨v,m,G⟩ := N
      exact ⟨v,G,(AA _ m).lt_of_ne (fun E => No (E ▸ m)),m⟩
    have Rax : Reach a x := by
      have O := (botElem_le hreg p).trans_lt PA
      apply reach_of_ages hreg O AX
      intro z Z
      obtain ⟨v,L,V,M⟩ := Cof _ Z
      exact JointPinsLaneThresholds.E1_of_reach L V.le AX M.2.1
    let E := {b | b ≤ p ∧ ∃ v, v ∈ T ∧ PinnedFrom d b v}
    have NE : E.Nonempty := by
      obtain ⟨v,m⟩ := H
      obtain ⟨b,B,P⟩ := m.2.2
      exact ⟨b,B,v,m,P⟩
    obtain ⟨b,⟨BP,v,V,P⟩,Least⟩ := (@wellFounded_lt Ω _ _).has_min E NE
    have VA := (AA _ V).lt_of_ne (fun E => No (E ▸ V))
    have Tail (z) (Z : z < a) : ∃ u, z < u ∧ u < a ∧ PinnedFrom d b u := by
      obtain ⟨u,G,UA,T⟩ := Cof _ (max_lt Z VA)
      obtain ⟨b',B',P'⟩ := T.2.2
      have BB := le_of_not_gt (Least _ ⟨B',u,T,P'⟩)
      exact ⟨u,(le_max_left _ _).trans_lt G,UA,
        source_tail hreg P P' (B'.trans_lt V.1) ((le_max_right _ _).trans G.le) BB⟩
    have Mb := P.start hreg A BP V.1.le
    have Pin := cofinal_past_pin_targets_close hreg U J B (AX.trans_lt X) Mb Tail (BP.trans_lt PA)
    exact No ⟨PA,Rax,b,BP,Pin⟩
  exact ⟨p,le_rfl,reach_le R,R,.inl rfl,fun v P R Y => (H ⟨v,P,R,Y⟩).elim⟩

include hreg in
/-- In the reachable part of the band above r, earlier proper
origins cannot cross the pivot, even though past inputs in
irrelevant reach classes may lie arbitrarily high. -/
theorem reachable_pivot_origins_above
    (P : ReachablePivot d p x r) (L : r < v) (R : Reach v x)
    (Pin : PinnedFrom d b v) : r < b := by
  have Pb : p < b := lt_of_not_ge (fun H => L.not_ge (P.last _ (P.low.trans_lt L) R ⟨_,H,Pin⟩))
  apply lt_of_not_ge
  intro Br
  obtain ⟨z,Z,Q⟩ := P.site.resolve_left (Pb.trans_le Br).ne'
  rcases Br.eq_or_lt with rfl|Br
  · exact L.not_ge (P.last _ (P.low.trans_lt L) R ⟨z,Z,pinned_trans hreg Q Pin⟩)
  exact L.not_ge (P.last _ (P.low.trans_lt L) R ⟨z,Z,
    source_tail hreg Q Pin Br L.le (Z.trans Pb.le)⟩)

include hreg in
/-- Marker obligations only on actually reachable pivot
candidates cannot fail in a shared class. This makes the
outside-horizon alternative avoidable once row comparison
is formulated relative to its actual input graph. -/
theorem reachable_pivot_has_input_origin_band
    (P : ReachablePivot d p x r) :
    ∀ v, r < v → Reach v x → ∀ b, PinnedFrom d b v → r < b :=
  fun _ L R _ Pin => reachable_pivot_origins_above hreg P L R Pin

#print axioms exists_reachable_pivot
#print axioms reachable_pivot_origins_above
end LogicUnity.CrossRepo.DotJointPinsReachLimitReachablePivot
