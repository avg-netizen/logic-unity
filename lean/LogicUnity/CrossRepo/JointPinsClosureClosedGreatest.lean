import LogicUnity.CrossRepo.JointPinsClosureClosedReflect

/-!
# Cofinal and greatest movers without a uniform finite bound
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

theorem ProperBand.closed_quiet (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (S' : ShortMotions a u)
    (I : ∀ l j k, Motion a l j k → k < u → k ⋖ l) (R : r < u) (X : u ≤ c)
    (Z : ∀ z < u, ∃ w, z < w ∧ w < u) : QuietRoof q u := by
  have v := X.trans B.high
  have h := v.trans_lt U.base.bound
  intro n' x y e Y i j g
  have y' := (e.shape.right _ _ j le_rfl).trans_eq Y
  have y := y'.le.trans v
  have k := Y.trans_lt h
  have z := (L.lt.trans (N.hi.trans R)).le.trans_eq Y.symm
  rcases lt_or_ge (x i) d with x'|x'
  · exact U.quiet _ _ _ e (M.1.le.trans z) k _ j g x'
  have W := row_system hreg e j M.lo
    ((U.limit.reach hreg U.lt.le).2.lower x' ((e.shape.le _ j.le).trans y))
  obtain ⟨w,m,p⟩ := Z _ y'
  have T := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) m (p.trans_eq Y.symm)
  rcases lt_or_ge (x i) a with l|l
  · exact (B.first.hold hreg e z k j x' l T).1
  have Q := B.short_promote hreg U K M L N S' X R le_rfl (fun _ l => l.le)
    e Y j l T
  rcases l.eq_or_lt with s|s
  · exact (B.finite_touch hreg U e k j l ((e.shape.le _ j.le).trans (y'.le.trans X))
      (s ▸ FiniteLayer.base a) T).1
  exact (e.shape.le _ j.le).eq_or_lt.resolve_right fun D =>
    (I _ _ _ (Q.relative_motion e j s D) y').2 m (p.trans_eq Y.symm)

theorem ProperBand.closed_cofinal (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages ClosedActions q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b)
    (R : b ≤ u) (X : u ≤ c)
    (Z : ∀ z < u, ∃ w, z < w ∧ w < u ∧ AnyMotion (o) d w) :
    AnyMotion (o) d u := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have V : ShortMotions a u := by
    intro s x y z D m p A
    obtain ⟨w,g,l',W⟩ := Z _ p
    obtain ⟨r,j',v,H⟩ := Z _ l'
    have q' := D.1.trans (D.hi.trans (m.trans g))
    exact B.closed_stop hreg U K M H (v.le.trans X) W j' (D.lo.trans q') D
      (.inl q'.le) m (g.trans j').le A
  have I (l j k : Ω) (D : Motion a l j k) (p : k < u) : k ⋖ l := by
    obtain ⟨w,g,l',W⟩ := Z _ p
    obtain ⟨r,j',v,H⟩ := Z _ l'
    have G := D.1.trans g
    have U' := D.lo.trans G
    refine immediate_from_limit hreg D (g.trans j') ?_ ?_
    · exact fun A => B.separate hreg U K M H (v.le.trans X) W j'
        (age_part hreg A g.le j'.le le_rfl)
    exact fun _ h E => B.closed_immediate hreg U K M H (v.le.trans X) W j' U' E (.inl G.le) h
  obtain ⟨w,Q⟩ := N
  rcases lt_or_ge b u with g|g
  · obtain ⟨z,w⟩ := exists_covBy_of_noMaxOrder b
    obtain ⟨z',p,l,_⟩ := Z _ g
    have s := (le_of_not_gt (w.2 p)).trans_lt l
    have A := B.closed_quiet hreg U K M L (Q.trim w) V I s X
      (fun z k => by obtain ⟨w,g,h,_⟩ := Z z k; exact ⟨_,g,h⟩)
    have C' := U.limit.flat (X.trans B.high) U.base.bound A
    have e := M.1.trans (L.lt.trans g)
    exact C'.motion hreg ((U.limit.reach hreg U.lt.le).2.lower
      e.le (X.trans B.high)) M.lo le_rfl e Z
  exact ⟨_,le_antisymm R g ▸ Q⟩

theorem ProperBand.closed_greatest (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages ClosedActions q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b) (v : b ≤ c) :
    ∃ u, b ≤ u ∧ u ≤ c ∧ AnyMotion (o) d u ∧
      ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ u := by
  classical
  let A := {x | ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ x}
  have Y : c ∈ A := fun _ _ h => h
  obtain ⟨u,J,H⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨_,Y⟩
  have g := J _ N v
  have h := le_of_not_gt (H _ Y)
  refine ⟨_,g,h,?_,J⟩
  by_contra T
  refine T (B.closed_cofinal hreg U K M L N g h ?_)
  intro z k
  have Q : ¬∀ w, AnyMotion (o) d w → w ≤ c → w ≤ z := fun D => H _ D k
  push Not at Q
  obtain ⟨w,W,l,m⟩ := Q
  exact ⟨_,m,(J _ W l).lt_of_ne (fun e => T (e ▸ W)),W⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.closed_quiet
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.closed_cofinal
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.closed_greatest
