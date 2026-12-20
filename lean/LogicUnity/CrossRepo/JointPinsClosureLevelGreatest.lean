import LogicUnity.CrossRepo.JointPinsClosureShortLiftable

/-!
# Greatest descents when earlier activated roofs are levels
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


variable {P : Ω → Ω → Prop} {u : Ω}

theorem ProperBand.level_quiet (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (V : ∀ s < u, LevelActions a s) (R : r < u) (X : u ≤ c)
    (Z : ∀ z < u, ∃ w, z < w ∧ w < u) : QuietRoof q u := by
  have v := X.trans B.high
  have h := v.trans_lt U.base.bound
  intro n x y e Y i j g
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
  have S' : ShortMotions a u := fun _ _ _ z M g h W =>
    g.not_ge (((V z h) _ _ _ M g.le).blocks (W.param (M.lo.trans M.1)) M.hi.le)
  have Q := B.short_promote hreg U K M L N S' X R le_rfl (fun _ l => l.le)
    e Y j l T
  rcases l.eq_or_lt with s|s
  · exact (B.finite_touch hreg U e k j l ((e.shape.le _ j.le).trans (y'.le.trans X))
      (s ▸ FiniteLayer.base a) T).1
  exact (e.shape.le _ j.le).eq_or_lt.resolve_right fun D =>
    ((V w p).immediate hreg (Q.relative_motion e j s D) m).2 m (p.trans_eq Y.symm)

theorem ProperBand.level_cofinal (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages LevelActions q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b)
    (R : b ≤ u) (X : u ≤ c)
    (Z : ∀ z < u, ∃ w, z < w ∧ w < u ∧ AnyMotion (o) d w) :
    AnyMotion (o) d u := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have V : ∀ s < u, LevelActions a s := by
    intro s l p x y D h
    obtain ⟨w,g,l,Q⟩ := Z _ (h.trans_lt l)
    obtain ⟨r,j,v,H⟩ := Z _ l
    exact B.reflect_level hreg U K M H (v.le.trans X) Q j
      (D.lo.trans (D.1.trans (D.hi.trans g))) D (.inl (D.1.trans (D.hi.trans g)).le)
      (g.trans j).le
  obtain ⟨w,Q⟩ := N
  rcases lt_or_ge b u with g|g
  · obtain ⟨z,w⟩ := exists_covBy_of_noMaxOrder b
    obtain ⟨z',p,l,_⟩ := Z _ g
    have s := (le_of_not_gt (w.2 p)).trans_lt l
    have A := B.level_quiet hreg U K M L (Q.trim w) V s X
      (fun z k => by obtain ⟨w,g,h,_⟩ := Z z k; exact ⟨_,g,h⟩)
    have C' := U.limit.flat (X.trans B.high) U.base.bound A
    have e := M.1.trans (L.lt.trans g)
    exact C'.motion hreg ((U.limit.reach hreg U.lt.le).2.lower
      e.le (X.trans B.high)) M.lo le_rfl e Z
  exact ⟨_,le_antisymm R g ▸ Q⟩

theorem ProperBand.level_greatest (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages LevelActions q d t δ)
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
  refine T (B.level_cofinal hreg U K M L N g h ?_)
  intro z k
  have Q : ¬∀ w, AnyMotion (o) d w → w ≤ c → w ≤ z := fun D => H _ D k
  push Not at Q
  obtain ⟨w,W,l,m⟩ := Q
  exact ⟨_,m,(J _ W l).lt_of_ne (fun e => T (e ▸ W)),W⟩


end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.level_quiet
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.level_cofinal
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.level_greatest
