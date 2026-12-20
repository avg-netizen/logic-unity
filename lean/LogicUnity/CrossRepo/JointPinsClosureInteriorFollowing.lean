import LogicUnity.CrossRepo.JointPinsClosureInteriorLiftable

/-!
# Following a relative level with an endpoint exception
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


variable {u w v z' : Ω}

theorem ProperBand.interior_greatest_before (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages InteriorFree q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b) (v : b ≤ w) (s : w ≤ c) :
    ∃ u, b ≤ u ∧ u ≤ w ∧ AnyMotion (o) d u ∧
      ∀ z, AnyMotion (o) d z → z ≤ w → z ≤ u := by
  classical
  let A := {x | ∀ z, AnyMotion (o) d z → z ≤ w → z ≤ x}
  have Y : w ∈ A := fun _ _ h => h
  obtain ⟨u,J,H⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨_,Y⟩
  have g := J _ N v
  have h := le_of_not_gt (H _ Y)
  refine ⟨_,g,h,?_,J⟩
  by_contra T
  refine T (B.interior_cofinal hreg U K M L N (L.lt.trans_le g) (h.trans s) ?_).2
  intro z k
  have Q : ¬∀ r, AnyMotion (o) d r → r ≤ w → r ≤ z := fun D => H _ D k
  push Not at Q
  obtain ⟨w,W,l,m⟩ := Q
  exact ⟨_,m,(J _ W l).lt_of_ne (fun e => T (e ▸ W)),W⟩

theorem ProperBand.interior_following (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages InteriorFree q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c)
    (W : AnyMotion (o) d w) (g : b ≤ w)
    (A : Age a w v) (T : PrefixLevel a v) (h : v < u) :
    ∃ s z, (s = v ∨ v ⋖ s ∧ AnyMotion (o) d v) ∧ s ⋖ z ∧
      z ≤ u ∧ AnyMotion (o) d z := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have y := g.trans A.le
  have X : ∃ s, (s = v ∨ v ⋖ s ∧ AnyMotion (o) d v) ∧ s < u ∧
      PrefixLevel a s ∧ ¬AnyMotion (o) d s := by
    by_cases J : AnyMotion (o) d v
    · obtain ⟨s,e⟩ := exists_covBy_of_noMaxOrder v
      have G := le_of_not_gt (e.2 h)
      have Z : ¬AnyMotion (o) d s := by
        rintro ⟨_,D⟩
        obtain ⟨_,V⟩ := J
        exact V.1.ne (U.quiet_at hreg D ((G.trans k).trans B.high) _ _ _ (V.trim e).2
          rfl 1 (by decide) U.limit.1.le)
      exact ⟨s,.inr ⟨e,J⟩,G.lt_of_ne (fun m => Z (m.symm ▸ R)),T.next e,Z⟩
    exact ⟨v,.inl rfl,h,T,J⟩
  obtain ⟨s,H,j,T',Z⟩ := X
  have Y : v ≤ s := H.elim Eq.ge (fun t => t.1.le)
  have s' := (y.trans Y).lt_of_ne (fun E => Z ⟨_,E ▸ N⟩)
  obtain ⟨z,E⟩ := exists_covBy_of_noMaxOrder s
  have G := le_of_not_gt (E.2 j)
  have q' := (le_of_not_gt ((U.immediate hreg N).2 s')).trans_lt E.lt
  obtain ⟨w',W'⟩ := exists_covBy_of_noMaxOrder w
  have F' := B.interior_earlier hreg U K M R k W (A.le.trans_lt h) (L.lt.trans_le g) W'
  have Y' : InteriorFree a v :=
    (show InteriorFree a w from fun _ _ _ D l => F' _ _ _ D (l.trans W'.lt)).transport A
  have F : InteriorFree a s := by
    rcases H with rfl|⟨G,V⟩
    · exact Y'
    intro t x y D j
    rcases (G.le_of_lt j).eq_or_lt with i|i
    · obtain ⟨_,V⟩ := V
      exact D.1.ne (U.quiet_at hreg V ((h.le.trans k).trans B.high) _ _ _ D.2 i 1 (by decide)
        (U.limit.1.trans (M.1.trans D.lo)).le)
    exact Y' _ _ _ D i
  have V := B.interior_liftable hreg U K M L N F (G.trans k) q' E T' Z
  have t := V.terminal (Reach.lower B.top.1 (V.lt.le.trans G) k) G
  obtain ⟨_,J⟩ := R
  exact ⟨s,z,H,E,G,t.pull_motion hreg G J (M.1.trans V.lt)⟩


end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.interior_greatest_before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.interior_following
