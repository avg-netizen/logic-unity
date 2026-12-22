import LogicUnity.CrossRepo.JointPinsClosureInputTest

/-!
# Guarding a pinned point relative to both lower origins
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

/-- A relative guard when the incoming pin b → j meets a point
without cofinal reach predecessors. The upper horizon l is variable. -/
structure TwinGuard (z d b j k l t δ : Ω) : Prop where
  moves : AnyMotion z d b
  pin : PinnedFrom d b j
  step : j ⋖ k
  high : k ≤ l
  reach : Reach j l
  bound : l ≤ t
  tail : GuardTail d b t δ
  stop : SpineStop d b
  clear : ClearLimits z d j
  gap : ¬ReachCofinal j j
  row : ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → y n ≤ l → i < n → j ≤ y i →
    Marked (Response n x y E E) (y n) d d → Marked (Response n x y E E) (y n) b b →
    Marked (Response n x y E E) (y n) j j ∧ ∀ m ≤ n, x m ≤ k → x m = y m

theorem SourceRow.twin (Y : SourceRow (o) d j t δ)
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d b) (P : PinnedFrom d b j)
    (W : j ⋖ k) (H : k ≤ l) (R : Reach j l) (B : l ≤ t)
    (T : GuardTail d b t δ) (C' : ClearLimits (o) d j) (G : ¬ReachCofinal j j) :
    TwinGuard (o) d b j k l t δ := by
  have A := T.cofinal
  have X := ClearLimits.spine_stop hreg (j:=b)
    (fun _ h => C' _ (h.trans P.lt)) U T.bound M A
  refine ⟨M,P,W,H,R,B,T,X,C',G,?_⟩
  intro n x y i e V s g D F
  have h := (e.shape.right _ _ s le_rfl).le.trans V
  obtain ⟨L,Q⟩ := (Y e ((V.trans B).trans_lt U.base.bound) s g
    (h.trans B) (R.lower g h) D).resolve_right (by
      intro E'
      obtain ⟨a,p,Z,N⟩ := E'.unmarked
      have a' := p.lt_of_ne fun u => G (u ▸ Z.cofinal)
      obtain rfl := C'.unique hreg le_rfl (P.active hreg M) P
        (Z.trim hreg a' (R.lower g h))
      exact N F)
  refine ⟨L.here,?_⟩
  intro m r a
  rcases le_or_gt (x m) j with z|z
  · exact Q _ r z
  exact marked_finite e L.here r (((FiniteLayer.base j).next W).lower z.le a)

theorem TwinGuard.direct (D : TwinGuard z' d b j k l t δ) : DirectPin b j k :=
  D.pin.pin.choose_spec.pull (reach_refl _) D.pin.lt D.step

theorem TwinGuard.le (D : TwinGuard z' d b j k l t δ) : j ≤ t := D.step.le.trans (D.high.trans D.bound)

variable (U : QuietObstruction q d t δ) (D : TwinGuard (botElem hreg) d b j k l t δ)
include hreg U D

theorem TwinGuard.fixed_bottom (P : PosCopy s' r F f)
    (L : d ∈ F) (A : b ∈ F) (C' : b ⋖ c) (H : c ∈ F) (X : f b = b)
    (W : d ≤ f d) : f d = d := by
  have g := D.pin.low
  have T := QuietObstruction.direct hreg U (D.moves.choose_spec.trim C')
    ((le_of_not_gt (C'.2 D.pin.lt)).trans D.le)
  have Y := T.map P L A H
  rw [X] at Y
  exact (W.eq_or_lt.resolve_right fun a => D.tail.no_cross hreg U Y a
    ((P.mono _ L _ A g).trans_eq X) (reach_refl _)).symm

omit U in
theorem TwinGuard.fixed_origin (P : PosCopy s' r F f)
    (A : b ∈ F) (J : j ∈ F) (K : k ∈ F) (H : j ≤ f j)
    (G : b ≤ f b) (L : f b ≤ k) : f b = b := by
  have T := D.direct.map P A J K
  have C' := T.cofinal (P.mono _ A _ J D.pin.lt)
  have X : f b < j := by
    refine lt_of_not_ge fun h => ?_
    rcases h.eq_or_lt with e|g
    · exact D.gap (e.symm ▸ C')
    exact C'.no_step ⟨_,((le_of_not_gt (D.step.2 g)).antisymm L) ▸ D.step⟩
  exact (G.eq_or_lt.resolve_right fun g => by
    have V := D.pin.trim hreg g (T.reach.lower X.le H)
    exact D.clear _ X (V.active hreg D.moves) C' ⟨_,V⟩).symm

theorem TwinGuard.immediate (W : DirectPin b v w) (g : b < v) (V : w ≤ t) : v ⋖ w := by
  have H := W.motion D.pin.low g
  have X := V.trans_lt U.base.bound
  have Z := H.hi.le.trans V
  have L := QuietObstruction.anchored hreg U le_rfl H X Z
  exact ((D.tail.dichotomy hreg U D.stop H.2 X (i:=1) (by decide)
    g.le Z W.reach L).resolve_left fun M =>
      g.ne (marked_finite H.2 M (i:=1) (by decide) (FiniteLayer.base b))).1

#print axioms SourceRow.twin
#print axioms TwinGuard.direct
#print axioms TwinGuard.fixed_bottom
#print axioms TwinGuard.fixed_origin
#print axioms TwinGuard.immediate

end LogicUnity.CrossRepo.JointPinsClosure
