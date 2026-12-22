import LogicUnity.CrossRepo.JointPinsClosureSourceStamp

/-!
# Selecting the last input of any earlier origin at a cut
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

/-- The source of a pin need not be the current parent. -/
def PastInput (d p v : Ω) := ∃ b, b ≤ p ∧ PinnedFrom d b v

structure SourcePivot (d p c r : Ω) : Prop where
  low : p ≤ r
  high : r < c
  site : r = p ∨ PastInput d p r
  last : ∀ w, p < w → w < c → PastInput d p w → w ≤ r

theorem PinnedFrom.start (P : PinnedFrom d b v) (M : ChainActive (o) d p)
    (g : b ≤ p) (k : p ≤ v) : AnyMotion (o) d b :=
  (M.before hreg (P.reach.lower g k) P.low.le).resolve_left P.low.ne'

theorem ClearLimits.compare (G : ClearLimits (o) d j)
    (M : ChainActive (o) d p) (K : p < j)
    (P : PinnedFrom d b v) (R : Reach p v)
    (Y : PinnedFrom d a w) (L : a ≤ p) (s : p < w) : a ≤ b := by
  apply le_of_not_gt
  intro r
  have V := Y.start hreg M L s.le
  have E := Y.reach.lower L s.le
  exact G _ (L.trans_lt K) V Y.cofinal ⟨_,P.trim hreg r (reach_trans E R)⟩

theorem ClearLimits.pivot (G : ClearLimits (o) d j) (N : ∀ a < j, AnyMotion (o) d a → LastAt a c)
    (M : ChainActive (o) d p) (H : p < c) (B : c ≤ j) (R : Reach p c) :
    ∃ r, SourcePivot d p c r := by
  by_cases T : ∃ v, p < v ∧ v < c ∧ PastInput d p v
  · obtain ⟨v,h,k,b,g,P⟩ := T
    have L := H.trans_le B
    have X := P.start hreg M g h.le
    obtain ⟨r,l,I,J,Q,V⟩ := (N _ (g.trans_lt L) X) _ _ P.lt k P.pin.choose_spec
    refine ⟨r,h.le.trans (V _ _ P.lt k P.pin.choose_spec),J,
      .inr ⟨b,g,P.low,I,_,Q⟩,?_⟩
    rintro w s u ⟨a,A,Y⟩
    obtain rfl := (G.compare hreg M L P (R.lower h.le k.le) Y A s).antisymm (G.compare hreg M L Y (R.lower s.le u.le) P g h)
    exact V _ _ Y.lt u Y.pin.choose_spec
  exact ⟨p,le_rfl,H,.inl rfl,fun _ h b Y => (T ⟨_,h,b,Y⟩).elim⟩

theorem SourcePivot.le (D : SourcePivot d p c r) (H : SourcePivot d p c v) : r ≤ v := by
  rcases D.low.eq_or_lt with rfl|g
  · exact H.low
  exact H.last _ g D.high (D.site.resolve_left g.ne')

theorem SourcePivot.unique (D : SourcePivot d p c r) (H : SourcePivot d p c v) : r = v :=
  (D.le H).antisymm (H.le D)

theorem SourcePivot.active (D : SourcePivot d p c r) (M : ChainActive (o) d p) :
    ChainActive (o) d r := by
  rcases D.site with rfl|⟨_,g,P⟩
  · exact M
  exact .inr (P.active hreg (P.start hreg M g D.low))

/-- A source of a later pinned input is either no higher than p
or strictly above r. The first case is excluded by maximality. -/
theorem SourcePivot.source (D : SourcePivot d p c r)
    (G : ClearLimits (o) d j) (M : ChainActive (o) d p) (B : c ≤ j)
    (P : PinnedFrom d b v) (h : r < v) (k : v < c) : r < b := by
  have H : p < b := lt_of_not_ge fun z => h.not_ge (D.last _ (D.low.trans_lt h) k ⟨_,z,P⟩)
  apply lt_of_not_ge
  intro Y
  obtain ⟨a,L,Q⟩ := D.site.resolve_left (H.trans_le Y).ne'
  have T := P.reach.lower Y h.le
  have V := (D.active hreg M).before hreg T P.low.le
  exact G _ (Y.trans_lt (D.high.trans_le B)) (V.resolve_left P.low.ne')
    P.cofinal ⟨_,Q.trim hreg (L.trans_lt H) T⟩

theorem SourcePivot.change_parent (D : SourcePivot d p c r)
    (G : ClearLimits (o) d j) (M : ChainActive (o) d p) (B : c ≤ j)
    (L : p ≤ u) (H : u ≤ r) (K : r < v) (Y : v ≤ c) : SourcePivot d u v r := by
  refine ⟨H,K,?_,?_⟩
  · rcases D.site with rfl|⟨a,g,Q⟩
    · exact .inl (H.antisymm L).symm
    exact .inr ⟨a,g.trans L,Q⟩
  rintro a _ k ⟨b,g,P⟩
  exact le_of_not_gt fun h => (g.trans H).not_gt (D.source hreg G M B P h (k.trans_le Y))

#print axioms ClearLimits.pivot
#print axioms SourcePivot.source
#print axioms SourcePivot.change_parent

end LogicUnity.CrossRepo.JointPinsClosure
