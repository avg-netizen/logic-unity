import LogicUnity.CrossRepo.JointPinsClosureClusterPin

/-!
# Direct pins, arbitrary smaller anchors and the immediate roof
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

theorem DirectPin.reach (D : DirectPin j w k) : Reach j w :=
  E.restrict D (φ:=fun _ => 0) (by omega) rfl (by decide)

theorem DirectPin.map (D : DirectPin j w k) (P : PosCopy s' b F f)
    (J : j ∈ F) (W : w ∈ F) (K : k ∈ F) : DirectPin (f j) (f w) (f k) := by
  have X := P.keep _ _ _ D (by
    intro a l
    interval_cases a
    exacts [⟨J,W⟩,⟨K,K⟩])
  exact X.congr (by intro a l; interval_cases a <;> rfl)
    (by intro a l; interval_cases a <;> rfl)

theorem DirectPin.universal (D : DirectPin j (y i) (y n))
    (sh : Shape n x y) (B : y i ⋖ y n) (s : i < n)
    (g : j ≤ x i) (h : x 0 ≤ j)
    (prior : ∀ r < n, r ≠ i → x r = y r ∧ y r < j) : E n x y := by
  classical
  have H := g.trans (sh.le _ s.le)
  have X := D.reach.lower g (sh.le _ s.le)
  refine unfold_E.mpr ⟨sh,?_⟩
  intro F L
  let G := insert (y i) F
  have Y : y i ∈ G := Finset.mem_insert_self _ _
  have Z : F ⊆ G := Finset.subset_insert _ _
  obtain ⟨f,Q⟩ := E.respond D G (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [B.lt,L _ m])
  have P : PosCopy (y n) j G f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  have A := P.restrict Z
  have T : f (y i) = j := Q.pin 0 (by decide) Y
  have K (z) (m : z ∈ F) (e : z < j) : Function.update f (y i) (x i) z = z :=
    (Function.update_of_ne (e.trans_le H).ne _ _).trans (A.fix _ m e)
  have V (z) (m : z ∈ F) := B.le_of_lt (L _ m)
  have O : OrderOn F f := A.mono
  refine ⟨Function.update f (y i) (x i), O.top V (T.le.trans g), fun _ m v =>
    K _ m (v.trans_le h), ?_, ?_, ?_⟩
  · intro r b z
    have b' := b.lt_of_ne fun e => (L _ z).ne (congrArg y e)
    by_cases p : r = i
    · subst r
      exact Function.update_self ..
    obtain ⟨a,l⟩ := prior _ b' p
    exact (K _ z l).trans a.symm
  · intro z m
    rcases (V _ m).eq_or_lt with e|e
    · rw [e,Function.update_self]
      exact sh.left _ _ s le_rfl
    rw [Function.update_of_ne e.ne]
    exact ((P.mono _ (Z m) _ Y e).trans_eq T).trans_le
      (g.trans (sh.left _ _ s le_rfl).le)
  intro m a b e r
  exact (top_iff O V r (show Reach (f (y i)) (x i) from T.symm ▸ X)).mpr
    (A.keep _ _ _ e r)

theorem DirectPin.motion (D : DirectPin j w k) (L : d < j) (G : j < w) :
    Motion d k j w := by
  refine ⟨G,unfold_E.mpr ⟨trip_shape L G.le (E.shape D |>.right 0 1 (by decide) le_rfl),?_⟩⟩
  intro F K
  obtain ⟨f,Q⟩ := E.respond D F K
  refine ⟨f,Q.mono,fun _ m g => Q.fix _ m (g.trans L),?_,Q.bound,Q.keep⟩
  intro i h m
  interval_cases i
  exacts [Q.fix _ m L,Q.pin 0 (by decide) m,(lt_irrefl k (K _ m)).elim]

theorem QuietObstruction.direct (U : QuietObstruction q d t δ)
    (M : Motion (o) k d w) (V : k ≤ t) : DirectPin d w k := by
  apply U.universal hreg (i:=0) _ M V (by decide) le_rfl le_rfl
  · intro a b g
    omega
  refine ⟨?_,?_,?_⟩
  · intro i j a b
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact M.1.trans M.hi
  · intro i j a b
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact M.hi
  intro i h
  interval_cases i
  exacts [M.1.le,le_rfl]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.DirectPin.reach
#print axioms LogicUnity.CrossRepo.JointPinsClosure.DirectPin.map
#print axioms LogicUnity.CrossRepo.JointPinsClosure.DirectPin.universal
#print axioms LogicUnity.CrossRepo.JointPinsClosure.DirectPin.motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietObstruction.direct
