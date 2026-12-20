import LogicUnity.CrossRepo.JointPinsClosureMotionClear

/-!
# Last descents with tests through their successor

Separation suffices to control the old start under a positive
copy. When it is moved to or beyond the new start, the test of
the last input prevents its image from remaining in the interval.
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


variable {P : Ω → Ω → Prop}

def SpanTests (a r : Ω) :=
  ∀ z, a ≤ z → z ≤ r → RaisedTest a z r

theorem RaisedTest.pin (H : RaisedTest a (x i) r)
    (e : E n x y) (k : r < y n) (j : i ≤ n)
    (M : Marked (Response n x y E E) (y n) a a) : x i = y i := by
  classical
  obtain ⟨A,W,K⟩ := M
  obtain ⟨B,Y,T⟩ := H
  refine marked_finite e ⟨A ∪ B,fun _ m =>
    (Finset.mem_union.mp m).elim (W _) (fun h => (Y _ h).trans_lt k),?_⟩ j (FiniteLayer.base _)
  intro F f H Z
  exact T _ (fun _ m => Z (Finset.mem_union_right _ m)) _ (x 0) _
    ⟨H.mono,H.fix,H.bound,H.keep⟩ (K _ _ H (fun _ m => Z (Finset.mem_union_left _ m)))

structure TestedEndBand (q d a p c t δ b r : Ω) : Prop where
  band : ProperBand (o) d a p c t δ
  stuck : QuietObstruction q d t δ
  prior : ∃ P, PriorPassages P q d t δ
  first : Motion (o) p d a
  start : a < b
  tests : SpanTests a r
  step : b ⋖ r
  low : b ≤ c
  motion : Motion (o) r d b
  last : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ b

theorem TestedEndBand.le (D : TestedEndBand hreg q d a p c t δ b r) : a ≤ r :=
  D.start.le.trans D.step.le

theorem TestedEndBand.level (D : TestedEndBand hreg q d a p c t δ b r) :
    PrefixLevel a r :=
  (D.tests r (D.le hreg) le_rfl).lower.to_level (D.le hreg)

theorem TestedEndBand.guard (D : TestedEndBand hreg q d a p c t δ b r) :
    ∃ W : Finset Ω, (∀ z ∈ W, z ≤ r) ∧
      ∀ F, W ⊆ F → ∀ u f, PosCopy u d F f → f a ≤ c ∨ f b ≤ c →
        (f d = d → f a ≤ a) ∧ (a ≤ f d → r < f d) := by
  classical
  obtain ⟨P,K⟩ := D.prior
  obtain ⟨A,L,T⟩ := D.tests _ D.start.le D.step.le
  let W := insert (o) (insert d (insert a (insert b (insert r A))))
  refine ⟨W,?_,?_⟩
  · intro z m
    simp only [W,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m
    exacts [botElem_le hreg _,D.motion.1.le.trans D.step.le,D.le hreg,
      D.step.le,le_rfl,L _ m]
  intro F I u f H V
  have O : o ∈ F := I (by simp [W])
  have D' : d ∈ F := I (by simp [W])
  have X : a ∈ F := I (by simp [W])
  have Y : b ∈ F := I (by simp [W])
  have Z : r ∈ F := I (by simp [W])
  have B := D.band
  have M := D.motion.map H O D' Y Z
  rw [H.fix _ O D.first.lo] at M
  have G (h : a < f a) := by
    have fb : f b ≤ c := V.elim (fun l =>
      B.top.2 (JointPinsCoreHardWalls.reach_trans (Reach.lower B.top.1 h.le l)
        (show Reach (f a) (f b) from H.keep _ _ _ (Reach.lower B.top.1 D.start.le D.low)
          (fun _ _ => ⟨X,Y⟩)))) id
    exact And.intro fb
      (B.motion_guard hreg D.stuck K D.first D.motion D.low D.start H O D' X Y Z fb)
  constructor
  · exact fun h => le_of_not_gt fun l => l.not_ge ((G l).2.1 h)
  intro h
  have y := H.mono _ D' _ X D.first.1
  have x := h.trans_lt y
  have J := G x
  have fb := T _ (fun _ i => I (by simp [W,i])) _ _ _ H x.le
  have z := J.2.2.2 fb h
  have m := z.lt_of_ne (by
    intro e
    rw [←e] at M
    have n := moves_chain hreg ⟨_,D.motion⟩ ⟨_,M⟩
    exact M.1.not_ge (D.last _ n J.1))
  have w := le_of_not_gt (D.step.2 m)
  refine w.lt_of_ne ?_
  intro E'
  have C' : Reach (f d) (f a) := H.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower D.first.1.le B.first.bound.le)
    (fun _ _ => ⟨D',X⟩)
  exact JointPinsQFreeResetReduction.not_reach_of_covBy_lt (E' ▸ D.step) y C'

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedEndBand.guard
