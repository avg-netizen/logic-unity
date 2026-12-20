import LogicUnity.CrossRepo.JointPinsClosureWideCenter

/-!
# At most one strict reach predecessor per moving input in the open band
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
open JointPinsClosureOverlapWide
variable (D : WideOverlap hreg q d a p c t δ u w v l)
include D

theorem wide_unique (R : Reach u v) (g : a < j) (k : j < v) (Q : Reach j v) : j = u := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases lt_trichotomy j u with h|h|h
  · exact (wide_clear hreg D R h ((Q.lower h.le D.lt.le).param g)).elim
  · exact h
  obtain ⟨s,W⟩ := exists_covBy_of_noMaxOrder j
  have M := pull_reach hreg D.high Q (D.first.1.trans g) W
  exact (wide_no_age hreg D R W.le M (le_of_not_gt (W.2 k)) (Q.param h)).elim

theorem wide_levels (R : Reach u v) (M : Motion (o) z' d j) (g : u < j) (k : j < v) :
    ∃ s, z' ≤ s ∧ s < v ∧ PrefixLevel u s := by
  have L := le_of_not_gt ((D.stuck.immediate hreg M).2 k)
  exact missing_age hreg (g.trans M.hi) L (wide_no_age hreg D R le_rfl M L)

theorem wide_mark (R : Reach u v) (e : E n x y) (s : i < n)
    (h : u ≤ x i) (k : y i ≤ v)
    (M : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) u u := by
  classical
  obtain ⟨A,L,J⟩ := M
  let B := {d,a,u,y i} ∪ A
  have Y := h.trans (e.shape.le _ s.le)
  have Z := Y.trans_lt (e.shape.right _ _ s le_rfl)
  refine ⟨B,?_,?_⟩
  · intro z m
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [D.low.1.trans Z,D.age.lo.trans Z,Z,e.shape.right _ _ s le_rfl,L _ m]
  intro F f P I
  have X : d ∈ F := I (by simp [B])
  have V : a ∈ F := I (by simp [B])
  have U : u ∈ F := I (by simp [B])
  have G : y i ∈ F := I (by simp [B])
  have fd := J _ _ P (fun _ m => I (by simp [B,m]))
  have T : Reach (f a) (f (y i)) := P.keep _ _ _ (Reach.lower D.band.top.1
    (D.age.lo.le.trans Y) (k.trans D.inside)) (fun _ _ => ⟨V,G⟩)
  have H : Reach (f u) (f (y i)) := P.keep _ _ _ (R.lower Y k) (fun _ _ => ⟨U,G⟩)
  rw [P.pin _ s.le G] at H T
  have W := (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
  have fa : a ≤ f a := le_of_not_gt fun m =>
    W _ (fd.trans_lt (P.mono _ X _ V D.first.1)) m (T.lower m.le (D.age.lo.le.trans h))
  exact le_of_not_gt fun j =>
    wide_clear hreg D R j ((H.lower j.le h).param (fa.trans_lt (P.mono _ V _ U D.age.lo)))

omit D in
theorem ProperBand.unique_inputs (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (K : PriorWideDoubles q d t δ) : UniqueInputs hreg d a c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro u j v ⟨l,N⟩ k g y R
  obtain ⟨w,W⟩ := exists_covBy_of_noMaxOrder u
  have E : WideOverlap hreg q d a p c t δ u w v l :=
    ⟨B,U,K,M,pull_reach hreg N R (M.1.trans g) W,N,y,k,R.param g⟩
  exact wide_unique hreg E R

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.wide_unique
#print axioms LogicUnity.CrossRepo.JointPinsClosure.wide_levels
#print axioms LogicUnity.CrossRepo.JointPinsClosure.wide_mark
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.unique_inputs
