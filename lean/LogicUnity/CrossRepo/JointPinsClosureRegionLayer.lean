import LogicUnity.CrossRepo.JointPinsClosureSimultaneous

/-!
# The finite reset at a limit of region starts

Cofinal region starts already align any row with a fixed proper
pin at their limit. No alignment at other pins in the interval
is needed for the simultaneous finite reset.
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


open JointPinsFiniteGapRigidity
variable {i : ℕ} {r : Ω}

theorem RegionLimit.pass (L : RegionLimit q d t c) (v : d ≤ t)
    (e : E n x y) (k : y n < c) (j : i < n) (z : y i = d) : x i = d := by
  refine le_antisymm ((e.shape.le _ j.le).trans_eq z) (le_of_not_gt ?_)
  intro h
  obtain ⟨b,w,g,_,T⟩ := L.2 _ h
  exact w.not_gt (T.over e k j (g.trans_eq z.symm) (z.le.trans v))

theorem RegionLimit.through (L : RegionLimit q d t c) (v : d ≤ t) :
    AnchorThrough d c := by
  classical
  intro n x y e k i j z F low
  let B := insert q (F.filter (· < d))
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have h : B.max' m < d := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun r => r.trans_lt L.1) (fun r => (Finset.mem_filter.mp r).2)
  obtain ⟨b,w,g,_,T⟩ := L.2 _ h
  obtain ⟨f,H,K⟩ := T.fixed _ _ _ e k i j (g.le.trans_eq z.symm)
    (z.le.trans v) F low
  refine ⟨f,H,?_⟩
  intro r t u
  rcases u.eq_or_lt with rfl|u
  · have a := (H.pin _ j.le (show y i ∈ F from z.symm ▸ t)).trans (L.pass v e k j z)
    rwa [z] at a
  exact K _ t ((B.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨t,u⟩))).trans w.le)

include hreg in
theorem RegionLimit.rigid (L : RegionLimit q d t c) (v : d < t) (w : t < c) :
    InputRigid (o) d := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,s⟩ := exists_covBy_of_noMaxOrder d
  have h := (le_of_not_gt (s.2 v)).trans_lt w
  intro a b M
  exact M.1.ne (L.pass v.le (M.trim s).2 h (i:=1) (by decide) rfl)

include hreg in
theorem RegionLimit.finite (L : RegionLimit q d t c)
    (V : ¬NearLayer d t) (w : t < c) : LongRigid (o) d := by
  have v := NearLayer.apart (NearLayer.of_le (le_refl d)) V
  have R := (L.reach hreg v.le).2
  exact ⟨L.rigid hreg v w,fun z m => R.lower m.le (NearLayer.apart (.inr m) V).le⟩

include hreg in
theorem RegionLimit.resets (L : RegionLimit q d t c)
    (V : ¬NearLayer d t) (w : t < c) : ResetsAt d c :=
  (L.through (NearLayer.apart (NearLayer.of_le (le_refl d)) V).le).reset
    hreg (L.finite hreg V w) le_rfl

include hreg in
theorem RegionLimit.no_finite (L : RegionLimit q d t c) (v : d < t)
    (w : t < c) (e : E n x y) (j : i < n)
    (l : d ≤ x i) (m : x i < y i) (u : y i < t) (s : t < y n) :
    ¬ NearLayer d (x i) := by
  intro h
  obtain ⟨r,T⟩ := h.resolve_left l.not_gt
  have R := (L.reach hreg v.le).2.lower l (m.trans u).le
  exact (finite_motion hreg e j m (L.rigid hreg v w) R T).1.2 u s

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RegionLimit.resets
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RegionLimit.no_finite
