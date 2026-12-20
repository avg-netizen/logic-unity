import LogicUnity.CrossRepo.JointPinsClosureFreeTail

/-!
# Rooted copies with a variable lower part

For the successor problem the lower part of an intermediate
response may move. We keep that lower map and restore just q and
its finite successors. This agrees with the simultaneous reset on
copies which already fix the lower part.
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


variable {F : Finset Ω} {f : Ω → Ω} {r : Ω}

noncomputable def tailReset (q : Ω) (f : Ω → Ω) (z : Ω) :=
  open Classical in if FiniteLayer q z then z else f z

omit [WellFoundedLT Ω] in
theorem tail_in (D : FiniteLayer q b) : tailReset q f b = b := if_pos D

omit [WellFoundedLT Ω] in
theorem tail_out (D : ¬FiniteLayer q b) : tailReset q f b = f b := if_neg D

omit [WellFoundedLT Ω] in
theorem tail_far (D : ¬NearLayer q b) : tailReset q f b = f b :=
  tail_out (fun h => D (.inr h))

omit [WellFoundedLT Ω] in
theorem tail_before (D : b < q) : tailReset q f b = f b :=
  tail_out (fun h => D.not_ge h.le)

structure RootMap (q a r : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop where
  copy : PosCopy a r F f
  closed : ClosePred F
  root : q ∈ F
  fixed : f q = q

theorem RootMap.lower (B : RootMap q a r F f) (m : b ∈ F) (k : FiniteLayer q b) : b ≤ f b :=
  B.closed.lower k m B.copy.mono B.fixed

theorem RootMap.before (B : RootMap q a r F f) (k : b ≤ q) :
    tailReset q f b = f b := by
  rcases k.eq_or_lt with rfl|k
  · exact (tail_in (FiniteLayer.base _)).trans B.fixed.symm
  exact tail_before k

theorem RootMap.mono (B : RootMap q a r F f) : OrderOn F (tailReset q f) := by
  intro x i y j l
  by_cases u : FiniteLayer q y
  · rw [tail_in u]
    rcases lt_or_ge x q with v|v
    · rw [tail_before v]
      exact ((B.copy.mono _ i _ B.root v).trans_eq B.fixed).trans_le u.le
    rw [tail_in (u.lower v l.le)]
    exact l
  rw [tail_out u]
  by_cases v : FiniteLayer q x
  · rw [tail_in v]
    exact (B.lower i v).trans_lt (B.copy.mono _ i _ j l)
  rw [tail_out v]
  exact B.copy.mono _ i _ j l

theorem RootMap.bound (B : RootMap q a r F f) (m : b ∈ F) : tailReset q f b < a := by
  by_cases k : FiniteLayer q b
  · rw [tail_in k]
    exact (B.lower m k).trans_lt (B.copy.bound _ m)
  rw [tail_out k]
  exact B.copy.bound _ m

theorem RootMap.reach (B : RootMap q a r F f) (m : b ∈ F) (R : Reach q b) :
    Reach q (f b) := by
  have U : Reach (f q) (f b) :=
    B.copy.keep _ _ _ R (fun _ _ => ⟨B.root,m⟩)
  rwa [B.fixed] at U

def RootReset (q a : Ω) :=
  ∀ r F f, RootMap q a r F f → PosCopy a r F (tailReset q f)

theorem RootReset.based (J : RootReset q a) : ResetsAt q a := by
  intro F f B
  have K := J q F f ⟨B.copy,B.closed,B.root,B.fixed⟩
  have H (z) (m : z ∈ F) : tailReset q f z = backTo q f z := by
    rcases lt_or_ge z q with k|k
    · exact (tail_before k).trans (B.before m k.le).symm
    by_cases d : FiniteLayer q z
    · exact (tail_in d).trans (back_low (.inr d)).symm
    exact (tail_out d).trans (back_high (fun b => d (b.resolve_left k.not_gt))).symm
  refine ⟨B.mono,fun _ _ l => back_low (.inl l),fun _ => B.bound,?_⟩
  intro n x y e m
  exact (K.keep _ _ _ e m).congr (fun _ j => H _ (m _ j).1) (fun _ j => H _ (m _ j).2)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootReset.based
