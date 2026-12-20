import LogicUnity.CrossRepo.JointPinsClosureMarkerCompress

/-!
# Finite successor movement has an immediate roof

For a rigid q, a moved proper source reached from q and finitely
many successors above it can only occur immediately before the
roof. One may compress everything before that input below q,
including all preceding proper sources. No condition on earlier
reaching points is needed.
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
variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

omit [WellFoundedLT Ω] in
theorem through_steps (H : IterSucc m q b)
    (O : OrderOn F f) (L : ∀ z, q ≤ z → z ≤ b → z ∈ F)
    (k : q ≤ f q) : b ≤ f b := by
  induction m generalizing b with
  | zero =>
    obtain rfl := iterSucc_zero.mp H
    exact k
  | succ m ih =>
    obtain ⟨u,J,w⟩ := H
    have l := iterSucc_le J
    have A := ih J (fun _ i j => L _ i (j.trans w.le))
    exact le_of_not_gt (w.2 (A.trans_lt (O _ (L _ l w.le)
      _ (L _ (l.trans w.le) le_rfl) w.lt)))

theorem finite_unmarked (e : E n x y) (j : i < n) (k : x i < y i)
    (U : IterSucc m q (x i)) : ¬Marked (Response n x y E E) (y n) q q := by
  classical
  rintro ⟨A,L,M⟩
  have D := finite_interval U
  let B := insert (y i) (A ∪ D.toFinset)
  have r := e.shape.right _ _ j le_rfl
  have Y : y i ∈ B := by simp [B]
  obtain ⟨f,H⟩ := e.respond B (by
    intro z h
    simp only [B,Finset.mem_insert,Finset.mem_union] at h
    rcases h with rfl|h|h
    exacts [r,L _ h,(D.mem_toFinset.mp h).2.trans_lt (k.trans r)])
  have V (z) (l : q ≤ z) (u : z ≤ x i) : z ∈ B :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (D.mem_toFinset.mpr ⟨l,u⟩))
  have fX := through_steps U H.mono V (M _ _ H (fun _ h => by simp [B,h]))
  exact fX.not_gt ((H.mono _ (V _ (iterSucc_le U) le_rfl) _ Y k).trans_eq (H.pin _ j.le Y))

include hreg in
theorem finite_motion (e : E n x y) (j : i < n) (k : x i < y i)
    (I : InputRigid (o) q) (R : Reach q (x i)) (U : IterSucc m q (x i)) :
    y i ⋖ y n ∧ Motion (o) (y n) q (y i) ∧
      Compresses (Response n x y E E) (y n) q (y i) ∧
      ∀ s < i, x s < q := by
  classical
  have N := finite_unmarked e j k U
  have l := (iterSucc_le U).trans_lt k
  have nz := (botElem_le hreg q).lt_of_ne fun z =>
    N ⟨∅,by simp,fun _ _ _ _ => z.ge.trans (botElem_le hreg _)⟩
  have D := row_system hreg e j nz R
  obtain ⟨a,b⟩ := (D.dichotomy hreg I).resolve_left N
  have V := D.compress hreg I N l
  refine ⟨a,b,V,?_⟩
  intro s r
  have u := e.shape.right _ _ r j.le
  obtain ⟨B,f,H,Y,L⟩ := V {y s} (by simpa using u.trans a.lt)
  have m := Finset.mem_singleton_self (y s)
  exact (H.pin _ (r.le.trans j.le) (Y m)).symm.trans_lt (L _ m u)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.finite_motion
