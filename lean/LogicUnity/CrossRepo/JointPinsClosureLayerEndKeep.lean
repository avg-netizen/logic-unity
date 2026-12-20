import LogicUnity.CrossRepo.JointPinsClosureLayerEnd

/-!
# Copying tests at the first point beyond finite succession

A positive copy of a lower finite test can be extended to
send this point to the limiting start if it fixes all lower
parameters and sends the start to an earlier common reach.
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


variable {F : Finset Ω} {f : Ω → Ω}

theorem LayerEnd.keep (L : LayerEnd d a) (U : RegionLimit q d t S)
    (v : a ≤ t) (h : t < S) (e : E n x y) (m : On F n x y)
    (O : OrderOn F f) (K : ∀ z ∈ F, z < d → f z = z)
    (D : d ∈ F) (P : f a = d) (R : Reach (f d) d) (Y : y n = a) :
    E n (f ∘ x) (f ∘ y) := by
  have M := image_shape e.shape O m
  by_cases B : ∃ i < n, d ≤ y i
  · obtain ⟨i,j,s⟩ := B
    have Z := L.identity hreg U v h e Y j s
    exact (E.refl M.left).congr (fun _ _ => rfl) (fun _ u => congrArg f (Z _ u))
  push Not at B
  have A : a ∈ F := Y ▸ (m _ le_rfl).2
  have W := (O _ D _ A L.lt).trans_eq P
  have X := (e.shape.le _ le_rfl).trans_eq Y
  have E' := (congrArg f Y).trans P
  have px (i) (j : i < n) := K _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (B _ j))
  have py (i) (j : i < n) := K _ (m _ j.le).2 (B _ j)
  have C' (i) (j : i < n) : y i < f d :=
    (py _ j).symm.trans_lt (O _ (m _ j.le).2 _ D (B _ j))
  rcases lt_or_ge (x n) d with l|l
  · have Z := e.weaken le_rfl l.le (L.lt.le.trans_eq Y.symm) B (.inr rfl)
    rw [Function.update_eq_self] at Z
    refine Z.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    · exact (K _ (m _ le_rfl).1 l).symm
    · exact (px _ j).symm
    · exact (Function.update_self ..).trans E'.symm
    exact (Function.update_of_ne j.ne _ _).trans (py _ j).symm
  rcases Nat.eq_zero_or_pos n with rfl|j
  · have Z : Reach (f (x 0)) (f (y 0)) := by
      rw [E']
      rcases X.eq_or_lt with z|z
      · rw [z,P]; exact JointPinsCoreHardWalls.reach_refl _
      rcases l.eq_or_lt with u|u
      · rwa [←u]
      have V : Reach (x 0) (y 0) :=
        e.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
      exact ((show FiniteLayer d (x 0) from (L.all _ z).resolve_left u.not_gt).no_reach
        u (z.trans_eq Y.symm) V).elim
    exact Z.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
  have G : f d ≤ f (x n) := l.eq_or_lt.elim
    (fun z => (congrArg f z).le) (fun t => (O _ D _ (m _ le_rfl).1 t).le)
  have V : Reach (f d) (y n) := Y.symm ▸ JointPinsCoreHardWalls.reach_trans R
    ((U.reach hreg (L.lt.le.trans v)).2.lower L.lt.le v)
  have Z := shorten_terminal e j V (W.le.trans l) C' G (M.le _ le_rfl)
    (E'.le.trans (L.lt.le.trans_eq Y.symm))
  refine E.congr Z ?_ ?_ <;> intro i z <;> rcases z.eq_or_lt with rfl|z
  · simp
  · exact (Function.update_of_ne z.ne _ _).trans (px _ z).symm
  · simp
  exact (Function.update_of_ne z.ne _ _).trans (py _ z).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LayerEnd.keep
