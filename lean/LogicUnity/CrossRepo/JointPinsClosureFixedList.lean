import LogicUnity.CrossRepo.JointPinsClosureExact

/-!
# Inserting a finite list of forced pins

A fixed parameter can be supplemented by any finite increasing
list of values forced over it. In particular an endpoint of
reach is available as an interior pin. The converse follows by
restricting the extended row.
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


open JointPinsSlideOneMarkAndMotionBridge (reachMaxE)

include hreg in
theorem forced_row (w : q ⋖ p) (H : FixedParam a q) (u : a ≤ b)
    (z : ℕ → Ω) (h : z 0 = q) (j : 0 < n)
    (L : ∀ i k, i < k → k < n → z i < z k)
    (D : ∀ i < n, ExactAt a p (z i)) :
    At n z z a b := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have get (F : Finset Ω) : ∃ f, PosCopy a p F f :=
    exists_posCopy (fun _ k => H.mono_left (w.le_of_lt k)) ⟨q,w.lt⟩ F
  have B (i) (l : i < n) : z i < a := by
    obtain ⟨A,m,J⟩ := D _ l
    obtain ⟨f,G⟩ := get A
    exact (J _ G).symm.trans_lt (G.bound _ m)
  have P : Prefix n z (z (n-1)) := by
    refine ⟨L,?_⟩
    intro i g
    rcases (show i ≤ n-1 by omega).eq_or_lt with rfl|r
    · exact le_rfl
    exact (L _ _ r (by omega)).le
  have T := B (n-1) (by omega)
  refine unfold_E.mpr ⟨⟨P.inc T,P.inc (T.trans_le u),?_⟩,?_⟩
  · intro i k
    rcases k.eq_or_lt with rfl|l
    · simpa using u
    simp [l.ne]
  intro F low
  rw [Function.update_self] at low
  let V := (Finset.range n).image z
  have M (r) (m : r ∈ V) : ExactAt a p r := by
    obtain ⟨i,k,rfl⟩ := Finset.mem_image.mp m
    exact D _ (Finset.mem_range.mp k)
  obtain ⟨W,Q,_,K⟩ := exact_together M F
  obtain ⟨f,G⟩ := get W
  have R := G.restrict Q
  refine ⟨f,R.mono,?_,?_,?_,R.keep⟩
  · rw [Function.update_of_ne j.ne,h]
    exact fun _ m l => R.fix _ m (l.trans w.lt)
  · intro i k m
    rcases k.eq_or_lt with rfl|l
    · rw [Function.update_self] at m
      exact (lt_irrefl _ (low _ m)).elim
    rw [Function.update_of_ne l.ne,Function.update_of_ne l.ne]
    exact K _ G _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr l))
  rw [Function.update_self]
  exact R.bound

include hreg in
theorem reach_pin (H : FixedParam a q) (u : a ≤ b) (U : q < S)
    (l : q < reachMaxE hreg q) :
    E 2 (triple q (reachMaxE hreg q) a) (triple q (reachMaxE hreg q) b) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder q
  have A : At 2 (triple q (reachMaxE hreg q) a) (triple q (reachMaxE hreg q) a) a b :=
    forced_row hreg w H u _ rfl (by decide) (by
      intro i k t j
      obtain rfl : i = 0 := by omega
      obtain rfl : k = 1 := by omega
      exact l) (by
      intro i h
      interval_cases i
      exacts [exact_low a w.lt,exact_reach_max hreg a U w.lt])
  refine E.congr A ?_ ?_ <;> intro i k <;> interval_cases i <;> simp [triple,cons]

include hreg in
theorem no_reach_endpoint_failure (w : q ⋖ p) (H : FixedParam a q)
    (l : p < a) (v : d ≤ q) (u : d < S) (K : reachMaxE hreg d = p) :
    FixedParam a p := by
  apply fixed_of_exact hreg w H l
  have G := exact_reach_max hreg a u (v.trans_lt w.lt)
  rwa [K] at G

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.forced_row
#print axioms LogicUnity.CrossRepo.JointPinsClosure.reach_pin
