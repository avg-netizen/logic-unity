import LogicUnity.CrossRepo.ImageCoreCofinalLiftEmptyRestart
import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitStage

/-!
# Exact block structure above the first restarted crest

Given a first cut `r` above `D := leastPosCoreI reg` with `UnitLoss reg T r`
(where `T := stepUp reg D`), let `c := crest reg r`. Earlier files establish
that `c` is an active cut with `¬UnitLoss reg T c`, `Pin c (stepUp reg c)`,
and `EmptyBelow c`.

This file pins down the exact structure of the entire `ω`-block `[c, crest reg c]`:
1. `Fact [c, run reg c 1, run reg c 2] 1` holds and is the **unique** triple
   starting at `c`; consequently `Pin c y ↔ y = run reg c 1`.
2. At `run reg c 1 = stepUp reg c`, we have `¬Cut`, `¬UnitLoss reg T`, and `¬Active`.
3. At `run reg c 2`, we have `UnitLoss reg T (run reg c 2)` (proved directly
   using `CeilingGuard T r G` and `no_triple_succ` below `c`), closing the
   exact next-loss question above `c`.
4. Consequently `NextCut c (run reg c 2)` holds, `Reach c z → z ≤ run reg c 2`,
   every `run reg c (n + 2)` is an inactive `Cut` below `P := posNext T` with
   `UnitLoss reg T`, confined downward transfer `DescendsTo c (run reg c 2) z p`
   holds throughout `[run reg c 2, crest reg c]`, and `crest reg c` is an
   `EmptyBelow` cut at most `P` with no triple starting `≥ c` ending at it.
5. In any coherent exact-high ultrafilter limit separating `D` from `r`,
   every `run reg c (n + 3)` and the second crest `crest reg c` are component
   starts (`Initial reg U`).
-/
namespace LogicUnity.CrossRepo.ImageCoreCrestBlockExact

open LogicUnity.CrossRepo.ImageCoreCofinalLift
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open Filter

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)

local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T

/-- Shifting the starting point of `run` by `k` steps adds `k` to the index. -/
theorem run_add (b : Ω) (k n : ℕ) : run reg (run reg b k) n = run reg b (n + k) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run_step_eq, ih, Nat.succ_add, ← run_step_eq]

/-- The crest of any finite iterate `run reg b k` equals `crest reg b`. -/
theorem crest_run_eq (b : Ω) (k : ℕ) : crest reg (run reg b k) = crest reg b := by
  apply le_antisymm
  · exact crest_below reg (run_lt_crest reg b k)
  · exact crest_mono reg (run_ge reg b k)

/-- The exact triple starting at the restarted crest `c := crest reg r`. -/
theorem crest_triple (u : UnitLoss reg T r) (s : NextCut D r) :
    Fact [crest reg r, run reg (crest reg r) 1, run reg (crest reg r) 2] 1 := by
  have hpin : Pin (crest reg r) (stepUp reg (crest reg r)) := (u.restored reg s).2
  have hfact := hpin.at_succ (cov_step reg (stepUp reg (crest reg r)))
  simpa only [run, Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hfact

/-- The immediate successor `run reg c 1 = stepUp reg c` is not a cut. -/
theorem crest_succ_not_cut (u : UnitLoss reg T r) (s : NextCut D r) :
    ¬ Cut (run reg (crest reg r) 1) := by
  intro hc
  have hfact := crest_triple reg u s
  have hlt : crest reg r < run reg (crest reg r) 1 := by
    rw [run_step_eq]; exact (cov_step reg _).1
  have h1 := hc hfact (by simp) ⟨crest reg r, by simp, hlt⟩ (run reg (crest reg r) 1) (by simp)
  exact lt_irrefl _ h1

/-- `UnitLoss reg T` still fails at `run reg c 1` (so `Local T (run reg c 1) (run reg c 2)` holds). -/
theorem crest_succ_not_unitLoss (u : UnitLoss reg T r) (s : NextCut D r) :
    ¬ UnitLoss reg T (run reg (crest reg r) 1) := by
  intro hu
  have hc : Cut (crest reg r) := u.crest_cut reg s.right s.lt
  have hDc : D < crest reg r := s.lt.trans (lt_crest reg r)
  exact crest_succ_not_cut reg u s (hu.cut_above reg hc hDc (run_ge reg _ 1))

/-- No successor can be `Active` (any `PosCopy b {a, b} f` below `b` places `f b` strictly between `a` and `b`). -/
theorem succ_not_active (hcov : a ⋖ b) : ¬ Active b := by
  rintro ⟨z, hz, hr⟩
  let F : Finset Ω := {a, b}
  have hlow : ∀ w ∈ F, w < z := by
    intro w hw
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hcov.1.trans hz
    · exact hz
  obtain ⟨f, hf, hlt⟩ := hr.2 F hlow
  have ha : f a = a := hf.2.1 a (by simp [F]) hcov.1
  have hab : a < f b := ha ▸ hf.1 a (by simp [F]) b (by simp [F]) hcov.1
  exact hcov.2 hab (hlt b (by simp [F]))

/-- Every positive finite iterate `run reg b (n + 1)` is inactive (in particular `run reg (crest reg r) 1`). -/
theorem run_succ_inactive (b : Ω) (n : ℕ) : ¬ Active (run reg b (n + 1)) := by
  have hcov : run reg b n ⋖ run reg b (n + 1) := by
    rw [run_step_eq]; exact cov_step reg _
  exact succ_not_active hcov

/-- **Exact next unit loss**: `UnitLoss reg T` returns at `run reg (crest reg r) 2`.
    Proof: a `Local T c2 (stepUp reg c2)` map on `G ∪ {c, c1, c2}` (where `G` is a
    `CeilingGuard T r G`) sends `r` to `≥ r` and the triple `[c, c1, c2]` to a triple
    `[f c, f c1, f c2]` with `r < f c < c = crest reg r`, contradicting `no_triple_succ`. -/
theorem crest_two_unitLoss (u : UnitLoss reg T r) (s : NextCut D r) :
    UnitLoss reg T (run reg (crest reg r) 2) := by
  intro hloc
  set c := crest reg r
  set c1 := run reg c 1
  set c2 := run reg c 2
  have hc_c1 : c ⋖ c1 := by
    change c ⋖ run reg c 1
    rw [run_step_eq]; exact cov_step reg c
  have hc1_c2 : c1 ⋖ c2 := by
    change run reg c 1 ⋖ run reg c 2
    rw [run_step_eq]; exact cov_step reg (run reg c 1)
  have hrc : r < c := lt_crest reg r
  have hfact : Fact [c, c1, c2] 1 := crest_triple reg u s
  obtain ⟨G, hGle, hrG, hGfix⟩ := u.guard reg
  let F : Finset Ω := insert c (insert c1 (insert c2 G))
  have hGF : G ⊆ F := fun w hw => by simp [F, hw]
  have hlow : ∀ w ∈ F, w < stepUp reg c2 := by
    intro w hw
    simp only [F, Finset.mem_insert] at hw
    rcases hw with rfl | rfl | rfl | hw
    · exact (hc_c1.1.trans hc1_c2.1).trans (cov_step reg c2).1
    · exact hc1_c2.1.trans (cov_step reg c2).1
    · exact (cov_step reg c2).1
    · exact ((hGle w hw).trans_lt hrc).trans ((hc_c1.1.trans hc1_c2.1).trans (cov_step reg c2).1)
  obtain ⟨f, hf, hflt⟩ := hloc F hlow
  have hrfr : r ≤ f r := hGfix f (posCopy_mono_subset hf hGF)
  have hrfc : r < f c := hrfr.trans_lt (hf.1 r (hGF hrG) c (by simp [F]) hrc)
  have hfact' : Fact [f c, f c1, f c2] 1 := hf.2.2 [c, c1, c2] 1 (by simp [F]) hfact
  have hfc2_le : f c2 ≤ c1 := le_of_not_gt fun hgt => hc1_c2.2 hgt (hflt c2 (by simp [F]))
  have hfc1_lt : f c1 < c1 := (triple_shape hfact').2.trans_le hfc2_le
  have hfc1_le : f c1 ≤ c := le_of_not_gt fun hgt => hc_c1.2 hgt hfc1_lt
  have hfc_lt : f c < c := (triple_shape hfact').1.trans_le hfc1_le
  obtain ⟨n, hn⟩ := before_crest hfc_lt
  obtain ⟨q, hq⟩ := run_limit reg hrfc hn
  exact no_triple_succ hq (f c1) (f c2) hfact'

/-- `run reg (crest reg r) 2` is a `Cut`. -/
theorem crest_two_cut (u : UnitLoss reg T r) (s : NextCut D r) :
    Cut (run reg (crest reg r) 2) := by
  have hc : Cut (crest reg r) := u.crest_cut reg s.right s.lt
  have hDc : D < crest reg r := s.lt.trans (lt_crest reg r)
  have hu2 : UnitLoss reg T (run reg (crest reg r) 2) := crest_two_unitLoss reg u s
  intro zs l
  exact hu2.cut_above reg hc hDc (run_ge reg _ 2)

/-- `run reg (crest reg r) 2` is the exact next cut above `crest reg r`. -/
theorem crest_nextCut (u : UnitLoss reg T r) (s : NextCut D r) :
    NextCut (crest reg r) (run reg (crest reg r) 2) := by
  refine ⟨u.crest_cut reg s.right s.lt, crest_two_cut reg u s, ?_, ?_⟩
  · have h1 : crest reg r < run reg (crest reg r) 1 := by
      rw [run_step_eq]; exact (cov_step reg _).1
    have h2 : run reg (crest reg r) 1 < run reg (crest reg r) 2 := by
      rw [run_step_eq]; exact (cov_step reg _).1
    exact h1.trans h2
  · intro t hct htc
    by_contra! ht2
    have h1 : crest reg r ⋖ run reg (crest reg r) 1 := by
      rw [run_step_eq]; exact cov_step reg _
    have h2 : run reg (crest reg r) 1 ⋖ run reg (crest reg r) 2 := by
      rw [run_step_eq]; exact cov_step reg _
    have ht_ge : run reg (crest reg r) 1 ≤ t := le_of_not_gt fun hlt => h1.2 hct hlt
    have ht_le : t ≤ run reg (crest reg r) 1 := le_of_not_gt fun hgt => h2.2 hgt ht2
    have hteq : t = run reg (crest reg r) 1 := le_antisymm ht_le ht_ge
    exact crest_succ_not_cut reg u s (hteq ▸ htc)

/-- `[c, run reg c 1, run reg c 2]` is the unique triple starting at `c := crest reg r`. -/
theorem crest_triple_unique (u : UnitLoss reg T r) (s : NextCut D r) :
    Fact [crest reg r, y, z] 1 ↔
      y = run reg (crest reg r) 1 ∧ z = run reg (crest reg r) 2 := by
  constructor
  · intro hfact
    set c := crest reg r
    have hcy : c < y := (triple_shape hfact).1
    have hc_c1 : c ⋖ run reg c 1 := by
      rw [run_step_eq]; exact cov_step reg c
    have hc1_c2 : run reg c 1 ⋖ run reg c 2 := by
      rw [run_step_eq]; exact cov_step reg (run reg c 1)
    have hc_lt_c2 : c < run reg c 2 := hc_c1.1.trans hc1_c2.1
    have hy_lt_c2 : y < run reg c 2 :=
      (crest_two_cut reg u s) hfact (by simp) ⟨c, by simp, hc_lt_c2⟩ y (by simp)
    have hy_ge : run reg c 1 ≤ y := le_of_not_gt fun hlt => hc_c1.2 hcy hlt
    have hy_le : y ≤ run reg c 1 := le_of_not_gt fun hgt => hc1_c2.2 hgt hy_lt_c2
    have hy_eq : y = run reg c 1 := le_antisymm hy_le hy_ge
    subst hy_eq
    have hcov_yz : run reg c 1 ⋖ z :=
      (Cut.sparse (u.crest_cut reg s.right s.lt)).triple_covBy hfact
    have hz_eq : z = run reg c 2 := by
      apply le_antisymm
      · exact le_of_not_gt fun hgt => hcov_yz.2 hc1_c2.1 hgt
      · exact le_of_not_gt fun hlt => hc1_c2.2 hcov_yz.1 hlt
    exact ⟨rfl, hz_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact crest_triple reg u s

/-- `run reg (crest reg r) 1` is the unique pin target of `crest reg r`. -/
theorem crest_pin_iff (u : UnitLoss reg T r) (s : NextCut D r) :
    Pin (crest reg r) y ↔ y = run reg (crest reg r) 1 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ((crest_triple_unique reg u s).mp hz).1
  · rintro rfl
    exact ⟨run reg (crest reg r) 2, crest_triple reg u s⟩

/-- Every `Reach` from `crest reg r` is bounded above by `run reg (crest reg r) 2`. -/
theorem crest_reach_le_two (u : UnitLoss reg T r) (s : NextCut D r)
    (hr : Reach (crest reg r) z) : z ≤ run reg (crest reg r) 2 := by
  by_contra! hgt
  have hDc : D < crest reg r := s.lt.trans (lt_crest reg r)
  have hTc : T ≤ crest reg r := le_of_not_gt fun hlt => (cov_step reg D).2 hDc hlt
  have hc_le : crest reg r ≤ run reg (crest reg r) 2 := run_ge reg _ 2
  have hstep_le : stepUp reg (run reg (crest reg r) 2) ≤ z :=
    le_of_not_gt fun hlt => (cov_step reg _).2 hgt hlt
  exact crest_two_unitLoss reg u s (hr.2.mono hTc hc_le hstep_le)

/-- Every `run reg (crest reg r) (n + 2)` is an inactive cut below `P` with `UnitLoss reg T`. -/
theorem crest_tail_properties (u : UnitLoss reg T r) (s : NextCut D r) (n : ℕ) :
    UnitLoss reg T (run reg (crest reg r) (n + 2)) ∧
    Cut (run reg (crest reg r) (n + 2)) ∧
    run reg (crest reg r) (n + 2) < P ∧
    ¬ Active (run reg (crest reg r) (n + 2)) := by
  have hu2 : UnitLoss reg T (run reg (crest reg r) 2) := crest_two_unitLoss reg u s
  have hu : UnitLoss reg T (run reg (crest reg r) (n + 2)) := by
    rw [← run_add]
    exact hu2.steps reg n
  have hcut : Cut (run reg (crest reg r) (n + 2)) := by
    rw [← run_add]
    exact hu2.cuts reg (crest_two_cut reg u s) (s.lt.trans ((lt_crest reg r).trans_le (run_ge reg _ 2))) n
  have hltP : run reg (crest reg r) (n + 2) < P := hu.bound reg (after_D_countable reg)
  have hinact : ¬ Active (run reg (crest reg r) (n + 2)) :=
    hu.inactive reg (s.lt.trans ((lt_crest reg r).trans_le (run_ge reg _ (n + 2))))
  exact ⟨hu, hcut, hltP, hinact⟩

/-- Monotonicity: `UnitLoss reg (stepUp reg c) (run reg c 2)` holds at the crest's own successor parameter. -/
theorem crest_two_unitLoss_at_crest (u : UnitLoss reg T r) (s : NextCut D r) :
    UnitLoss reg (stepUp reg (crest reg r)) (run reg (crest reg r) 2) := by
  intro hloc
  have hDc : D < crest reg r := s.lt.trans (lt_crest reg r)
  have hT_le : T ≤ stepUp reg (crest reg r) :=
    (le_of_not_gt fun hlt => (cov_step reg D).2 hDc hlt).trans (cov_step reg (crest reg r)).1.le
  exact crest_two_unitLoss reg u s (hloc.mono hT_le le_rfl le_rfl)

/-- Confined downward transfer holds on the entire tail `[run reg c 2, crest reg c]`. -/
theorem crest_block_descends (u : UnitLoss reg T r) (s : NextCut D r)
    (hp1 : run reg (crest reg r) 2 ≤ p) (hp2 : p ≤ crest reg (crest reg r)) :
    DescendsTo (crest reg r) (run reg (crest reg r) 2) z p := by
  have hcr : crest reg (run reg (crest reg r) 2) = crest reg (crest reg r) :=
    crest_run_eq reg (crest reg r) 2
  exact (crest_nextCut reg u s).later reg (crest_two_unitLoss_at_crest reg u s) hp1 (hcr ▸ hp2)

/-- The second crest `crest reg (crest reg r)` is an `EmptyBelow` cut bounded above by `P`. -/
theorem crest_crest_cut_and_empty (u : UnitLoss reg T r) (s : NextCut D r) :
    Cut (crest reg (crest reg r)) ∧
    EmptyBelow (crest reg (crest reg r)) ∧
    crest reg (crest reg r) ≤ P := by
  have hu2 : UnitLoss reg T (run reg (crest reg r) 2) := crest_two_unitLoss reg u s
  have hc2 : Cut (run reg (crest reg r) 2) := crest_two_cut reg u s
  have hDc2 : D < run reg (crest reg r) 2 :=
    s.lt.trans ((lt_crest reg r).trans_le (run_ge reg _ 2))
  have hcr : crest reg (run reg (crest reg r) 2) = crest reg (crest reg r) :=
    crest_run_eq reg (crest reg r) 2
  have hcut : Cut (crest reg (crest reg r)) := hcr ▸ hu2.crest_cut reg hc2 hDc2
  have hempty : EmptyBelow (crest reg (crest reg r)) := empty_crest reg (crest reg r)
  have hleP : crest reg (crest reg r) ≤ P := by
    rw [← hcr]
    exact crest_le fun n => by
      rw [run_add]
      exact (crest_tail_properties reg u s n).2.2.1
  exact ⟨hcut, hempty, hleP⟩

/-- No triple starting at or above `crest reg r` can end at `crest reg (crest reg r)`. -/
theorem crest_crest_no_triple_above (u : UnitLoss reg T r) (s : NextCut D r)
    (hcx : crest reg r ≤ x) : ¬ Fact [x, y, crest reg (crest reg r)] 1 := by
  intro hfact
  rcases hcx.eq_or_lt with rfl | hlt
  · have hcov := (Cut.sparse (u.crest_cut reg s.right s.lt)).triple_covBy hfact
    exact crest_limit reg (crest reg r) y hcov
  · have hx_lt : x < crest reg (crest reg r) :=
      (triple_shape hfact).1.trans (triple_shape hfact).2
    obtain ⟨n, hn⟩ := before_crest hx_lt
    obtain ⟨q, hq⟩ := run_limit reg hlt hn
    exact no_triple_succ hq y (crest reg (crest reg r)) hfact

/-- In any coherent exact-high ultrafilter limit separating `D` from `r`,
    every `run reg c (n + 3)` and the second crest `crest reg c` are component starts. -/
theorem crest_tail_initial_in_limit (u : UnitLoss reg T r) (s : NextCut D r)
    (h : Coherent D U) (e : ExactHigh D U) (sep : ¬ SameComponent reg U D r) :
    (∀ n, Initial reg U (run reg (crest reg r) (n + 3))) ∧
    Initial reg U (crest reg (crest reg r)) := by
  have hu2 : UnitLoss reg T (run reg (crest reg r) 2) := crest_two_unitLoss reg u s
  have hrc2 : r ≤ run reg (crest reg r) 2 := (lt_crest reg r).le.trans (run_ge reg _ 2)
  have hDc2 : D ≤ run reg (crest reg r) 2 := s.lt.le.trans hrc2
  have sep2 : ¬ SameComponent reg U D (run reg (crest reg r) 2) :=
    fun v => sep (v.convex reg h s.lt.le hrc2)
  have htail : ∀ n, Initial reg U (run reg (crest reg r) (n + 3)) := by
    intro n
    have hstep := hu2.starts reg h e hDc2 sep2 n
    rwa [run_add] at hstep
  have hlim : Initial reg U (crest reg (crest reg r)) := by
    intro b hb hsame
    obtain ⟨n, hn⟩ := before_crest hb
    have hb_lt : b < run reg (crest reg r) (n + 3) := by
      have h1 : run reg (crest reg r) n < run reg (crest reg r) (n + 3) := by
        have a1 := (run_cov reg (crest reg r) n).1
        have a2 := (run_cov reg (crest reg r) (n + 1)).1
        have a3 := (run_cov reg (crest reg r) (n + 2)).1
        exact a1.trans (a2.trans a3)
      exact hn.trans_lt h1
    exact htail n b hb_lt (hsame.convex reg h hb_lt.le (run_lt_crest reg (crest reg r) (n + 3)).le)
  exact ⟨htail, hlim⟩

end LogicUnity.CrossRepo.ImageCoreCrestBlockExact

#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.run_add
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_run_eq
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_triple
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_succ_not_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_succ_not_unitLoss
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.succ_not_active
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.run_succ_inactive
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_two_unitLoss
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_two_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_nextCut
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_triple_unique
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_pin_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_reach_le_two
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_tail_properties
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_two_unitLoss_at_crest
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_block_descends
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_crest_cut_and_empty
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_crest_no_triple_above
#print axioms LogicUnity.CrossRepo.ImageCoreCrestBlockExact.crest_tail_initial_in_limit
