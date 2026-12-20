import LogicUnity.CrossRepo.ImageCoreCrestBlockExact

/-!
# Second-Crest Restart, Full `ω`-Tower of Active Crests, and `ω²`-Limit Restart

Given a first cut `r` above `D := leastPosCoreI reg` with `UnitLoss reg T r`
(where `T := stepUp reg D`), `ImageCoreCrestBlockExact` pinned down the first
restarted `ω`-block `[c, crest reg c]` (for `c := crest reg r`) and left open
whether `Active (crest reg c)` holds.

This file resolves that open question and lifts the entire structure through
the `ω`-tower of iterated crests `crestTower reg r k := (crest reg)^[k] r` and
its `ω²`-limit `crestTowerSup reg r`:

1. **Generic block step** (`block_two_unitLoss`, `block_triple_unique`, etc.):
   for any `b` with `D < b`, `Cut b`, `UnitLoss reg T b`, and `Active (crest reg b)`,
   the `ω`-block `[c, crest reg c]` (where `c := crest reg b`) has unique triple
   `[c, run reg c 1, run reg c 2]`, `UnitLoss reg T (run reg c 2)`, `NextCut c (run reg c 2)`,
   `Cut (crest reg c)`, `EmptyBelow (crest reg c)`, and `crest reg c ≤ P`.
2. **Two-point guard lemma** (`block_two_guard`): a single finite guard `A ⊆ ≤ run reg c 2`
   forces every `PosCopy T A g` to satisfy `c ≤ g c`, `c₂ ≤ g c₂`, and
   `g c₁ = c₁ ∨ c₂ < g c₁` (excluding `g c₁ = c₂` via `no_triple_succ` and
   `block_triple_unique`).
3. **Guarded confined descent** (`NextCut.descend_of_pointDescent`): bypasses the
   non-floor points `c_j` and `run reg c_j 1` (where `Local T` holds) by using
   `block_two_guard` below `y > run reg c_j 2`, extending `DescendsTo D r z p`
   across every block `[run reg c_k 2, c_{k+1}]` and to the `ω²`-limit `c_ω`.
4. **Full `ω`-tower and `ω²`-limit restart**:
   - Every `crestTower reg r (k + 1)` is `Active`, `Cut`, `EmptyBelow`, `< P`,
     with `¬UnitLoss reg T`, `Pin c (stepUp reg c)`, and `UnitLoss reg T (run reg c 2)`.
   - In particular `second_crest_active : Active (crest reg (crest reg r))`.
   - At the `ω²`-limit `c_ω := crestTowerSup reg r`, we prove `Cut c_ω`, `Active c_ω`,
     `¬UnitLoss reg T c_ω`, `Pin c_ω (stepUp reg c_ω)`, `c_ω ≤ P`,
     `DescendsTo D r z c_ω`, `¬EmptyBelow c_ω`, `¬Contact c_ω` (no triple starting
     `≥ r` ends at `c_ω`), and `Initial reg U c_ω` in any coherent exact-high
     ultrafilter limit separating `D` from `r`.
-/
namespace LogicUnity.CrossRepo.ImageCoreCrestTowerRestart

open LogicUnity.CrossRepo.ImageCoreCofinalLift
open LogicUnity.CrossRepo.ImageCoreCrestBlockExact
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

/-! ### Section 1: Generic single-step `ω`-block above an active crest -/

section GenericBlock

theorem block_triple (hDb : D < b) (hb_cut : Cut b) (hu : UnitLoss reg T b)
    (hact : Active (crest reg b)) :
    Fact [crest reg b, run reg (crest reg b) 1, run reg (crest reg b) 2] 1 := by
  have hc_cut : Cut (crest reg b) := hu.crest_cut reg hb_cut hDb
  have hpin : Pin (crest reg b) (stepUp reg (crest reg b)) := Cut.first_pin reg hc_cut hact
  have hfact := hpin.at_succ (cov_step reg (stepUp reg (crest reg b)))
  simpa only [run, Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hfact

theorem block_succ_not_cut (hDb : D < b) (hb_cut : Cut b) (hu : UnitLoss reg T b)
    (hact : Active (crest reg b)) :
    ¬ Cut (run reg (crest reg b) 1) := by
  intro hc
  have hfact := block_triple reg hDb hb_cut hu hact
  have hlt : crest reg b < run reg (crest reg b) 1 := by
    rw [run_step_eq]; exact (cov_step reg _).1
  have h1 := hc hfact (by simp) ⟨crest reg b, by simp, hlt⟩ (run reg (crest reg b) 1) (by simp)
  exact lt_irrefl _ h1

theorem block_succ_not_unitLoss (hDb : D < b) (hb_cut : Cut b) (hu : UnitLoss reg T b)
    (hact : Active (crest reg b)) :
    ¬ UnitLoss reg T (run reg (crest reg b) 1) := by
  intro hu1
  have hc : Cut (crest reg b) := hu.crest_cut reg hb_cut hDb
  have hDc : D < crest reg b := hDb.trans (lt_crest reg b)
  exact block_succ_not_cut reg hDb hb_cut hu hact (hu1.cut_above reg hc hDc (run_ge reg _ 1))

theorem block_two_unitLoss (hDb : D < b) (hb_cut : Cut b) (hu : UnitLoss reg T b)
    (hact : Active (crest reg b)) :
    UnitLoss reg T (run reg (crest reg b) 2) := by
  intro hloc
  set c := crest reg b
  set c1 := run reg c 1
  set c2 := run reg c 2
  have hc_c1 : c ⋖ c1 := by
    change c ⋖ run reg c 1
    rw [run_step_eq]; exact cov_step reg c
  have hc1_c2 : c1 ⋖ c2 := by
    change run reg c 1 ⋖ run reg c 2
    rw [run_step_eq]; exact cov_step reg (run reg c 1)
  have hbc : b < c := lt_crest reg b
  have hfact : Fact [c, c1, c2] 1 := block_triple reg hDb hb_cut hu hact
  obtain ⟨G, hGle, hbG, hGfix⟩ := hu.guard reg
  let F : Finset Ω := insert c (insert c1 (insert c2 G))
  have hGF : G ⊆ F := fun w hw => by simp [F, hw]
  have hlow : ∀ w ∈ F, w < stepUp reg c2 := by
    intro w hw
    simp only [F, Finset.mem_insert] at hw
    rcases hw with rfl | rfl | rfl | hw
    · exact (hc_c1.1.trans hc1_c2.1).trans (cov_step reg c2).1
    · exact hc1_c2.1.trans (cov_step reg c2).1
    · exact (cov_step reg c2).1
    · exact ((hGle w hw).trans_lt hbc).trans ((hc_c1.1.trans hc1_c2.1).trans (cov_step reg c2).1)
  obtain ⟨f, hf, hflt⟩ := hloc F hlow
  have hbfb : b ≤ f b := hGfix f (posCopy_mono_subset hf hGF)
  have hbfc : b < f c := hbfb.trans_lt (hf.1 b (hGF hbG) c (by simp [F]) hbc)
  have hfact' : Fact [f c, f c1, f c2] 1 := hf.2.2 [c, c1, c2] 1 (by simp [F]) hfact
  have hfc2_le : f c2 ≤ c1 := le_of_not_gt fun hgt => hc1_c2.2 hgt (hflt c2 (by simp [F]))
  have hfc1_lt : f c1 < c1 := (triple_shape hfact').2.trans_le hfc2_le
  have hfc1_le : f c1 ≤ c := le_of_not_gt fun hgt => hc_c1.2 hgt hfc1_lt
  have hfc_lt : f c < c := (triple_shape hfact').1.trans_le hfc1_le
  obtain ⟨n, hn⟩ := before_crest hfc_lt
  obtain ⟨q, hq⟩ := run_limit reg hbfc hn
  exact no_triple_succ hq (f c1) (f c2) hfact'

theorem block_two_cut (hDb : D < b) (hb_cut : Cut b) (hu : UnitLoss reg T b)
    (hact : Active (crest reg b)) :
    Cut (run reg (crest reg b) 2) := by
  have hc : Cut (crest reg b) := hu.crest_cut reg hb_cut hDb
  have hDc : D < crest reg b := hDb.trans (lt_crest reg b)
  have hu2 : UnitLoss reg T (run reg (crest reg b) 2) := block_two_unitLoss reg hDb hb_cut hu hact
  intro zs l
  exact hu2.cut_above reg hc hDc (run_ge reg _ 2)

theorem block_nextCut (hDb : D < b) (hb_cut : Cut b) (hu : UnitLoss reg T b)
    (hact : Active (crest reg b)) :
    NextCut (crest reg b) (run reg (crest reg b) 2) := by
  refine ⟨hu.crest_cut reg hb_cut hDb, block_two_cut reg hDb hb_cut hu hact, ?_, ?_⟩
  · have h1 : crest reg b < run reg (crest reg b) 1 := by
      rw [run_step_eq]; exact (cov_step reg _).1
    have h2 : run reg (crest reg b) 1 < run reg (crest reg b) 2 := by
      rw [run_step_eq]; exact (cov_step reg _).1
    exact h1.trans h2
  · intro t hct htc
    by_contra! ht2
    have h1 : crest reg b ⋖ run reg (crest reg b) 1 := by
      rw [run_step_eq]; exact cov_step reg _
    have h2 : run reg (crest reg b) 1 ⋖ run reg (crest reg b) 2 := by
      rw [run_step_eq]; exact cov_step reg _
    have ht_ge : run reg (crest reg b) 1 ≤ t := le_of_not_gt fun hlt => h1.2 hct hlt
    have ht_le : t ≤ run reg (crest reg b) 1 := le_of_not_gt fun hgt => h2.2 hgt ht2
    have hteq : t = run reg (crest reg b) 1 := le_antisymm ht_le ht_ge
    exact block_succ_not_cut reg hDb hb_cut hu hact (hteq ▸ htc)

theorem block_triple_unique (hDb : D < b) (hb_cut : Cut b) (hu : UnitLoss reg T b)
    (hact : Active (crest reg b)) :
    Fact [crest reg b, y, z] 1 ↔
      y = run reg (crest reg b) 1 ∧ z = run reg (crest reg b) 2 := by
  constructor
  · intro hfact
    set c := crest reg b
    have hcy : c < y := (triple_shape hfact).1
    have hc_c1 : c ⋖ run reg c 1 := by
      rw [run_step_eq]; exact cov_step reg c
    have hc1_c2 : run reg c 1 ⋖ run reg c 2 := by
      rw [run_step_eq]; exact cov_step reg (run reg c 1)
    have hc_lt_c2 : c < run reg c 2 := hc_c1.1.trans hc1_c2.1
    have hy_lt_c2 : y < run reg c 2 :=
      (block_two_cut reg hDb hb_cut hu hact) hfact (by simp) ⟨c, by simp, hc_lt_c2⟩ y (by simp)
    have hy_ge : run reg c 1 ≤ y := le_of_not_gt fun hlt => hc_c1.2 hcy hlt
    have hy_le : y ≤ run reg c 1 := le_of_not_gt fun hgt => hc1_c2.2 hgt hy_lt_c2
    have hy_eq : y = run reg c 1 := le_antisymm hy_le hy_ge
    subst hy_eq
    have hcov_yz : run reg c 1 ⋖ z :=
      (Cut.sparse (hu.crest_cut reg hb_cut hDb)).triple_covBy hfact
    have hz_eq : z = run reg c 2 := by
      apply le_antisymm
      · exact le_of_not_gt fun hgt => hcov_yz.2 hc1_c2.1 hgt
      · exact le_of_not_gt fun hlt => hc1_c2.2 hcov_yz.1 hlt
    exact ⟨rfl, hz_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact block_triple reg hDb hb_cut hu hact

theorem block_tail_properties (hDb : D < b) (hb_cut : Cut b) (hu : UnitLoss reg T b)
    (hact : Active (crest reg b)) (n : ℕ) :
    UnitLoss reg T (run reg (crest reg b) (n + 2)) ∧
    Cut (run reg (crest reg b) (n + 2)) ∧
    run reg (crest reg b) (n + 2) < P ∧
    ¬ Active (run reg (crest reg b) (n + 2)) := by
  have hu2 := block_two_unitLoss reg hDb hb_cut hu hact
  have hc2 : Cut (run reg (crest reg b) 2) := block_two_cut reg hDb hb_cut hu hact
  have hDc2 : D < run reg (crest reg b) 2 := hDb.trans ((lt_crest reg b).trans_le (run_ge reg _ 2))
  have hu' : UnitLoss reg T (run reg (crest reg b) (n + 2)) := by
    rw [← run_add]; exact hu2.steps reg n
  have hcut' : Cut (run reg (crest reg b) (n + 2)) := by
    rw [← run_add]; exact hu2.cuts reg hc2 hDc2 n
  have hltP : run reg (crest reg b) (n + 2) < P := hu'.bound reg (after_D_countable reg)
  have hinact : ¬ Active (run reg (crest reg b) (n + 2)) :=
    hu'.inactive reg (hDb.trans ((lt_crest reg b).trans_le (run_ge reg _ (n + 2))))
  exact ⟨hu', hcut', hltP, hinact⟩

theorem block_crest_cut_and_empty (hDb : D < b) (hb_cut : Cut b) (hu : UnitLoss reg T b)
    (hact : Active (crest reg b)) :
    Cut (crest reg (crest reg b)) ∧
    EmptyBelow (crest reg (crest reg b)) ∧
    crest reg (crest reg b) ≤ P := by
  have hu2 := block_two_unitLoss reg hDb hb_cut hu hact
  have hc2 : Cut (run reg (crest reg b) 2) := block_two_cut reg hDb hb_cut hu hact
  have hDc2 : D < run reg (crest reg b) 2 := hDb.trans ((lt_crest reg b).trans_le (run_ge reg _ 2))
  have hcr : crest reg (run reg (crest reg b) 2) = crest reg (crest reg b) :=
    crest_run_eq reg (crest reg b) 2
  have hcut : Cut (crest reg (crest reg b)) := hcr ▸ hu2.crest_cut reg hc2 hDc2
  have hempty : EmptyBelow (crest reg (crest reg b)) := empty_crest reg (crest reg b)
  have hleP : crest reg (crest reg b) ≤ P := by
    rw [← hcr]
    exact crest_le fun n => by
      rw [run_add]
      exact (block_tail_properties reg hDb hb_cut hu hact n).2.2.1
  exact ⟨hcut, hempty, hleP⟩

/-! ### Section 2: The two-point guard lemma at `c := crest reg b` -/

/-- A single finite guard `A ⊆ ≤ run reg c 2` forces every `PosCopy T A g` to satisfy
    `c ≤ g c`, `run reg c 2 ≤ g (run reg c 2)`, and `g (run reg c 1) = run reg c 1 ∨ run reg c 2 < g (run reg c 1)`. -/
theorem block_two_guard (hDb : D < b) (hb_cut : Cut b) (hu : UnitLoss reg T b)
    (hact : Active (crest reg b)) :
    let c := crest reg b
    let c1 := run reg c 1
    let c2 := run reg c 2
    ∃ A : Finset Ω, (∀ a ∈ A, a ≤ c2) ∧ c ∈ A ∧ c1 ∈ A ∧ c2 ∈ A ∧
      ∀ g, PosCopy T A g → c ≤ g c ∧ (g c1 = c1 ∨ c2 < g c1) ∧ c2 ≤ g c2 := by
  intro c c1 c2
  have hc_c1 : c ⋖ c1 := by
    change c ⋖ run reg c 1
    rw [run_step_eq]; exact cov_step reg c
  have hc1_c2 : c1 ⋖ c2 := by
    change run reg c 1 ⋖ run reg c 2
    rw [run_step_eq]; exact cov_step reg (run reg c 1)
  have hbc : b < c := lt_crest reg b
  have hc_c2 : c < c2 := hc_c1.1.trans hc1_c2.1
  have hfact : Fact [c, c1, c2] 1 := block_triple reg hDb hb_cut hu hact
  have hu2 : UnitLoss reg T c2 := block_two_unitLoss reg hDb hb_cut hu hact
  obtain ⟨Gb, hGble, hbGb, hGbfix⟩ := hu.guard reg
  obtain ⟨Gc2, hGc2le, hc2Gc2, hGc2fix⟩ := hu2.guard reg
  let A : Finset Ω := insert c (insert c1 (insert c2 (Gb ∪ Gc2)))
  have hGbA : Gb ⊆ A := fun w hw => by simp [A, hw]
  have hGc2A : Gc2 ⊆ A := fun w hw => by simp [A, hw]
  have hcA : c ∈ A := by simp [A]
  have hc1A : c1 ∈ A := by simp [A]
  have hc2A : c2 ∈ A := by simp [A]
  refine ⟨A, ?_, hcA, hc1A, hc2A, ?_⟩
  · intro w hw
    simp only [A, Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with rfl | rfl | rfl | hw | hw
    · exact hc_c2.le
    · exact hc1_c2.1.le
    · exact le_rfl
    · exact ((hGble w hw).trans_lt hbc).le.trans hc_c2.le
    · exact hGc2le w hw
  · intro g hg
    have hbgb : b ≤ g b := hGbfix g (posCopy_mono_subset hg hGbA)
    have hbgc : b < g c := hbgb.trans_lt (hg.1 b (hGbA hbGb) c hcA hbc)
    have hc2gc2 : c2 ≤ g c2 := hGc2fix g (posCopy_mono_subset hg hGc2A)
    have hfact' : Fact [g c, g c1, g c2] 1 :=
      hg.2.2 [c, c1, c2] 1 (by simp [hcA, hc1A, hc2A]) hfact
    have hcgc : c ≤ g c := by
      by_contra! hlt
      obtain ⟨n, hn⟩ := before_crest hlt
      obtain ⟨q, hq⟩ := run_limit reg hbgc hn
      exact no_triple_succ hq (g c1) (g c2) hfact'
    have hc1gc1 : c1 ≤ g c1 :=
      le_of_not_gt fun hlt => hc_c1.2 (hcgc.trans_lt (hg.1 c hcA c1 hc1A hc_c1.1)) hlt
    have hne : g c1 ≠ c2 := by
      intro heq
      have hgc_lt : g c < c2 := heq ▸ hg.1 c hcA c1 hc1A hc_c1.1
      have hgc_le : g c ≤ c1 := le_of_not_gt fun hgt => hc1_c2.2 hgt hgc_lt
      rcases hcgc.eq_or_lt with hce | hclt
      · have hfact'' : Fact [c, c2, g c2] 1 := by rwa [← hce, heq] at hfact'
        have h12 := ((block_triple_unique reg hDb hb_cut hu hact).mp hfact'').1
        exact hc1_c2.1.ne' h12
      · have hgc_eq : g c = c1 :=
          le_antisymm hgc_le (le_of_not_gt fun hlt => hc_c1.2 hclt hlt)
        exact no_triple_succ (hgc_eq ▸ hc_c1) (g c1) (g c2) hfact'
    have hcases : g c1 = c1 ∨ c2 < g c1 := by
      rcases hc1gc1.eq_or_lt with heq | hlt
      · exact .inl heq.symm
      · exact .inr (lt_of_le_of_ne (le_of_not_gt fun h => hc1_c2.2 hlt h) hne.symm)
    exact ⟨hcgc, hcases, hc2gc2⟩

end GenericBlock

/-! ### Section 3: Guarded-support transfer and confined descent -/

section GuardedDescent

/-- Pointwise guarded descent at `t` with guard support bounded by `bound`:
    every `PosCopy T A g` staying below `z` pulls terminal rows over `[D, r)` back
    from `g t` to `t`. -/
def PointDescent (r z bound t : Ω) : Prop :=
  ∃ A : Finset Ω, (∀ a ∈ A, a ≤ bound) ∧
    ∀ g, PosCopy T A g → (∀ a ∈ A, g a < z) →
      ∀ (ys : List Ω) n, (∀ w ∈ ys, D ≤ w ∧ w < r) →
        Fact (ys ++ [g t]) n → Fact (ys ++ [t]) n

theorem PointDescent.mono_bound {bound₁ bound₂ : Ω}
    (h : PointDescent reg r z bound₁ t) (hle : bound₁ ≤ bound₂) :
    PointDescent reg r z bound₂ t := by
  obtain ⟨A, hA, hdesc⟩ := h
  exact ⟨A, fun a ha => (hA a ha).trans hle, hdesc⟩

theorem pointDescent_of_floor {t : Ω} (hfl : Floor T z t) (hdsc : DescendsTo D r z t) :
    PointDescent reg r z t t := by
  obtain ⟨A, hAle, htA, hAfix⟩ := hfl
  exact ⟨A, hAle, fun g hg hgz ys n hys hfact =>
    hdsc (g t) (hAfix g hg hgz) (hgz t htA).le ys n hys hfact⟩

/-- Combine pointwise guarded descents over a finite set `F ⊂ < p` into a single
    finite support `G ⊇ F` strictly below `y`. -/
theorem guarded_support (lim : ∀ t ∈ F, t < p) (py : p ≤ y)
    (hpd : ∀ t ∈ F, r ≤ t → ∃ bnd < y, PointDescent reg r z bnd t) :
    ∃ G : Finset Ω, F ⊆ G ∧ (∀ a ∈ G, a < y) ∧
      ∀ g, PosCopy T G g → (∀ a ∈ G, g a < z) →
        ∀ t ∈ F, r ≤ t → ∀ (ys : List Ω) n, (∀ w ∈ ys, D ≤ w ∧ w < r) →
          Fact (ys ++ [g t]) n → Fact (ys ++ [t]) n := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert t F _ ih =>
    have sub := Finset.subset_insert t F
    have ht_mem : t ∈ insert t F := Finset.mem_insert_self t F
    obtain ⟨G, hFG, hGlt, hGdesc⟩ := ih (fun w hw => lim w (sub hw)) (fun w hw => hpd w (sub hw))
    by_cases hrt : r ≤ t
    · obtain ⟨bnd, hbnd_lt, A, hAle, hAdesc⟩ := hpd t ht_mem hrt
      let G' := insert t (A ∪ G)
      have hAG' : A ⊆ G' := Finset.subset_union_left.trans (Finset.subset_insert t _)
      have hGG' : G ⊆ G' := Finset.subset_union_right.trans (Finset.subset_insert t _)
      refine ⟨G', ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with hwt | hw
        · exact hwt ▸ Finset.mem_insert_self t _
        · exact hGG' (hFG hw)
      · intro a ha
        rcases Finset.mem_insert.mp ha with hat | ha
        · exact hat ▸ (lim t ht_mem).trans_le py
        · rcases Finset.mem_union.mp ha with ha | ha
          · exact (hAle a ha).trans_lt hbnd_lt
          · exact hGlt a ha
      · intro g hg hgz w hw hrw ys n hys hfact
        rcases Finset.mem_insert.mp hw with hwt | hw
        · exact hwt ▸ hAdesc g (posCopy_mono_subset hg hAG') (fun a ha => hgz a (hAG' ha)) ys n hys (hwt ▸ hfact)
        · exact hGdesc g (posCopy_mono_subset hg hGG') (fun a ha => hgz a (hGG' ha)) w hw hrw ys n hys hfact
    · let G' := insert t G
      have hGG' : G ⊆ G' := Finset.subset_insert t G
      refine ⟨G', ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with hwt | hw
        · exact hwt ▸ Finset.mem_insert_self t G
        · exact hGG' (hFG hw)
      · intro a ha
        rcases Finset.mem_insert.mp ha with hat | ha
        · exact hat ▸ (lim t ht_mem).trans_le py
        · exact hGlt a ha
      · intro g hg hgz w hw hrw ys n hys hfact
        rcases Finset.mem_insert.mp hw with hwt | hw
        · exact (hrt (hwt ▸ hrw)).elim
        · exact hGdesc g (posCopy_mono_subset hg hGG') (fun a ha => hgz a (hGG' ha)) w hw hrw ys n hys hfact

/-- Reflection transfer from `y` down to `p` using pointwise guarded descents below `p`. -/
theorem transfer_of_pointDescent (s : NextCut D r) (rp : r ≤ p) (py : p ≤ y)
    (ry : r < y) (yz : y ≤ z)
    (hpd : ∀ t, r ≤ t → t < p → ∃ bnd < y, PointDescent reg r z bnd t) :
    Transfers T r y p := by
  intro xs l ne lo hr F lim
  obtain ⟨A, bnd, ia, v⟩ := s.confined_support reg F
  obtain ⟨G, sub, small, k⟩ := guarded_support reg lim py (fun t ht hrt => hpd t hrt (lim t ht))
  let H := A ∪ G
  have sa : A ⊆ H := Finset.subset_union_left
  have sg : G ⊆ H := Finset.subset_union_right
  have sf := sub.trans sg
  have low (t) (j : t ∈ H) : t < y := (Finset.mem_union.mp j).elim
    (fun q => (bnd _ q).trans_lt ry) (fun q => small _ q)
  obtain ⟨g, u, m, w, j, t⟩ := bounded_refl
    (fun _ h => (lo _ h).2.trans_le (rp.trans py)) hr low
  have k' : PosCopy T H g := ⟨m, fun _ i h => w _ i (fun _ o => h.trans_le (lo _ o).1),
    fun _ _ a b => t _ _ b a⟩
  have gz' (w) (i : w ∈ H) : g w < z := (u _ i).trans_le yz
  have fixed := k'.2.1 _ (sa ia) (cov_step reg D).1
  have down := v _ _ (posCopy_mono_subset k' sa) _ s.right (fixed.trans_lt s.lt)
  have bound (w) (i : w ∈ H) (q : D ≤ w) : D ≤ g w := by
    rcases q.eq_or_lt with rfl | q
    exacts [fixed.ge, (fixed.symm.trans_lt (m _ (sa ia) _ i q)).le]
  have yes := Cut.preserve_high s.right s.left s.lt.le
    (posCopy_mono_param (cov_step reg D).1.le k') sf down bound
    (fun w hw hrw ys n hys hfact =>
      k g (posCopy_mono_subset k' sg) (fun a ha => gz' a (sg ha)) w hw hrw ys n hys hfact)
  let f (t) := if t < r then g t else t
  have below (a) (i : a ∈ F) : f a < p := by
    unfold f
    split
    · next h => exact (down _ i h).trans_le rp
    exact lim _ i
  refine ⟨f, yes.1, ?_, ?_, fun ys n old o => ⟨yes.2.2 _ _ o old.1, ?_⟩⟩
  · intro a' i h
    have b' := List.head_mem ne
    exact (if_pos ((h _ b').trans (lo _ b').2)).trans (w _ (sf i) h)
  · intro n a c ia ic q
    exact (if_pos (lo _ (List.mem_of_getElem? ic)).2).trans (j _ _ _ ia ic (sf q))
  intro w i
  obtain ⟨_, q, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? i)
  exact below _ (o _ q)

/-- One-step confined descent from `y` down to `p` using pointwise guarded descents below `p`. -/
theorem descend_step_of_pointDescent (s : NextCut D r) (rp : r ≤ p) (py : p ≤ y) (yz : y ≤ z)
    (hpd : ∀ t, r ≤ t → t < p → ∃ bnd < y, PointDescent reg r z bnd t)
    (lo : ∀ a ∈ xs, D ≤ a ∧ a < r) (v : Fact (xs ++ [y]) l) :
    Fact (xs ++ [p]) l := by
  rcases py.eq_or_lt with rfl | lt
  · exact v
  by_cases e : ∀ a ∈ xs, T ≤ a
  · exact (transfer_of_pointDescent reg s rp lt.le (rp.trans_lt lt) yz hpd).down
      s.right rp (fun _ i => ⟨e _ i, (lo _ i).2⟩) v
  rcases lt_or_ge (xs ++ [y]).length (l + 2) with n | n
  · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
      (shape_smaller (fact_shape v) (fun _ i => (lo _ i).2.trans_le rp))
  push Not at e
  obtain ⟨a, i, at'⟩ := e
  have da := (lo _ i).1.eq_of_not_lt fun o => (cov_step reg D).2 o at'
  obtain ⟨k, u, rfl⟩ := List.mem_iff_getElem.mp i
  have ll : l < xs.length := by simp at n; omega
  have first : xs[0] = D :=
    le_antisymm ((low_of_at (List.pairwise_append.mp (fact_shape v).1).1 u
      (Nat.zero_le _) le_rfl).trans da.ge) (lo _ (List.getElem_mem _)).1
  have sp := Cut.sparse s.left
  rw [← first] at sp
  have hsp := (sparse_row v n List.getLast?_concat
    (by rwa [List.getElem_append_left (show 0 < xs.length by omega)])).2
  rw [List.getElem_append_left ll] at hsp
  exact (hsp.2 ((lo _ (List.getElem_mem ll)).2.trans_le rp) lt).elim

/-- Block-extension lemma: given `PointDescent` below `c := crest reg b` and `DescendsTo D r z c`,
    extend both `DescendsTo D r z p` (for all `p ∈ [run reg c 2, crest reg c]`) and
    `PointDescent reg r z (crest reg c) t` (for all `t ∈ [r, crest reg c)`). -/
theorem block_extend_descent (s : NextCut D r) (hrc : r ≤ b) (hb_cut : Cut b)
    (hu : UnitLoss reg T b) (hact : Active (crest reg b))
    (hdesc_c : DescendsTo D r z (crest reg b))
    (hpd_below : ∀ t, r ≤ t → t < crest reg b → PointDescent reg r z (crest reg b) t) :
    (∀ p, run reg (crest reg b) 2 ≤ p → p ≤ crest reg (crest reg b) → DescendsTo D r z p) ∧
    (∀ t, r ≤ t → t < crest reg (crest reg b) → PointDescent reg r z (crest reg (crest reg b)) t) := by
  set c := crest reg b
  set c1 := run reg c 1
  set c2 := run reg c 2
  set c' := crest reg c
  have hDb : D < b := s.lt.trans_le hrc
  have hbc : b < c := lt_crest reg b
  have hrc_lt : r < c := hrc.trans_lt hbc
  have hc_c1 : c ⋖ c1 := by
    change c ⋖ run reg c 1
    rw [run_step_eq]; exact cov_step reg c
  have hc1_c2 : c1 ⋖ c2 := by
    change run reg c 1 ⋖ run reg c 2
    rw [run_step_eq]; exact cov_step reg (run reg c 1)
  have hc_c2 : c < c2 := hc_c1.1.trans hc1_c2.1
  have hc2_c' : c2 < c' := run_lt_crest reg c 2
  have hu2 : UnitLoss reg T c2 := block_two_unitLoss reg hDb hb_cut hu hact
  obtain ⟨A, hAle, hcA, hc1A, hc2A, hAguard⟩ := block_two_guard reg hDb hb_cut hu hact
  -- PointDescent at `c` with bound `c2`
  have hpd_c : PointDescent reg r z c2 c :=
    ⟨A, hAle, fun g hg hgz ys n hys hfact =>
      hdesc_c (g c) (hAguard g hg).1 (hgz c hcA).le ys n hys hfact⟩
  -- Descent at `c1` for any `y` with `c2 < y ≤ z`
  have hdesc_c1 : ∀ y, c2 < y → y ≤ z → ∀ (xs : List Ω) l,
      (∀ a ∈ xs, D ≤ a ∧ a < r) → Fact (xs ++ [y]) l → Fact (xs ++ [c1]) l := by
    intro y hc2y hyz xs l lo hfact
    refine descend_step_of_pointDescent reg s (hrc_lt.le.trans hc_c1.1.le)
      (hc1_c2.1.trans hc2y).le hyz ?_ lo hfact
    intro t hrt htc1
    have htle : t ≤ c := le_of_not_gt fun hgt => hc_c1.2 hgt htc1
    rcases htle.lt_or_eq with hlt | rfl
    · exact ⟨c, hc_c2.trans hc2y, hpd_below t hrt hlt⟩
    · exact ⟨c2, hc2y, hpd_c⟩
  -- PointDescent at `c1` with bound `c2`
  have hpd_c1 : PointDescent reg r z c2 c1 := by
    refine ⟨A, hAle, fun g hg hgz ys n hys hfact => ?_⟩
    rcases (hAguard g hg).2.1 with heq | hgt
    · rwa [heq] at hfact
    · exact hdesc_c1 (g c1) hgt (hgz c1 hc1A).le ys n hys hfact
  -- Well-founded induction on `p ∈ [c2, c']` for `DescendsTo D r z p`
  have hdesc_tail : ∀ p, c2 ≤ p → p ≤ c' → DescendsTo D r z p := by
    intro p
    induction p using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
    | h p ih =>
      intro hc2p hpc' y hpy hyz xs l lo hfact
      rcases hpy.eq_or_lt with rfl | hpy_lt
      · exact hfact
      have hc2y : c2 < y := hc2p.trans_lt hpy_lt
      refine descend_step_of_pointDescent reg s (hrc_lt.le.trans (hc_c2.le.trans hc2p))
        hpy hyz ?_ lo hfact
      intro t hrt htp
      rcases lt_or_ge t c with htc | hct
      · exact ⟨c, hc_c2.trans hc2y, hpd_below t hrt htc⟩
      · rcases hct.eq_or_lt with rfl | hct_lt
        · exact ⟨c2, hc2y, hpd_c⟩
        · have hc1_le : c1 ≤ t := le_of_not_gt fun hlt => hc_c1.2 hct_lt hlt
          rcases hc1_le.eq_or_lt with rfl | hc1_lt
          · exact ⟨c2, hc2y, hpd_c1⟩
          · have hc2_le : c2 ≤ t := le_of_not_gt fun hlt => hc1_c2.2 hc1_lt hlt
            have ht_lt_c' : t < crest reg c2 := (crest_run_eq reg c 2).symm ▸ (htp.trans_le hpc')
            have hfl : Floor T z t := (hu2.floor reg z).before_crest reg hc2_le ht_lt_c'
            have hdsc_t : DescendsTo D r z t := ih t htp hc2_le (htp.le.trans hpc')
            exact ⟨t, htp.trans hpy_lt, pointDescent_of_floor reg hfl hdsc_t⟩
  refine ⟨hdesc_tail, ?_⟩
  intro t hrt htc'
  rcases lt_or_ge t c with htc | hct
  · exact (hpd_below t hrt htc).mono_bound reg (hc_c2.le.trans hc2_c'.le)
  · rcases hct.eq_or_lt with rfl | hct_lt
    · exact hpd_c.mono_bound reg hc2_c'.le
    · have hc1_le : c1 ≤ t := le_of_not_gt fun hlt => hc_c1.2 hct_lt hlt
      rcases hc1_le.eq_or_lt with rfl | hc1_lt
      · exact hpd_c1.mono_bound reg hc2_c'.le
      · have hc2_le : c2 ≤ t := le_of_not_gt fun hlt => hc1_c2.2 hc1_lt hlt
        have ht_lt_c' : t < crest reg c2 := (crest_run_eq reg c 2).symm ▸ htc'
        have hfl : Floor T z t := (hu2.floor reg z).before_crest reg hc2_le ht_lt_c'
        exact (pointDescent_of_floor reg hfl (hdesc_tail t hc2_le htc'.le)).mono_bound reg htc'.le

end GuardedDescent

/-! ### Section 4: The `ω`-tower of active restarted crests `crestTower reg r k` -/

section CrestTower

/-- The `k`-th iterated crest above `r`: `crestTower reg r 0 = r`,
    `crestTower reg r (k + 1) = crest reg (crestTower reg r k)`. -/
noncomputable def crestTower (reg : Reg Ω) (r : Ω) (k : ℕ) : Ω :=
  (crest reg)^[k] r

theorem crestTower_zero (r : Ω) : crestTower reg r 0 = r := rfl

theorem crestTower_succ (r : Ω) (k : ℕ) :
    crestTower reg r (k + 1) = crest reg (crestTower reg r k) :=
  Function.iterate_succ_apply' (crest reg) k r

theorem crestTower_strictMono (r : Ω) : StrictMono (crestTower reg r) :=
  strictMono_nat_of_lt_succ fun k => by
    rw [crestTower_succ]
    exact lt_crest reg (crestTower reg r k)

theorem crestTower_ge (r : Ω) (k : ℕ) : r ≤ crestTower reg r k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact le_rfl
  · exact (crestTower_strictMono reg r hk).le

/-- Inductive invariant at stage `k` of the crest tower above `(s : NextCut D r, u : UnitLoss reg T r)`. -/
structure TowerInv (s : NextCut D r) (k : ℕ) : Prop where
  cut : Cut (crestTower reg r k)
  le_P : crestTower reg r k ≤ P
  no_triple_crossing : ∀ x y z, r ≤ x → x < crestTower reg r k → crestTower reg r k ≤ z →
    ¬ Fact [x, y, z] 1
  descends : ∀ z, DescendsTo D r z (crestTower reg r k)
  point_desc : ∀ z t, r ≤ t → t < crestTower reg r k →
    PointDescent reg r z (crestTower reg r k) t
  active_pos : 0 < k → Active (crestTower reg r k)
  unitLoss_pred : ∀ j, k = j + 1 →
    ∃ b, r ≤ b ∧ Cut b ∧ UnitLoss reg T b ∧ crest reg b = crestTower reg r k

/-- Helper: restart `Active` at a limit `L` whenever every triple ending at `L` with
    head `≥ D` has head `< r`, and `L` has a cofinal sequence of `p < L` with `DescendsTo D r L p`. -/
theorem active_of_no_high_triple_and_cofinal_descent (s : NextCut D r) {L : Ω}
    (hDL : D < L)
    (hno : ∀ x y, r ≤ x → x < L → ¬ Fact [x, y, L] 1)
    (hcof : ∀ F : Finset Ω, (∀ w ∈ F, w < L) →
      ∃ p < L, (∀ w ∈ F, w < p) ∧ DescendsTo D r L p) :
    Active L := by
  by_contra hno_act
  obtain ⟨F, _, hhi, hv⟩ := inactive_high reg hDL hno_act
  obtain ⟨p, hpL, hFp, hdesc⟩ := hcof F hv.1
  apply hv.2 p hpL hFp
  intro xs l hxs
  refine ⟨hxs.1, ?_⟩
  rcases lt_or_ge l xs.length with hlt | hge
  · have hq := pivot_triple hxs.2 (by simp; omega) (c := L) List.getLast?_concat
    rw [List.getElem_append_left (by omega), List.getElem_append_left hlt] at hq
    have h0_lt_L : xs[0] < L := (triple_shape hq).1.trans (triple_shape hq).2
    have h0_lt_r : xs[0] < r := by
      by_contra! hge_r
      exact hno xs[0] xs[l] hge_r h0_lt_L hq
    have hxs_lt_r : ∀ w ∈ xs, w < r := by
      have hcut := s.right hxs.2 (by simp; omega)
        ⟨xs[0], List.mem_append_left _ (List.getElem_mem (by omega)), h0_lt_r⟩
      rwa [List.dropLast_concat] at hcut
    exact hdesc L hpL.le le_rfl xs l (fun w hw => ⟨hhi w (hxs.1 w hw), hxs_lt_r w hw⟩) hxs.2
  · exact (fact_iff_shape_of_len_lt (by simp; omega)).mpr
      (shape_smaller (fact_shape hxs.2) (fun w hw => hFp w (hxs.1 w hw)))

/-- Master induction: `TowerInv reg s k` holds for every `k : ℕ`. -/
theorem tower_inv (u : UnitLoss reg T r) (s : NextCut D r) :
    ∀ k : ℕ, TowerInv reg s k
  | 0 => by
    refine ⟨s.right, (u.bound reg (after_D_countable reg)).le, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z hrx hxr
      exact (hrx.not_gt hxr).elim
    · intro z
      exact s.later reg u le_rfl (lt_crest reg r).le
    · intro z t hrt htr
      exact (hrt.not_gt htr).elim
    · intro h0; exact (Nat.lt_irrefl 0 h0).elim
    · intro j hj; exact (Nat.succ_ne_zero j hj.symm).elim
  | 1 => by
    have hcr1 : crestTower reg r 1 = crest reg r := rfl
    have hc_cut : Cut (crest reg r) := u.crest_cut reg s.right s.lt
    have hc_leP : crest reg r ≤ P := crest_le fun n => (u.steps reg n).bound reg (after_D_countable reg)
    have hc_act : Active (crest reg r) := u.restart reg s
    refine ⟨hc_cut, hc_leP, ?_, ?_, ?_, fun _ => hc_act, ?_⟩
    · intro x y z hrx hxc hcz hfact
      rcases hrx.eq_or_lt with rfl | hrx_lt
      · exact u.inactive reg s.lt ⟨y, (triple_shape hfact).1, (show Pin r y from ⟨z, hfact⟩).reach⟩
      · obtain ⟨n, hn⟩ := before_crest hxc
        obtain ⟨q, hq⟩ := run_limit reg hrx_lt hn
        exact no_triple_succ hq y z hfact
    · intro z
      exact s.later reg u (lt_crest reg r).le le_rfl
    · intro z t hrt htc
      have hfl : Floor T z t := (u.floor reg z).before_crest reg hrt htc
      have hdsc : DescendsTo D r z t := s.later reg u hrt htc.le
      exact (pointDescent_of_floor reg hfl hdsc).mono_bound reg htc.le
    · intro j hj
      exact ⟨r, le_rfl, s.right, u, rfl⟩
  | k + 2 => by
    have ih := tower_inv u s (k + 1)
    set c := crestTower reg r (k + 1)
    set c' := crestTower reg r (k + 2)
    have hc'_eq : c' = crest reg c := crestTower_succ reg r (k + 1)
    obtain ⟨b, hrb, hb_cut, hu_b, hbc_eq⟩ := ih.unitLoss_pred k rfl
    have hbc_c : crest reg b = c := hbc_eq
    have hDb : D < b := s.lt.trans_le hrb
    have hc_act : Active (crest reg b) := hbc_c.symm ▸ ih.active_pos (Nat.succ_pos k)
    have hu2 : UnitLoss reg T (run reg c 2) := hbc_c ▸ block_two_unitLoss reg hDb hb_cut hu_b hc_act
    have hc2_cut : Cut (run reg c 2) := hbc_c ▸ block_two_cut reg hDb hb_cut hu_b hc_act
    have hcr_c2 : crest reg (run reg c 2) = c' := by
      rw [crest_run_eq, ← hc'_eq]
    have hc'_props := block_crest_cut_and_empty reg hDb hb_cut hu_b hc_act
    have hc'_cut : Cut c' := hc'_eq ▸ hbc_c ▸ hc'_props.1
    have hc'_leP : c' ≤ P := hc'_eq ▸ hbc_c ▸ hc'_props.2.2
    have hno_cross : ∀ x y z, r ≤ x → x < c' → c' ≤ z → ¬ Fact [x, y, z] 1 := by
      intro x y z hrx hxc' hc'z hfact
      rcases lt_or_ge x c with hxc | hcx
      · exact ih.no_triple_crossing x y z hrx hxc ((lt_crest reg c).le.trans (hc'_eq ▸ hc'z)) hfact
      · rcases hcx.eq_or_lt with rfl | hcx_lt
        · have huniq := ((hbc_c ▸ block_triple_unique reg hDb hb_cut hu_b hc_act).mp hfact).2
          have hz_lt : z < c' := huniq ▸ (hc'_eq ▸ run_lt_crest reg c 2)
          exact hz_lt.not_ge hc'z
        · obtain ⟨n, hn⟩ := before_crest (hc'_eq ▸ hxc')
          obtain ⟨q, hq⟩ := run_limit reg hcx_lt hn
          exact no_triple_succ hq y z hfact
    have hext : ∀ z, (∀ p, run reg c 2 ≤ p → p ≤ c' → DescendsTo D r z p) ∧
        (∀ t, r ≤ t → t < c' → PointDescent reg r z c' t) := by
      intro z
      have h := block_extend_descent reg s hrb hb_cut hu_b hc_act
        (hbc_eq.symm ▸ ih.descends z) (hbc_eq.symm ▸ ih.point_desc z)
      rw [hbc_c, ← hc'_eq] at h
      exact h
    have hc'_act : Active c' := by
      refine active_of_no_high_triple_and_cofinal_descent reg s
        (s.lt.trans (crestTower_strictMono reg r (Nat.succ_pos (k + 1))))
        (fun x y hrx hxc' => hno_cross x y c' hrx hxc' le_rfl) ?_
      intro F hF
      obtain ⟨n, hn⟩ := crest_bound (hc'_eq ▸ hF)
      refine ⟨run reg c (n + 2), hc'_eq ▸ run_lt_crest reg c (n + 2), ?_, ?_⟩
      · intro w hw
        have h1 : run reg c n < run reg c (n + 2) :=
          (run_cov reg c n).1.trans (run_cov reg c (n + 1)).1
        exact (hn w hw).trans_lt h1
      · exact (hext c').1 (run reg c (n + 2))
          (run_add reg c 2 n ▸ run_ge reg (run reg c 2) n)
          (hc'_eq ▸ (run_lt_crest reg c (n + 2)).le)
    refine ⟨hc'_cut, hc'_leP, hno_cross,
      fun z => (hext z).1 c' (hc'_eq ▸ (run_lt_crest reg c 2).le) le_rfl,
      fun z => (hext z).2, fun _ => hc'_act, ?_⟩
    intro j hj
    exact ⟨run reg c 2, (crestTower_ge reg r (k + 1)).trans (run_ge reg c 2),
      hc2_cut, hu2, hcr_c2⟩

/-- **Second-crest restart**: resolves the open question of `ImageCoreCrestBlockExact`. -/
theorem second_crest_active (u : UnitLoss reg T r) (s : NextCut D r) :
    Active (crest reg (crest reg r)) :=
  (tower_inv reg u s 2).active_pos (by omega)

/-- Every finite crest `crestTower reg r (k + 1)` in the `ω`-tower is an active,
    `EmptyBelow` cut strictly below `P`, with `¬UnitLoss reg T`, unique triple
    `[c, run reg c 1, run reg c 2]`, `UnitLoss reg T (run reg c 2)`, and `NextCut c (run reg c 2)`. -/
theorem crestTower_succ_properties (u : UnitLoss reg T r) (s : NextCut D r) (k : ℕ) :
    let c := crestTower reg r (k + 1)
    Cut c ∧ Active c ∧ EmptyBelow c ∧ ¬ UnitLoss reg T c ∧
    Pin c (stepUp reg c) ∧ c < P ∧
    Fact [c, run reg c 1, run reg c 2] 1 ∧
    UnitLoss reg T (run reg c 2) ∧
    NextCut c (run reg c 2) := by
  intro c
  have hinv := tower_inv reg u s (k + 1)
  have hact : Active c := hinv.active_pos (Nat.succ_pos k)
  have hDc : D < c := s.lt.trans (crestTower_strictMono reg r (Nat.succ_pos k))
  have hnoU : ¬ UnitLoss reg T c := fun hu => hu.inactive reg hDc hact
  have hpin : Pin c (stepUp reg c) := Cut.first_pin reg hinv.cut hact
  obtain ⟨b, hrb, hb_cut, hu_b, hbc_eq⟩ := hinv.unitLoss_pred k rfl
  have hbc_c : crest reg b = c := hbc_eq
  have hDb : D < b := s.lt.trans_le hrb
  have hact' : Active (crest reg b) := hbc_c.symm ▸ hact
  have htr : Fact [c, run reg c 1, run reg c 2] 1 := hbc_c ▸ block_triple reg hDb hb_cut hu_b hact'
  have hu2 : UnitLoss reg T (run reg c 2) := hbc_c ▸ block_two_unitLoss reg hDb hb_cut hu_b hact'
  have hnc : NextCut c (run reg c 2) := hbc_c ▸ block_nextCut reg hDb hb_cut hu_b hact'
  have hc_lt_P : c < P :=
    (run_ge reg c 2).trans_lt (hu2.bound reg (after_D_countable reg))
  have hempty : EmptyBelow c := by
    dsimp only [c]
    rw [crestTower_succ]
    exact empty_crest reg (crestTower reg r k)
  exact ⟨hinv.cut, hact, hempty, hnoU, hpin, hc_lt_P, htr, hu2, hnc⟩

theorem crestTower_lt_P (u : UnitLoss reg T r) (s : NextCut D r) (k : ℕ) :
    crestTower reg r k < P := by
  cases k with
  | zero => exact u.bound reg (after_D_countable reg)
  | succ k => exact (crestTower_succ_properties reg u s k).2.2.2.2.2.1

end CrestTower

/-! ### Section 5: The `ω²`-limit `crestTowerSup reg r` and coherent-limit starts -/

section OmegaSquaredLimit

/-- The `ω²`-limit above `r`: the least strict upper bound of `crestTower reg r`. -/
noncomputable def crestTowerSup (reg : Reg Ω) (r : Ω) : Ω :=
  wellFounded_lt.min {p | ∀ k, crestTower reg r k < p} (by
    obtain ⟨p, t⟩ := reg _ (Set.countable_range (crestTower reg r))
    exact ⟨p, fun k => t _ ⟨k, rfl⟩⟩)

theorem crestTower_lt_sup (r : Ω) (k : ℕ) : crestTower reg r k < crestTowerSup reg r :=
  (show crestTowerSup reg r ∈ {p | ∀ i, crestTower reg r i < p} from wellFounded_lt.min_mem _ _) k

theorem crestTowerSup_le {x : Ω} (h : ∀ k, crestTower reg r k < x) :
    crestTowerSup reg r ≤ x :=
  wellFounded_lt.min_le (s := {p | ∀ k, crestTower reg r k < p}) h

theorem before_crestTowerSup {x : Ω} (h : x < crestTowerSup reg r) :
    ∃ k, x < crestTower reg r k := by
  by_contra! hall
  have hlt : ∀ k, crestTower reg r k < stepUp reg x :=
    fun k => (hall k).trans_lt (cov_step reg x).1
  have hle : crestTowerSup reg r ≤ stepUp reg x := crestTowerSup_le reg hlt
  have hlt' : ∀ k, crestTower reg r k < x := fun k =>
    (crestTower_strictMono reg r (Nat.lt_succ_self k)).trans_le (hall (k + 1))
  exact h.not_ge (crestTowerSup_le reg hlt')

theorem crestTowerSup_bound {F : Finset Ω} (low : ∀ x ∈ F, x < crestTowerSup reg r) :
    ∃ k, ∀ x ∈ F, x < crestTower reg r k := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨k, hk⟩ := before_crestTowerSup reg (low _ (F.max'_mem hne))
  exact ⟨k, fun x hx => (F.le_max' x hx).trans_lt hk⟩

/-- `Cut`, `≤ P`, no high crossing triples, `DescendsTo`, `Active`, `¬UnitLoss`, `Pin`,
    `¬EmptyBelow`, and `¬Contact` at the `ω²`-limit `crestTowerSup reg r`. -/
theorem crestTowerSup_properties (u : UnitLoss reg T r) (s : NextCut D r) :
    let L := crestTowerSup reg r
    Cut L ∧ L ≤ P ∧
    (∀ x y z, r ≤ x → x < L → L ≤ z → ¬ Fact [x, y, z] 1) ∧
    (∀ z, DescendsTo D r z L) ∧
    Active L ∧ ¬ UnitLoss reg T L ∧ Pin L (stepUp reg L) ∧
    ¬ EmptyBelow L ∧ ¬ Contact L := by
  intro L
  have hDL : D < L := s.lt.trans (crestTower_lt_sup reg r 0)
  have hcut : Cut L := by
    intro zs l hfact hlen ⟨a, ha, haL⟩ x hx
    obtain ⟨k, hak⟩ := before_crestTowerSup reg haL
    exact ((tower_inv reg u s k).cut hfact hlen ⟨a, ha, hak⟩ x hx).trans
      (crestTower_lt_sup reg r k)
  have hleP : L ≤ P := crestTowerSup_le reg (crestTower_lt_P reg u s)
  have hno : ∀ x y z, r ≤ x → x < L → L ≤ z → ¬ Fact [x, y, z] 1 := by
    intro x y z hrx hxL hLz hfact
    obtain ⟨k, hxk⟩ := before_crestTowerSup reg hxL
    exact (tower_inv reg u s k).no_triple_crossing x y z hrx hxk
      ((crestTower_lt_sup reg r k).le.trans hLz) hfact
  have hdesc : ∀ z, DescendsTo D r z L := by
    intro z y hLy hyz xs l lo hfact
    rcases hLy.eq_or_lt with rfl | hLy_lt
    · exact hfact
    refine descend_step_of_pointDescent reg s (crestTower_lt_sup reg r 0).le hLy hyz ?_ lo hfact
    intro t hrt htL
    obtain ⟨k, htk⟩ := before_crestTowerSup reg htL
    exact ⟨crestTower reg r k, (crestTower_lt_sup reg r k).trans hLy_lt,
      (tower_inv reg u s k).point_desc z t hrt htk⟩
  have hact : Active L := by
    refine active_of_no_high_triple_and_cofinal_descent reg s hDL
      (fun x y hrx hxL => hno x y L hrx hxL le_rfl) ?_
    intro F hF
    obtain ⟨k, hk⟩ := crestTowerSup_bound reg hF
    exact ⟨crestTower reg r k, crestTower_lt_sup reg r k, hk, (tower_inv reg u s k).descends L⟩
  have hnoU : ¬ UnitLoss reg T L := fun hu => hu.inactive reg hDL hact
  have hpin : Pin L (stepUp reg L) := Cut.first_pin reg hcut hact
  have hnot_empty : ¬ EmptyBelow L := by
    rintro ⟨b, hbL, hnone⟩
    obtain ⟨k, hbk⟩ := before_crestTowerSup reg hbL
    have hbk' : b < crestTower reg r (k + 1) :=
      hbk.trans (crestTower_strictMono reg r (Nat.lt_succ_self k))
    have htr := (crestTower_succ_properties reg u s k).2.2.2.2.2.2.1
    have hz_le : run reg (crestTower reg r (k + 1)) 2 ≤ L := by
      have h1 : run reg (crestTower reg r (k + 1)) 2 < crestTower reg r (k + 2) := by
        rw [crestTower_succ reg r (k + 1)]; exact run_lt_crest reg _ 2
      exact (h1.trans (crestTower_lt_sup reg r (k + 2))).le
    exact hnone (crestTower reg r (k + 1)) hbk' _ _ hz_le htr
  have hnot_contact : ¬ Contact L := by
    intro hcont
    have hrL : r < L := crestTower_lt_sup reg r 0
    obtain ⟨x, y, hfact, hgt, _⟩ := hcont {r} (by simp [hrL])
    have hrx : r < x := hgt r (by simp)
    have hxL : x < L := (triple_shape hfact).1.trans (triple_shape hfact).2
    exact hno x y L hrx.le hxL le_rfl hfact
  exact ⟨hcut, hleP, hno, hdesc, hact, hnoU, hpin, hnot_empty, hnot_contact⟩

/-- Coherent-limit component starts across the entire `ω`-tower and at the `ω²`-limit `crestTowerSup reg r`. -/
theorem crestTower_initial_in_limit (u : UnitLoss reg T r) (s : NextCut D r)
    (h : Coherent D U) (e : ExactHigh D U) (sep : ¬ SameComponent reg U D r) :
    (∀ k n, Initial reg U (run reg (crestTower reg r (k + 1)) (n + 3))) ∧
    (∀ k, Initial reg U (crestTower reg r (k + 1))) ∧
    Initial reg U (crestTowerSup reg r) := by
  have htail : ∀ k n, Initial reg U (run reg (crestTower reg r (k + 1)) (n + 3)) := by
    intro k n
    have hu2 := (crestTower_succ_properties reg u s k).2.2.2.2.2.2.2.1
    have hrc2 : r ≤ run reg (crestTower reg r (k + 1)) 2 :=
      (crestTower_ge reg r (k + 1)).trans (run_ge reg _ 2)
    have hDc2 : D ≤ run reg (crestTower reg r (k + 1)) 2 := s.lt.le.trans hrc2
    have sep2 : ¬ SameComponent reg U D (run reg (crestTower reg r (k + 1)) 2) :=
      fun v => sep (v.convex reg h s.lt.le hrc2)
    have hstep := hu2.starts reg h e hDc2 sep2 n
    rwa [run_add] at hstep
  have hcrest : ∀ k, Initial reg U (crestTower reg r (k + 1)) := by
    intro k
    cases k with
    | zero =>
      intro b hb hsame
      obtain ⟨n, hn⟩ := before_crest hb
      have h1 : b < run reg r (n + 1) := hn.trans_lt (run_cov reg r n).1
      exact u.starts reg h e s.lt.le sep n b h1
        (hsame.convex reg h h1.le (run_lt_crest reg r (n + 1)).le)
    | succ k =>
      intro b hb hsame
      have hb' : b < crest reg (crestTower reg r (k + 1)) := crestTower_succ reg r (k + 1) ▸ hb
      obtain ⟨n, hn⟩ := before_crest hb'
      have h1 : run reg (crestTower reg r (k + 1)) n <
          run reg (crestTower reg r (k + 1)) (n + 3) :=
        (run_cov reg _ n).1.trans ((run_cov reg _ (n + 1)).1.trans (run_cov reg _ (n + 2)).1)
      have hb_lt : b < run reg (crestTower reg r (k + 1)) (n + 3) := hn.trans_lt h1
      have hlt_c : run reg (crestTower reg r (k + 1)) (n + 3) < crestTower reg r (k + 2) := by
        rw [crestTower_succ reg r (k + 1)]; exact run_lt_crest reg _ (n + 3)
      exact htail k n b hb_lt (hsame.convex reg h hb_lt.le hlt_c.le)
  have hsup : Initial reg U (crestTowerSup reg r) := by
    intro b hb hsame
    obtain ⟨k, hbk⟩ := before_crestTowerSup reg hb
    have hbk' : b < crestTower reg r (k + 1) :=
      hbk.trans (crestTower_strictMono reg r (Nat.lt_succ_self k))
    exact hcrest k b hbk'
      (hsame.convex reg h hbk'.le (crestTower_lt_sup reg r (k + 1)).le)
  exact ⟨htail, hcrest, hsup⟩

end OmegaSquaredLimit

end LogicUnity.CrossRepo.ImageCoreCrestTowerRestart

#print axioms LogicUnity.CrossRepo.ImageCoreCrestTowerRestart.block_two_unitLoss
#print axioms LogicUnity.CrossRepo.ImageCoreCrestTowerRestart.block_two_guard
#print axioms LogicUnity.CrossRepo.ImageCoreCrestTowerRestart.block_extend_descent
#print axioms LogicUnity.CrossRepo.ImageCoreCrestTowerRestart.tower_inv
#print axioms LogicUnity.CrossRepo.ImageCoreCrestTowerRestart.second_crest_active
#print axioms LogicUnity.CrossRepo.ImageCoreCrestTowerRestart.crestTower_succ_properties
#print axioms LogicUnity.CrossRepo.ImageCoreCrestTowerRestart.crestTowerSup_properties
#print axioms LogicUnity.CrossRepo.ImageCoreCrestTowerRestart.crestTower_initial_in_limit
