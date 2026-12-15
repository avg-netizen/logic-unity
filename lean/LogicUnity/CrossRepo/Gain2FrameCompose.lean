import LogicUnity.CrossRepo.Gain2PtOmegaLimit

/-! **Frozen layers compose additively** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-FRAME-draft.md`).

A layer `pv c B` of `evq`'s extra reading is *frozen* when its trailing count does not
depend on the point, `c = fun _ => τ`; then `pv c B = pdeep τ B`. This file proves the
two general laws that make frozen layers harmless:

* **`pdeep_comp`**: `pdeep c (pdeep a B) ≤ pdeep (a + c) B`. With `pdeep_add`
  (`Gain2PtOmegaDeep`) this is an equality in the `MLe` order: stacked constant counts
  are one constant count, their sum.
* **`hd_pdeep`**: a plain head next to a frozen stack is absorbed into its base:
  `hd A (pdeep τ M) ≤ pdeep τ (hd A M)`.
* **`frozen_two`**: hence two adjacent frozen layers of `evq`'s shape
  `pdeep τ (hd A (pdeep τ' M))` are at most one frozen layer `pdeep (τ' + τ) (hd A M)`.

The list-level consequence (`Gain2FrameLocal.frozen_collapse`) is that any run of
frozen layers at the top of a spine is one frozen layer. -/
namespace LogicUnity.CrossRepo.Gain2FrameCompose

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (pStem)
open LogicUnity.CrossRepo.DeepRequestsBound (Good TGood TLe LeFrom)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep
open LogicUnity.CrossRepo.Gain2PtOmegaValue (mle_trans)

private abbrev O := Ordinal.{0}

/-- A constant trailing count read at the point is the plain transfinite iteration. -/
theorem pv_const (τ : O) (B : Map) : pv (fun _ => τ) B = pdeep τ B := rfl

/-- **Frozen counts compose**: `c` trailing chains of `a`-chains are at most `a + c`
trailing chains. -/
theorem pdeep_comp {B : Map} (hB : RMap B) (a : O) (σ : O) :
    ∀ c, MLe σ (pdeep c (pdeep a B)) (pdeep (a + c) B) := by
  have hA := pdeep_rmap hB a
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => rw [add_zero, pdeep_zero]; exact hA.le σ
  | add_one c ih =>
    intro Y Y' V V' hY hY' hV hV' leY VV
    have it : ∀ n, TLe σ (pit c (pdeep a B) Y V n) (pit (a+c) B Y' V' n) := by
      intro n
      induction n with
      | zero => exact ih Y Y' V V' hY hY' hV hV' leY VV
      | succ n ihn =>
        rw [pit_succ, pit_succ]
        exact ih _ _ _ _ (iter_rs (pdeep_rmap hA c) hY hV n)
          (iter_rs (pdeep_rmap hB (a+c)) hY' hV' n) monotone_const monotone_const ihn
          (fun _ => le_rfl)
    rw [← add_assoc, pdeep_succ_fun, pdeep_succ_fun]
    exact tle_iSup _ _ it
  | limit l hl ih =>
    intro Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx
    rw [pdeep_limit hl]
    apply Ordinal.iSup_le
    rintro ⟨μ, hμ⟩
    dsimp only
    exact (ih μ hμ Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx).trans
      (pdeep_mono hB hY' hV' hg' x (a + l) (add_le_add_right hμ.le a))

/-- **A plain head beside a frozen stack is absorbed into its base.** -/
theorem hd_pdeep {A : O → O} (hA : Monotone A) {M : Map} (hM : RMap M) (hE : WMap M) (τ σ : O) :
    MLe σ (hd A (pdeep τ M)) (pdeep τ (hd A M)) := by
  have hH : RMap (hd A M) := hd_rmap hA hE
  intro Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx
  refine max_le ?_ ?_
  · -- the plain head: one `hd A M`-head, which is `pdeep 0`
    have h1 := hd_ge_left (A := A) (E := M) hY hY' leY VV g g' hg hg' gg x hx
    have h2 : hd A M Y' V' g' x ≤ pdeep τ (hd A M) Y' V' g' x := by
      have := pdeep_mono hH hY' hV' hg' x τ (zero_le : (0 : O) ≤ τ)
      rwa [pdeep_zero] at this
    exact h1.trans h2
  · -- the frozen stack over `M` is below the frozen stack over `hd A M`
    have le : MLe σ M (hd A M) := fun Y Y' V V' hY hY' hV hV' leY VV =>
      hd_ge_right (hM.le σ Y Y' V V' hY hY' hV hV' leY VV)
    exact pdeep_le_same hM hH le τ Y Y' V V' hY hY' hV hV' leY VV g g' hg hg' gg x hx

/-- A regular head map is a weakly regular extra reading. -/
theorem rmap_wmap {M : Map} (hM : RMap M) : WMap M where
  mono Y V hY hV g hg := ((hM.rs Y V hY hV).2.1 g hg).2
  exc Y V hY hV g hg := ((hM.rs Y V hY hV).2.2.2 g hg).2.2
  le := hM.le

/-- **Two adjacent frozen layers are one.** In `evq`'s shape a frozen layer is
`pdeep τ (hd A E)` (a count over a head whose extra reading is `E`). If `E` is itself a
frozen layer `pdeep τ' M`, the two collapse to `pdeep (τ' + τ) (hd A M)`. -/
theorem frozen_two {A : O → O} (hA : Monotone A) {M : Map} (hM : RMap M) (τ τ' σ : O) :
    MLe σ (pdeep τ (hd A (pdeep τ' M))) (pdeep (τ' + τ) (hd A M)) := by
  have hE := rmap_wmap hM
  have hH : RMap (hd A M) := hd_rmap hA hE
  have hP : RMap (hd A (pdeep τ' M)) := hd_rmap hA (rmap_wmap (pdeep_rmap hM τ'))
  exact mle_trans (pdeep_le_same hP (pdeep_rmap hH τ') (hd_pdeep hA hM hE τ' σ) τ)
    (pdeep_comp hH τ' σ τ)

end LogicUnity.CrossRepo.Gain2FrameCompose

#print axioms LogicUnity.CrossRepo.Gain2FrameCompose.pdeep_comp
#print axioms LogicUnity.CrossRepo.Gain2FrameCompose.hd_pdeep
#print axioms LogicUnity.CrossRepo.Gain2FrameCompose.frozen_two
