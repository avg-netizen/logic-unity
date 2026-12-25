import LogicUnity.CrossRepo.RoadCrossRootWqoECompAgree
/-!
# CROSS-ROOT: `covE` and `covA` do NOT agree on all of `OrdA`

This resolves Row 18 of `BLOCKED-OPUS56.md` (open item 1 of `N:cove-computable`),
refuting the conjecture that `RoadCrossRootWqoECompAgree.agree` extends to all of `OrdA`.

## Mechanism
For any valid, stable, linked block `U` with `stem ++ U ∈ OrdA` and `U ∉ BlkA`,
applying `omegaPointer` `n` times appends `[nodeRow 3 (slot U), ..., nodeRow 3 (slot U + n - 1)]`,
each of which equals `relabel 0 (j - 4) oneRow`.
* `parseA` can only strip `omegaPointer` one row at a time (sequentially, linear in `n`),
  so `parseA` needs budget `2 + n` on `P_n := iterOmega n (stem ++ Count.cubeU)`.
* `prsE` parses the suffix of `n` copies of `relabel 0 (j - 4) oneRow` via `rdCat` in a
  balanced binary tree (logarithmic in `n`), so at `n = 6` (`P` has 12 rows), `prsE 8 P`
  succeeds via `overE (rd 7).1` returning a non-leaf term before `parseA 7 P` succeeds.
* Pairing `P` with `Q := iterOmega 6 (inflate (stem ++ Count.cubeU) Above.leaf)` (13 rows),
  whose lifted row fails `formOK` so `overE` never fires on `Q`, gives `treeE Q = .leaf b`,
  whence `covE P Q = false` while `covA P Q = true`.

## Main results
* `P_ordA`, `Q_ordA`: both concrete tapes lie in `OrdA` (`P.length = 12`, `Q.length = 13`).
* `covA_P_Q`: `covA P Q P_ordA Q_ordA = true`.
* `covE_P_Q`: `covE P Q (ordA_ordE P_ordA) (ordA_ordE Q_ordA) = false`.
* **`covE_ne_covA_on_ordA`**: `∃ P Q (p : OrdA P) (q : OrdA Q), covE P Q (ordA_ordE p) (ordA_ordE q) = false ∧ covA P Q p q = true`.
-/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.GeminiCrossRootCovECovAAgree
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawCallOrder RawLiteralReach RawStableFrontier
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour
open LogicUnity.CrossRepo.RoadCrossRoot.WqoE
open LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone
  (ATree parseA parseALeaf parseBlk parseBlkLeaf parseBlkCut omegaA sumA backA covA treeA)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer unlayer_relabel)
open LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 (Stable stable_of_local)

/-! ## Concrete counterexample tapes -/

/-- Six-row tape `stem ++ Count.cubeU`, in `OrdA` via one rule-5 step to a `WideT` block. -/
def P0 : Pat := stem ++ Count.cubeU

/-- One-row isolated suffix `Above.leaf = [([0, 1, 2, 3, 4], 2)]`, with `base ++ D0 = stem`. -/
def D0 : Pat := BOPath.Above.leaf

/-- Seven-row isolated sum `inflate P0 D0`, whose lifted row `([0, 1, 6, 7, 8], 2)` fails `formOK`. -/
def R0 : Pat := inflate P0 D0

/-- Apply `omegaPointer` `n` times to a tape starting with `base`. -/
def iterOmega : ℕ → Pat → Pat
  | 0, X => X
  | n + 1, X => omegaPointer ((iterOmega n X).drop 2)

/-- Twelve-row tape in `OrdA` where `prsE` beats `parseA` via `rdCat`. -/
def P : Pat := iterOmega 6 P0

/-- Thirteen-row tape in `OrdA` where `overE` never fires, so `treeE Q` is a `.leaf`. -/
def Q : Pat := iterOmega 6 R0

/-! ## Membership in `OrdA` -/

private def cubeW : Pat := [([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 6, 7], 3)]

theorem P0_ordA : OrdA P0 := by
  have hw : OrdA (stem ++ cubeW) :=
    BlkA.ordA (.leaf (.inr (Count.wide_run (by decide +kernel))))
  have hv : Valid P0 := valid_iff_syntax.mpr (by decide)
  have hc : childOf P0 = some (stem ++ cubeW) := by decide
  exact .back hw hv (childOf_iff.mp hc)

theorem D0_ordA : OrdA (base ++ D0) := by
  have hb : BlkA [] := Wide.blkA_iff.mp (by decide)
  exact BlkA.ordA hb

theorem R0_ordA : OrdA R0 :=
  .add P0_ordA D0_ordA (stable_of_local (by decide)) (isolatedOK_iff.mp (by decide))

private theorem stepOmega_ordA {X : Pat} (hX : OrdA X)
    (heq : base ++ X.drop 2 = X)
    (hs : stableOK X = true)
    (hi : isolatedOK (X.drop 2) = true)
    (hl : 0 < (X.drop 2).length) :
    OrdA (omegaPointer (X.drop 2)) := by
  have hX' : OrdA (base ++ X.drop 2) := heq.symm ▸ hX
  exact .times hX' ((stableOK_iff hX'.valid).mp (heq.symm ▸ hs)) (isolatedOK_iff.mp hi) hl

theorem P_ordA : OrdA P := by
  have h1 : OrdA (iterOmega 1 P0) := stepOmega_ordA P0_ordA rfl (by decide) (by decide) (by decide)
  have h2 : OrdA (iterOmega 2 P0) := stepOmega_ordA h1 rfl (by decide) (by decide) (by decide)
  have h3 : OrdA (iterOmega 3 P0) := stepOmega_ordA h2 rfl (by decide) (by decide) (by decide)
  have h4 : OrdA (iterOmega 4 P0) := stepOmega_ordA h3 rfl (by decide) (by decide) (by decide)
  have h5 : OrdA (iterOmega 5 P0) := stepOmega_ordA h4 rfl (by decide) (by decide) (by decide)
  exact stepOmega_ordA h5 rfl (by decide) (by decide) (by decide)

theorem Q_ordA : OrdA Q := by
  have h1 : OrdA (iterOmega 1 R0) := stepOmega_ordA R0_ordA rfl (by decide) (by decide) (by decide)
  have h2 : OrdA (iterOmega 2 R0) := stepOmega_ordA h1 rfl (by decide) (by decide) (by decide)
  have h3 : OrdA (iterOmega 3 R0) := stepOmega_ordA h2 rfl (by decide) (by decide) (by decide)
  have h4 : OrdA (iterOmega 4 R0) := stepOmega_ordA h3 rfl (by decide) (by decide) (by decide)
  have h5 : OrdA (iterOmega 5 R0) := stepOmega_ordA h4 rfl (by decide) (by decide) (by decide)
  exact stepOmega_ordA h5 rfl (by decide) (by decide) (by decide)

/-! ## Monotonicity of `WqoE.rd` and explicit `(prsE 8 P).isSome = true` -/

private theorem rd_up : ∀ k,
    (∀ U, ((WqoE.rd k).1 U).isSome = true → ((WqoE.rd (k + 1)).1 U).isSome = true) ∧
    (∀ j V, ((WqoE.rd k).2 j V).isSome = true → ((WqoE.rd (k + 1)).2 j V).isSome = true)
  | 0 => ⟨fun _ h => by simp [WqoE.rd] at h, fun _ _ h => by simp [WqoE.rd] at h⟩
  | k + 1 => by
    obtain ⟨ihb, ihw⟩ := rd_up k
    have hpart : ∀ p j V, (rdPart (WqoE.rd k).1 p j V).isSome = true →
        (rdPart (WqoE.rd (k + 1)).1 p j V).isSome = true := by
      intro p j V
      unfold rdPart
      exact upI (upM (ihb _))
    constructor
    · intro U
      change (WqoE.rdB (WqoE.rd k).1 (WqoE.rd k).2 (rdA k) U).isSome = true →
        (WqoE.rdB (WqoE.rd (k + 1)).1 (WqoE.rd (k + 1)).2 (rdA (k + 1)) U).isSome = true
      unfold WqoE.rdB
      refine upI (upO (upO (upI (upM fun h => ?_)) (upF (fun i => ?_) _)) ?_)
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
        exact rdA_done (parseA_up k _ (by rw [rdA_some ha]; rfl))
      · unfold rdCut
        split
        · exact id
        · exact upB (ihb _) (ihw _ _)
      · cases next5 U with
        | none => exact id
        | some W => exact ihb W
    · intro j V
      change (WqoE.rdW (WqoE.rd k).1 (WqoE.rd k).2 j V).isSome = true →
        (WqoE.rdW (WqoE.rd (k + 1)).1 (WqoE.rd (k + 1)).2 j V).isSome = true
      unfold WqoE.rdW
      refine upO (upO (upO (upO id (hpart false j V)) (hpart true j V))
        (upO (upI (upM (ihw j _))) (upI (upM (ihw j _))))) (upF (fun i => ?_) _)
      unfold rdCat
      exact upB (ihw j _) (ihw (j + i) _)

private theorem rdB_ge {k l : ℕ} {U : Pat} (h : ((WqoE.rd k).1 U).isSome = true) (hle : k ≤ l) :
    ((WqoE.rd l).1 U).isSome = true := by
  induction l, hle using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact (rd_up l).1 U ih

private theorem rdW_ge {k l j : ℕ} {V : Pat} (h : ((WqoE.rd k).2 j V).isSome = true) (hle : k ≤ l) :
    ((WqoE.rd l).2 j V).isSome = true := by
  induction l, hle using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact (rd_up l).2 j V ih

private theorem rd2_oneRow : ((WqoE.rd 2).1 oneRow).isSome = true := by
  change (WqoE.rdB (WqoE.rd 1).1 (WqoE.rd 1).2 (rdA 1) oneRow).isSome = true
  unfold WqoE.rdB
  rw [if_pos (by decide), if_pos (by decide +kernel)]
  refine orElse_some' (orElse_some' ?_)
  rw [Option.isSome_map]
  exact rdA_done (by decide +kernel)

private theorem relabel_oneRow {j : ℕ} (hj : 4 < j) :
    relabel 0 (j - 4) oneRow = [nodeRow 3 j] := by
  simp only [relabel, oneRow, nodeRow, List.map_cons, List.map_nil, mapRow, jump, sh]
  simp [show 4 + (j - 4) = j by omega, show 5 + (j - 4) = j + 1 by omega]

private theorem rd3_nodeRow {j : ℕ} (hj : 4 < j) :
    ((WqoE.rd 3).2 j [nodeRow 3 j]).isSome = true := by
  change (WqoE.rdW (WqoE.rd 2).1 (WqoE.rd 2).2 j [nodeRow 3 j]).isSome = true
  unfold WqoE.rdW
  refine orElse_some' (orElse_some' (orElse_some' (orElse_some ?_)))
  unfold rdPart
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← relabel_oneRow hj, unlayer_relabel,
    if_pos ⟨by simp [relabel, oneRow], rfl⟩, Option.isSome_map]
  exact rd2_oneRow

private theorem rd_cat_step {k j : ℕ} {V1 V2 : Pat}
    (h1 : ((WqoE.rd k).2 j V1).isSome = true)
    (h2 : ((WqoE.rd k).2 (j + V1.length) V2).isSome = true)
    (hp : 0 < V2.length) :
    ((WqoE.rd (k + 1)).2 j (V1 ++ V2)).isSome = true := by
  change (WqoE.rdW (WqoE.rd k).1 (WqoE.rd k).2 j (V1 ++ V2)).isSome = true
  unfold WqoE.rdW
  refine orElse_some (firstSome_hits (c := V1.length) ?_ (by rw [List.length_append]; omega))
  unfold rdCat
  rw [List.take_left, List.drop_left]
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp h1
  rw [hv1, Option.bind_some, Option.isSome_map]
  exact h2

private theorem rd3_cubeU : ((WqoE.rd 3).1 Count.cubeU).isSome = true := by
  have hW : ((WqoE.rd 2).1 cubeW).isSome = true := by
    change (WqoE.rdB (WqoE.rd 1).1 (WqoE.rd 1).2 (rdA 1) cubeW).isSome = true
    unfold WqoE.rdB
    rw [if_pos (by decide), if_pos (by decide +kernel)]
    refine orElse_some' (orElse_some' ?_)
    rw [Option.isSome_map]
    exact rdA_done (by decide +kernel)
  change (WqoE.rdB (WqoE.rd 2).1 (WqoE.rd 2).2 (rdA 2) Count.cubeU).isSome = true
  unfold WqoE.rdB
  rw [if_pos (by decide)]
  refine orElse_some ?_
  rw [show next5 Count.cubeU = some cubeW by decide, Option.bind_some]
  exact hW

private theorem prsE8_P : (prsE 8 P).isSome = true := by
  have hV2_7 : ((WqoE.rd 4).2 7 [nodeRow 3 7, nodeRow 3 8]).isSome = true :=
    rd_cat_step (V1 := [nodeRow 3 7]) (V2 := [nodeRow 3 8])
      (rd3_nodeRow (by omega)) (rd3_nodeRow (by omega)) (by simp)
  have hV2_9 : ((WqoE.rd 4).2 9 [nodeRow 3 9, nodeRow 3 10]).isSome = true :=
    rd_cat_step (V1 := [nodeRow 3 9]) (V2 := [nodeRow 3 10])
      (rd3_nodeRow (by omega)) (rd3_nodeRow (by omega)) (by simp)
  have hV2_11 : ((WqoE.rd 4).2 11 [nodeRow 3 11, nodeRow 3 12]).isSome = true :=
    rd_cat_step (V1 := [nodeRow 3 11]) (V2 := [nodeRow 3 12])
      (rd3_nodeRow (by omega)) (rd3_nodeRow (by omega)) (by simp)
  have hV4_7 : ((WqoE.rd 5).2 7 [nodeRow 3 7, nodeRow 3 8, nodeRow 3 9, nodeRow 3 10]).isSome = true :=
    rd_cat_step (V1 := [nodeRow 3 7, nodeRow 3 8]) (V2 := [nodeRow 3 9, nodeRow 3 10])
      hV2_7 hV2_9 (by simp)
  have hV6 : ((WqoE.rd 6).2 7
      [nodeRow 3 7, nodeRow 3 8, nodeRow 3 9, nodeRow 3 10, nodeRow 3 11, nodeRow 3 12]).isSome = true :=
    rd_cat_step
      (V1 := [nodeRow 3 7, nodeRow 3 8, nodeRow 3 9, nodeRow 3 10])
      (V2 := [nodeRow 3 11, nodeRow 3 12])
      hV4_7 (rdW_ge hV2_11 (by omega)) (by simp)
  have hPdrop : P.drop 3 = Count.cubeU ++
      [nodeRow 3 7, nodeRow 3 8, nodeRow 3 9, nodeRow 3 10, nodeRow 3 11, nodeRow 3 12] := rfl
  have hrd7 : ((WqoE.rd 7).1 (P.drop 3)).isSome = true := by
    change (WqoE.rdB (WqoE.rd 6).1 (WqoE.rd 6).2 (rdA 6) (P.drop 3)).isSome = true
    unfold WqoE.rdB
    rw [if_pos (by decide)]
    refine orElse_some' (orElse_some (firstSome_hits (c := 3) ?_ (by decide)))
    unfold rdCut
    rw [if_neg (by decide)]
    have htk : (P.drop 3).take 3 = Count.cubeU := rfl
    have hdr : (P.drop 3).drop 3 =
        [nodeRow 3 7, nodeRow 3 8, nodeRow 3 9, nodeRow 3 10, nodeRow 3 11, nodeRow 3 12] := rfl
    have hsl : slot Count.cubeU = 7 := rfl
    rw [htk, hdr, hsl]
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (rdB_ge (l := 6) rd3_cubeU (by omega))
    rw [ht, Option.bind_some, Option.isSome_map]
    exact hV6
  rw [prsE, if_pos (by decide)]
  refine orElse_some' (orElse_some' (orElse_some ?_))
  unfold overE
  rw [if_pos (by decide : P = stem ++ P.drop 3)]
  exact hrd7

/-! ## `parseBlk` soundness into `BlkA` and structural `omegaPointer` inversion -/

private theorem parseBlkLeaf_in_blkA {k : ℕ} {U : Pat} {tr : ATree}
    (h : parseBlkLeaf k U = some tr) : BlkA U := by
  unfold parseBlkLeaf at h
  split at h
  next hc =>
    simp only [Bool.or_eq_true] at hc
    rcases hc with (hd | ha) | hr
    · exact .leaf (.inl (.tree ((descT_class U).mp hd)))
    · obtain ⟨x, hx⟩ := asmI_iff.mp ha
      exact .leaf (.inl (.asm hx))
    · exact .leaf (.inr (wideT_rdF.mp hr))
  next =>
    cases hg : gapT U with
    | some A =>
      exact .leaf (.inl (.gap (by rw [hg]; rfl)))
    | none =>
      simp only [hg] at h
      split at h
      next hcond =>
        obtain ⟨hf, hp⟩ := Bool.and_eq_true_iff.mp hcond
        have hlink : Linked U :=
          (forall₂_congr fun _ _ => formOK_iff).mp (List.all_eq_true.mp hf)
        have hch : ∃ n, Reaches (family epsStep n) (stem ++ U) :=
          pathK.mp (by simpa [stem, base] using hp)
        exact .leaf (.inl (.cone ⟨hlink, hch⟩))
      next => cases h

private theorem parseBlk_in_blkA (k : ℕ) : ∀ (m : ℕ) {U : Pat} {tr : ATree},
    parseBlk k m U = some tr → BlkA U
  | 0, _, _, h => by cases h
  | m + 1, U, tr, h => by
    unfold parseBlk at h
    rcases orElse_split h with h | h
    · rcases orElse_split h with h | h
      · exact parseBlkLeaf_in_blkA h
      · split at h
        next hc =>
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [hc.2]
          exact .self (parseBlk_in_blkA k m hu) hc.1
        next => cases h
    · obtain ⟨i, hi⟩ := firstSome_some h
      unfold parseBlkCut at hi
      split at hi
      next hc =>
        obtain ⟨u, hu, hi⟩ := Option.bind_eq_some_iff.mp hi
        have hbU : BlkA (U.take i) := parseBlk_in_blkA k m hu
        rcases orElse_split hi with hi | hi
        · split at hi
          next hmul =>
            obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
            rw [hmul]
            exact .mul hbU (parseBlk_in_blkA k m hv)
          next => cases hi
        · split at hi
          next hpow =>
            obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
            have hne : U.take i ≠ [] := by
              intro e
              have := congrArg List.length e
              rw [List.length_take, List.length_nil] at this
              omega
            rw [hpow]
            exact .pow hbU (parseBlk_in_blkA k m hv) hne
          next => cases hi
      next => cases hi

/-- No tape ending in `nodeRow 3 m` can equal `inflate U D` with `2 < U.length` and `D ≠ []`,
because every row of `Lift (U.length - 2) D` omits the entry `3` (since `sh 3 d x ≠ 3` for `d ≥ 1`),
while `nodeRow 3 m` contains `3`. -/
private theorem omegaPointer_ne_inflate {X U D : Pat} (hc : 2 < U.length) (hd : D ≠ []) :
    omegaPointer X ≠ inflate U D := by
  intro heq
  have hlast := congrArg List.getLast? heq
  rw [omegaPointer, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hlast
  have hlift_ne : Lift (U.length - 2) D ≠ [] := by
    simp [Lift, hd]
  rw [inflate, List.getLast?_append_of_ne_nil _ hlift_ne] at hlast
  obtain ⟨r, _, hr_eq⟩ : ∃ r ∈ D, mapRow (sh 3 (U.length - 2)) r = nodeRow 3 ((base ++ X).length + 1) := by
    have hmem : nodeRow 3 ((base ++ X).length + 1) ∈ Lift (U.length - 2) D :=
      List.mem_of_getLast? hlast.symm
    simpa [Lift] using hmem
  have h3_mem : 3 ∈ (nodeRow 3 ((base ++ X).length + 1)).1 := by simp [nodeRow]
  rw [← hr_eq] at h3_mem
  simp only [mapRow, List.mem_map] at h3_mem
  obtain ⟨x, _, hx⟩ := h3_mem
  unfold sh at hx
  split at hx <;> omega

private theorem firstSome_none_of {α : Type} {f : ℕ → Option α} :
    ∀ n, (∀ i < n, f i = none) → firstSome f n = none
  | 0, _ => rfl
  | n + 1, h => by
    rw [firstSome, firstSome_none_of n (fun i hi => h i (by omega)), h n (by omega)]
    rfl

private theorem sum_none_of_omegaPointer {α : Type} (rec : Pat → Option α)
    (mk : α → α → α) {X : Pat} :
    let Y := omegaPointer X
    firstSome (fun c =>
      let U := Y.take c
      let D := unLift (c - 2) (Y.drop c)
      if (2 < c ∧ c < Y.length) ∧ Y = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
        (rec U).bind fun u => (rec (base ++ D)).map fun v => mk u v
      else none) Y.length = none := by
  refine firstSome_none_of _ fun c _ => ?_
  dsimp only
  split
  next hcond =>
    exfalso
    obtain ⟨⟨hc1, hc2⟩, heq, _, _⟩ := hcond
    have hUlen : ((omegaPointer X).take c).length = c := by
      rw [List.length_take]; omega
    have hDne : unLift (c - 2) ((omegaPointer X).drop c) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length heq
      rw [inflate, hnil, show Lift (((omegaPointer X).take c).length - 2) [] = [] from rfl,
        List.append_nil, hUlen] at hlen
      omega
    exact omegaPointer_ne_inflate (by omega) hDne heq
  next => rfl

/-- `valWF` propagates `none` backwards through `omegaPointer` when `leafWF Y = none` and `childOf Y = none`. -/
private theorem valWF_omega_none {X : Pat}
    (heq : base ++ X.drop 2 = X)
    (hsyn : OmegaLinedSeeds.patternSyntax (omegaPointer (X.drop 2)) = true)
    (hleaf : leafWF (omegaPointer (X.drop 2)) = none)
    (hstab : stableOK X = true)
    (hiso : isolatedOK (X.drop 2) = true)
    (hlen : 0 < (X.drop 2).length)
    (hch : childOf (omegaPointer (X.drop 2)) = none)
    {k : ℕ} (hvk : valWF k X = none) :
    valWF (k + 1) (omegaPointer (X.drop 2)) = none := by
  let Y := omegaPointer (X.drop 2)
  have hsum : firstSome (sumW (valWF k) Y) Y.length = none := by
    refine firstSome_none_of _ fun c _ => ?_
    unfold sumW
    dsimp only
    split
    next hcond =>
      exfalso
      obtain ⟨⟨hc1, hc2⟩, he, _, _⟩ := hcond
      have hUlen : (Y.take c).length = c := by rw [List.length_take]; omega
      have hDne : unLift (c - 2) (Y.drop c) ≠ [] := by
        intro hnil
        have hl := congrArg List.length he
        rw [inflate, hnil, show Lift ((Y.take c).length - 2) [] = [] from rfl,
          List.append_nil, hUlen] at hl
        omega
      exact omegaPointer_ne_inflate (by omega) hDne he
    next => rfl
  have hback : backW (valWF k) Y = none := by unfold backW; rw [hch]; rfl
  have hdrop : Y.dropLast.drop 2 = X.drop 2 := by
    simp [Y, omegaPointer, base, List.dropLast_cons_of_ne_nil]
  rw [valWF, if_pos hsyn, hleaf, hsum, hback]
  simp only [Option.orElse_none]
  unfold omegaW
  dsimp only
  rw [hdrop, heq, if_pos ⟨rfl, hstab, hiso, hlen⟩, hvk]
  rfl

/-- `parseA` steps cleanly backwards through `omegaPointer` when leaf parsers fail. -/
private theorem parseA_omega_step {X : Pat}
    (heq : base ++ X.drop 2 = X)
    (hsyn : OmegaLinedSeeds.patternSyntax (omegaPointer (X.drop 2)) = true)
    (hval : ∀ {k}, valWF k (omegaPointer (X.drop 2)) = none →
        parseALeaf k (omegaPointer (X.drop 2)) = none)
    (hstab : stableOK X = true)
    (hiso : isolatedOK (X.drop 2) = true)
    (hlen : 0 < (X.drop 2).length)
    (hch : childOf (omegaPointer (X.drop 2)) = none)
    {k : ℕ} (hvk : valWF k (omegaPointer (X.drop 2)) = none) :
    parseA (k + 1) (omegaPointer (X.drop 2)) = (parseA k X).map ATree.times := by
  let Y := omegaPointer (X.drop 2)
  have hsum : firstSome (sumA (parseA k) Y) Y.length = none :=
    sum_none_of_omegaPointer (parseA k) ATree.add
  have hback : GeminiCrossRootRowOrderMonotone.backA (parseA k) Y = none := by
    unfold GeminiCrossRootRowOrderMonotone.backA; rw [hch]; rfl
  have hdrop : Y.dropLast.drop 2 = X.drop 2 := by
    simp [Y, omegaPointer, base, List.dropLast_cons_of_ne_nil]
  rw [parseA, if_pos hsyn, hval hvk, hsum, hback]
  simp only [Option.orElse_none]
  unfold GeminiCrossRootRowOrderMonotone.omegaA
  dsimp only
  rw [hdrop, heq, if_pos ⟨rfl, hstab, hiso, hlen⟩]
  cases parseA k X <;> rfl

/-- `parseALeaf k Y = none` whenever `valWF k Y = none`, `¬ InCh Y`, and `¬ BlkA (Y.drop 3)`. -/
private theorem parseALeaf_none_of {k : ℕ} {Y : Pat}
    (hval : valWF k Y = none)
    (hch : ¬ InCh Y)
    (hblk : Y = stem ++ Y.drop 3 → Wide.blkAQ (Y.drop 3) = false) :
    parseALeaf k Y = none := by
  unfold parseALeaf
  rw [hval, Option.map_none]
  change (if (endpointQ (tapeFuel Y.length) Y).isSome then some (.leaf (.cone Y))
    else if Y = stem ++ Y.drop 3 then parseBlk k ((Y.drop 3).length + 1) (Y.drop 3)
    else none) = none
  rw [if_neg (fun hp => hch (pathK.mp hp))]
  split
  next hstem =>
    cases h : parseBlk k ((Y.drop 3).length + 1) (Y.drop 3) with
    | none => rfl
    | some tr =>
      have hb : BlkA (Y.drop 3) := parseBlk_in_blkA k _ h
      have hq := Wide.blkA_iff.mpr hb
      rw [hblk hstem] at hq
      cases hq
  next => rfl

/-- Kernel-reducible version of `Wide.blkAQ` (using shape-first `Count.blkS` and sort-free `Count.wideKB`). -/
private def blkAK (U : Pat) : Bool :=
  Count.blkS (fun V => Wide.leafBF V || Count.wideKB V) (U.length + 1) U

private theorem blkAQ_eq_blkAK (U : Pat) : Wide.blkAQ U = blkAK U := by
  unfold Wide.blkAQ blkAK Wide.leafAB
  rw [Count.wideKB_eq, Count.blkS_eq]

private theorem blkAQ_false_of_not_formOK {U : Pat} (h : U.all formOK = false) :
    Wide.blkAQ U = false := by
  refine Bool.eq_false_iff.mpr fun hq => ?_
  have hlink : Linked U := (Wide.blkA_iff.mp hq).block.choose_spec.1.1
  have hall : U.all formOK = true := List.all_eq_true.mpr fun r hr => formOK_iff.mpr (hlink r hr)
  rw [h] at hall
  cases hall

private theorem leafWF_none_of_not_formOK {X : Pat}
    (hnote : DotCrossRootJunkWord.noteFor X = none)
    (hform : (X.drop 3).all formOK = false) :
    leafWF X = none := by
  have hwf : Wide.rdWF (X.drop 3) = none := by
    unfold Wide.rdWF Wide.rdWG
    split
    · rfl
    · rename_i t ht
      exfalso
      have hw : Wide.WideT (X.drop 3) := by
        rw [← Wide.wideT_rdF, ht]; rfl
      have hlink : Linked (X.drop 3) := (Wide.wide_low hw).choose_spec.1.1
      have hall : (X.drop 3).all formOK = true := List.all_eq_true.mpr fun r hr => formOK_iff.mpr (hlink r hr)
      rw [hform] at hall
      cases hall
  unfold leafWF
  rw [hnote]
  dsimp only [Option.map, Option.orElse]
  split
  · rw [hwf]; rfl
  · rfl

private theorem leafWF_none_of_leafWS {X : Pat} (h : Count.leafWS X = false) :
    leafWF X = none := by
  rw [Count.leafWS_eq, ← Wide.leafWBF_eq, Wide.leafWBF] at h
  exact Option.not_isSome_iff_eq_none.mp (by rw [h]; decide)

private theorem valWF_one_none_of {X : Pat} (h : leafWF X = none) :
    valWF 1 X = none := by
  rw [valWF]
  split
  · rw [h]
    have ho : omegaW (valWF 0) X = none := by unfold omegaW; dsimp only; split <;> rfl
    have hs : firstSome (sumW (valWF 0) X) X.length = none :=
      firstSome_none_of _ fun c _ => by unfold sumW; dsimp only; split <;> rfl
    have hb : backW (valWF 0) X = none := by unfold backW; cases childOf X <;> rfl
    rw [ho, hs, hb]; rfl
  · rfl

private theorem valWF_one_none {X : Pat} (h : Count.leafWS X = false) :
    valWF 1 X = none :=
  valWF_one_none_of (leafWF_none_of_leafWS h)

private theorem parseA_one_none {X : Pat} (hch : ¬ InCh X)
    (hblk : X = stem ++ X.drop 3 → Wide.blkAQ (X.drop 3) = false) :
    parseA 1 X = none := by
  rw [parseA]
  split
  · rw [parseALeaf_none_of rfl hch hblk]
    have ho : GeminiCrossRootRowOrderMonotone.omegaA (parseA 0) X = none := by
      unfold GeminiCrossRootRowOrderMonotone.omegaA; dsimp only; split <;> rfl
    have hs : firstSome (GeminiCrossRootRowOrderMonotone.sumA (parseA 0) X) X.length = none :=
      firstSome_none_of _ fun c _ => by unfold GeminiCrossRootRowOrderMonotone.sumA; dsimp only; split <;> rfl
    have hb : GeminiCrossRootRowOrderMonotone.backA (parseA 0) X = none := by
      unfold GeminiCrossRootRowOrderMonotone.backA; cases childOf X <;> rfl
    rw [ho, hs, hb]; rfl
  · rfl

private theorem blkS_false_of {U : Pat} {k : ℕ}
    (hlf : Wide.leafBF U = false)
    (hwd : Count.wideKB U = false)
    (hself : decide (U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast) = false)
    (hcut : ∀ i < U.length, 0 < i →
      (U = product (U.take i) (unlayer 0 i (U.drop i)) → Wide.blkAQ (U.take i) = false) ∧
      U ≠ layer 1 (U.take i) (unlayer 1 i (U.drop i))) :
    Count.blkS (fun V => Wide.leafBF V || Count.wideKB V) (k + 1) U = false := by
  rw [Count.blkS, hlf, hwd, hself]
  simp only [Bool.or_false, Bool.false_and, Bool.false_or]
  refine List.any_eq_false.mpr fun i hi => ?_
  rw [List.mem_range] at hi
  unfold Count.cutS
  by_cases hpos : 0 < i
  · obtain ⟨hmul, hpow⟩ := hcut i hi hpos
    simp only [decide_eq_true ⟨hpos, hi⟩, Bool.true_and, decide_eq_false hpow, Bool.false_and, Bool.or_false]
    by_cases hpr : U = product (U.take i) (unlayer 0 i (U.drop i))
    · have htake : Count.blkS (fun V => Wide.leafBF V || Count.wideKB V) k (U.take i) = false := by
        refine Bool.eq_false_iff.mpr fun ht => ?_
        rw [Count.blkS_eq] at ht
        have ht' : blkCB Wide.leafAB k (U.take i) = true := by
          unfold Wide.leafAB
          rwa [← Count.wideKB_eq]
        have hb : BlkA (U.take i) := blkCB_sound (fun _ => Wide.leafAB_iff) k ht'
        have hq := Wide.blkA_iff.mpr hb
        rw [hmul hpr] at hq
        cases hq
      simp [hpr, htake]
    · simp [hpr]
  · simp [hpos]

/-- Evaluate `Count.leafWS (iterOmega n P0) = false` once per `n = 0..6`. -/
private theorem leafWS_P_false : ∀ n ≤ 6, Count.leafWS (iterOmega n P0) = false := by
  have h0 : Count.leafWS (iterOmega 0 P0) = false := by decide +kernel
  have h1 : Count.leafWS (iterOmega 1 P0) = false := by decide +kernel
  have h2 : Count.leafWS (iterOmega 2 P0) = false := by decide +kernel
  have h3 : Count.leafWS (iterOmega 3 P0) = false := by decide +kernel
  have h4 : Count.leafWS (iterOmega 4 P0) = false := by decide +kernel
  have h5 : Count.leafWS (iterOmega 5 P0) = false := by decide +kernel
  have h6 : Count.leafWS (iterOmega 6 P0) = false := by decide +kernel
  intro n hn
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem wideKB_P_drop_false {n : ℕ} (hn : n ≤ 6) :
    Count.wideKB ((iterOmega n P0).drop 3) = false := by
  have h := leafWS_P_false n hn
  unfold Count.leafWS at h
  have hstem : iterOmega n P0 = stem ++ (iterOmega n P0).drop 3 := by
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [decide_eq_true hstem, Bool.true_and] at h
  exact (Bool.or_eq_false_iff.mp h).2

private theorem blkAQ_P_drop_false : ∀ n ≤ 6, Wide.blkAQ ((iterOmega n P0).drop 3) = false := by
  have h0 : Wide.blkAQ ((iterOmega 0 P0).drop 3) = false := by
    rw [blkAQ_eq_blkAK]; decide +kernel
  have step : ∀ n ≤ 5, (∀ m ≤ n, Wide.blkAQ ((iterOmega m P0).drop 3) = false) →
      Wide.blkAQ ((iterOmega (n + 1) P0).drop 3) = false := by
    intro n hn ih
    rw [blkAQ_eq_blkAK, blkAK]
    have hlf : Wide.leafBF ((iterOmega (n + 1) P0).drop 3) = false := by
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hwd : Count.wideKB ((iterOmega (n + 1) P0).drop 3) = false := wideKB_P_drop_false (by omega)
    have hself : decide ((((iterOmega (n + 1) P0).drop 3).dropLast ≠ [] ∧
        (iterOmega (n + 1) P0).drop 3 = Calc.ready ((iterOmega (n + 1) P0).drop 3).dropLast)) = false := by
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine blkS_false_of hlf hwd hself fun i hi hpos => ?_
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    constructor
    · intro hpr
      have hge3 : 3 ≤ i := by
        rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;> (
          have : i = 1 ∨ i = 2 ∨ 3 ≤ i := by omega
          rcases this with rfl | rfl | h3
          · exact absurd hpr (by decide)
          · exact absurd hpr (by decide)
          · exact h3)
      have htake : ((iterOmega (n + 1) P0).drop 3).take i = (iterOmega (i - 3) P0).drop 3 := by
        rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;> (
          have hlen : ((iterOmega _ P0).drop 3).length = _ := rfl
          have hi' : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
          rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega)
      rw [htake]
      refine ih (i - 3) ?_
      rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;> (
        have hlen : ((iterOmega _ P0).drop 3).length = _ := rfl; omega)
    · rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;> (
        have hlen : ((iterOmega _ P0).drop 3).length = _ := rfl
        have hi' : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega)
  intro n hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hprev : ∀ m ≤ n, Wide.blkAQ ((iterOmega m P0).drop 3) = false := by
      intro m hm
      have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      have h1 := step 0 (by omega) (fun m hm => by have : m = 0 := by omega; subst this; exact h0)
      have h2 := step 1 (by omega) (fun m hm => by have : m = 0 ∨ m = 1 := by omega; rcases this with rfl | rfl <;> assumption)
      have h3 := step 2 (by omega) (fun m hm => by have : m = 0 ∨ m = 1 ∨ m = 2 := by omega; rcases this with rfl | rfl | rfl <;> assumption)
      have h4 := step 3 (by omega) (fun m hm => by have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega; rcases this with rfl | rfl | rfl | rfl <;> assumption)
      have h5 := step 4 (by omega) (fun m hm => by have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega; rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption)
      rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega
    exact step n (by omega) hprev

/-- No tape with `P0` as a complete prefix can lie in `InCh`, because `Count.cubeU ∉ BlkA`. -/
private theorem not_inCh_of_prefix_P0 {Y : Pat}
    (hv : Valid Y) (hs : Stable Y) (hr : Y.take 6 = P0) (hl : 6 ≤ Y.length) :
    ¬ InCh Y := by
  intro ⟨n, hreach⟩
  have hroot := (rootAt epsilon_jump n).1.reached hreach
  have hpre : Reaches Y P0 := by
    rw [← hr]
    exact RawStablePrefixAccess.complete_prefix_reached hv hs hroot.ranked (by omega) hl
  have hchP0 : InCh P0 := ⟨n, hreach.trans hpre⟩
  have hlink : Linked Count.cubeU :=
    (forall₂_congr fun _ _ => formOK_iff).mp (List.all_eq_true.mp (by decide : Count.cubeU.all formOK = true))
  have hb : BlkA Count.cubeU := .leaf (.inl (.cone ⟨hlink, hchP0⟩))
  have hq : Wide.blkAQ Count.cubeU = true := Wide.blkA_iff.mpr hb
  rw [show Count.cubeU = (iterOmega 0 P0).drop 3 from rfl, blkAQ_P_drop_false 0 (by omega)] at hq
  cases hq

/-! ## Exact `parseA` budgets and trees for `P` and `Q` -/

private theorem valWF_P_step_none (n : ℕ) (hn : n ≤ 6) :
    ∀ k ≤ n + 1, valWF k (iterOmega n P0) = none := by
  induction n with
  | zero =>
    intro k hk
    rcases k with _ | k
    · rfl
    · have hk0 : k = 0 := by omega
      subst hk0
      exact valWF_one_none (leafWS_P_false 0 (by omega))
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · rfl
    · have hprev := ih (by omega) k (by omega)
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact valWF_omega_none rfl (by decide) (leafWF_none_of_leafWS (leafWS_P_false _ (by omega)))
          (by decide) (by decide) (by decide) (by decide) hprev

private theorem parseA_P_step :
    ∀ n ≤ 6, ∀ k ≤ n + 1, parseA k (iterOmega n P0) = none := by
  intro n hn
  induction n with
  | zero =>
    intro k hk
    rcases k with _ | k
    · rfl
    · have hk0 : k = 0 := by omega
      subst hk0
      exact parseA_one_none
        (not_inCh_of_prefix_P0 (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) rfl (by decide))
        (fun _ => blkAQ_P_drop_false 0 (by omega))
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · rfl
    · have hprev := ih (by omega) k (by omega)
      have hv := valWF_P_step_none (n + 1) hn k (by omega)
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [iterOmega, parseA_omega_step rfl (by decide)
            (fun h => parseALeaf_none_of h
              (not_inCh_of_prefix_P0 (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) rfl (by decide))
              (fun _ => blkAQ_P_drop_false _ (by omega)))
            (by decide) (by decide) (by decide) (by decide) hv, hprev]; rfl)

private theorem parseA7_P_none : parseA 7 P = none :=
  parseA_P_step 6 le_rfl 7 le_rfl

private theorem parseA2_P0_eq :
    parseA 2 P0 = (parseA 1 (stem ++ cubeW)).map ATree.back0 := by
  have hleaf : parseALeaf 1 P0 = none :=
    parseALeaf_none_of (valWF_one_none (leafWS_P_false 0 (by omega)))
      (not_inCh_of_prefix_P0 (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) rfl (by decide))
      (fun _ => blkAQ_P_drop_false 0 (by omega))
  have ho : GeminiCrossRootRowOrderMonotone.omegaA (parseA 1) P0 = none := by
    unfold GeminiCrossRootRowOrderMonotone.omegaA; rw [if_neg (by decide)]
  have hs : firstSome (GeminiCrossRootRowOrderMonotone.sumA (parseA 1) P0) P0.length = none := by
    refine firstSome_none_of _ fun c hc => ?_
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by
      have : P0.length = 6 := rfl; omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold GeminiCrossRootRowOrderMonotone.sumA; rw [if_neg (by decide)])
  rw [parseA, if_pos (by decide), hleaf, ho, hs]
  dsimp only [Option.orElse]
  unfold GeminiCrossRootRowOrderMonotone.backA
  rw [show childOf P0 = some (stem ++ cubeW) by decide]
  rw [Option.bind_some]
  simp only [show Raw.case P0 ≠ .successor by decide, ↓reduceIte]

private theorem parseA8_P_eq :
    parseA 8 P = (parseA 2 P0).map (fun t => ATree.times^[6] t) := by
  have step : ∀ n ≤ 5, ∀ k, valWF k (iterOmega (n + 1) P0) = none →
      parseA (k + 1) (iterOmega (n + 1) P0) = (parseA k (iterOmega n P0)).map ATree.times := by
    intro n hn k hv
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact parseA_omega_step rfl (by decide)
        (fun h => parseALeaf_none_of h
          (not_inCh_of_prefix_P0 (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) rfl (by decide))
          (fun _ => blkAQ_P_drop_false _ (by omega)))
        (by decide) (by decide) (by decide) (by decide) hv
  rw [P, step 5 (by omega) 7 (valWF_P_step_none 6 le_rfl 7 le_rfl),
    step 4 (by omega) 6 (valWF_P_step_none 5 (by omega) 6 le_rfl),
    step 3 (by omega) 5 (valWF_P_step_none 4 (by omega) 5 le_rfl),
    step 2 (by omega) 4 (valWF_P_step_none 3 (by omega) 4 le_rfl),
    step 1 (by omega) 3 (valWF_P_step_none 2 (by omega) 3 le_rfl),
    step 0 (by omega) 2 (valWF_P_step_none 1 (by omega) 2 le_rfl)]
  simp only [iterOmega]
  cases parseA 2 P0 <;> rfl

private theorem valWF_two_R0 : valWF 2 R0 = none := by
  rw [valWF, if_pos (by decide), leafWF_none_of_not_formOK (by decide) (by decide)]
  have ho : omegaW (valWF 1) R0 = none := by unfold omegaW; rw [if_neg (by decide)]
  have hb : backW (valWF 1) R0 = none := by
    unfold backW
    rw [show childOf R0 = some P0 by decide, Option.bind_some, valWF_one_none (leafWS_P_false 0 (by omega))]
    rfl
  have hs : firstSome (sumW (valWF 1) R0) R0.length = none := by
    refine firstSome_none_of _ fun c hc => ?_
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by
      have : R0.length = 7 := rfl; omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold sumW; rw [if_neg (by decide)]
    · unfold sumW; rw [if_neg (by decide)]
    · unfold sumW; rw [if_neg (by decide)]
    · unfold sumW; rw [if_neg (by decide)]
    · unfold sumW; rw [if_neg (by decide)]
    · unfold sumW; rw [if_neg (by decide)]
    · unfold sumW; dsimp only
      split
      · rw [show R0.take 6 = P0 from rfl, valWF_one_none (leafWS_P_false 0 (by omega))]; rfl
      · rfl
  rw [ho, hs, hb]; rfl

private theorem valWF_Q_step_none (n : ℕ) (hn : n ≤ 6) :
    ∀ k ≤ n + 2, valWF k (iterOmega n R0) = none := by
  induction n with
  | zero =>
    intro k hk
    rcases k with _ | _ | k
    · rfl
    · exact valWF_one_none_of (leafWF_none_of_not_formOK (by decide) (by decide))
    · have hk0 : k = 0 := by omega
      subst hk0
      exact valWF_two_R0
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · rfl
    · have hprev := ih (by omega) k (by omega)
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact valWF_omega_none rfl (by decide) (leafWF_none_of_not_formOK (by decide) (by decide))
          (by decide) (by decide) (by decide) (by decide) hprev

private theorem parseA_two_R0 : parseA 2 R0 = none := by
  have hP0_1 : parseA 1 P0 = none := parseA_P_step 0 (by omega) 1 (by omega)
  have hleaf : parseALeaf 1 R0 = none :=
    parseALeaf_none_of (valWF_one_none_of (leafWF_none_of_not_formOK (by decide) (by decide)))
      (not_inCh_of_prefix_P0 (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) rfl (by decide))
      (fun _ => blkAQ_false_of_not_formOK (by decide))
  have ho : GeminiCrossRootRowOrderMonotone.omegaA (parseA 1) R0 = none := by
    unfold GeminiCrossRootRowOrderMonotone.omegaA; rw [if_neg (by decide)]
  have hb : GeminiCrossRootRowOrderMonotone.backA (parseA 1) R0 = none := by
    unfold GeminiCrossRootRowOrderMonotone.backA
    rw [show childOf R0 = some P0 by decide, Option.bind_some, hP0_1]
    rfl
  have hs : firstSome (GeminiCrossRootRowOrderMonotone.sumA (parseA 1) R0) R0.length = none := by
    refine firstSome_none_of _ fun c hc => ?_
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by
      have : R0.length = 7 := rfl; omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold GeminiCrossRootRowOrderMonotone.sumA; rw [if_neg (by decide)]
    · unfold GeminiCrossRootRowOrderMonotone.sumA; rw [if_neg (by decide)]
    · unfold GeminiCrossRootRowOrderMonotone.sumA; rw [if_neg (by decide)]
    · unfold GeminiCrossRootRowOrderMonotone.sumA; rw [if_neg (by decide)]
    · unfold GeminiCrossRootRowOrderMonotone.sumA; rw [if_neg (by decide)]
    · unfold GeminiCrossRootRowOrderMonotone.sumA; rw [if_neg (by decide)]
    · unfold GeminiCrossRootRowOrderMonotone.sumA; dsimp only
      split
      · rw [show R0.take 6 = P0 from rfl, hP0_1]; rfl
      · rfl
  rw [parseA, if_pos (by decide), hleaf, ho, hs, hb]; rfl

private theorem parseA_Q_step :
    ∀ n ≤ 6, ∀ k ≤ n + 2, parseA k (iterOmega n R0) = none := by
  intro n hn
  induction n with
  | zero =>
    intro k hk
    rcases k with _ | _ | k
    · rfl
    · exact parseA_one_none
        (not_inCh_of_prefix_P0 (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) rfl (by decide))
        (fun _ => blkAQ_false_of_not_formOK (by decide))
    · have hk0 : k = 0 := by omega
      subst hk0
      exact parseA_two_R0
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · rfl
    · have hprev := ih (by omega) k (by omega)
      have hv := valWF_Q_step_none (n + 1) hn k (by omega)
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [iterOmega, parseA_omega_step rfl (by decide)
            (fun h => parseALeaf_none_of h
              (not_inCh_of_prefix_P0 (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) rfl (by decide))
              (fun _ => blkAQ_false_of_not_formOK (by decide)))
            (by decide) (by decide) (by decide) (by decide) hv, hprev]; rfl)

private theorem parseA8_Q_none : parseA 8 Q = none :=
  parseA_Q_step 6 le_rfl 8 le_rfl

private theorem parseA3_R0_eq {t0 tL : ATree}
    (ht0 : parseA 2 P0 = some t0) (htL : parseA 2 (base ++ Above.leaf) = some tL) :
    parseA 3 R0 = some (ATree.add t0 tL) := by
  have hleaf : parseALeaf 2 R0 = none :=
    parseALeaf_none_of valWF_two_R0
      (not_inCh_of_prefix_P0 (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) rfl (by decide))
      (fun _ => blkAQ_false_of_not_formOK (by decide))
  have ho : GeminiCrossRootRowOrderMonotone.omegaA (parseA 2) R0 = none := by
    unfold GeminiCrossRootRowOrderMonotone.omegaA; rw [if_neg (by decide)]
  have hs6 : firstSome (GeminiCrossRootRowOrderMonotone.sumA (parseA 2) R0) 6 = none := by
    refine firstSome_none_of _ fun c hc => ?_
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold GeminiCrossRootRowOrderMonotone.sumA; rw [if_neg (by decide)])
  have hs7 : firstSome (GeminiCrossRootRowOrderMonotone.sumA (parseA 2) R0) R0.length =
      some (ATree.add t0 tL) := by
    change firstSome (GeminiCrossRootRowOrderMonotone.sumA (parseA 2) R0) 7 = _
    rw [firstSome, hs6]
    dsimp only [Option.orElse]
    unfold GeminiCrossRootRowOrderMonotone.sumA
    dsimp only
    rw [if_pos (by decide)]
    change (parseA 2 P0).bind (fun u => (parseA 2 (base ++ Above.leaf)).map (fun v => u.add v)) = _
    rw [ht0, Option.bind_some, htL]; rfl
  rw [parseA, if_pos (by decide), hleaf, ho, hs7]
  rfl

private theorem parseA9_Q_eq :
    parseA 9 Q = (parseA 3 R0).map (fun t => ATree.times^[6] t) := by
  have step : ∀ n ≤ 5, ∀ k, valWF k (iterOmega (n + 1) R0) = none →
      parseA (k + 1) (iterOmega (n + 1) R0) = (parseA k (iterOmega n R0)).map ATree.times := by
    intro n hn k hv
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact parseA_omega_step rfl (by decide)
        (fun h => parseALeaf_none_of h
          (not_inCh_of_prefix_P0 (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) rfl (by decide))
          (fun _ => blkAQ_false_of_not_formOK (by decide)))
        (by decide) (by decide) (by decide) (by decide) hv
  rw [Q, step 5 (by omega) 8 (valWF_Q_step_none 6 le_rfl 8 le_rfl),
    step 4 (by omega) 7 (valWF_Q_step_none 5 (by omega) 7 le_rfl),
    step 3 (by omega) 6 (valWF_Q_step_none 4 (by omega) 6 le_rfl),
    step 2 (by omega) 5 (valWF_Q_step_none 3 (by omega) 5 le_rfl),
    step 1 (by omega) 4 (valWF_Q_step_none 2 (by omega) 4 le_rfl),
    step 0 (by omega) 3 (valWF_Q_step_none 1 (by omega) 3 le_rfl)]
  simp only [iterOmega]
  cases parseA 3 R0 <;> rfl

/-! ## `covA P Q = true` -/

private theorem atree_le_iter_times : ∀ n {s t : ATree},
    ATree.le s t = true → ATree.le (ATree.times^[n] s) (ATree.times^[n] t) = true
  | 0, _, _, h => h
  | n + 1, s, t, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ih := atree_le_iter_times n h
    simp [ATree.le, ih]

theorem covA_P_Q : covA P Q P_ordA Q_ordA = true := by
  have hP0 : (parseA 2 P0).isSome = true := by
    rw [parseA2_P0_eq, Option.isSome_map]
    decide +kernel
  have hLeaf : (parseA 2 (base ++ Above.leaf)).isSome = true :=
    parseA_up 1 _ (by decide +kernel)
  obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp hP0
  obtain ⟨tL, htL⟩ := Option.isSome_iff_exists.mp hLeaf
  have htR : parseA 3 R0 = some (ATree.add t0 tL) := parseA3_R0_eq ht0 htL
  have hP8 : parseA 8 P = some (ATree.times^[6] t0) := by rw [parseA8_P_eq, ht0]; rfl
  have hQ9 : parseA 9 Q = some (ATree.times^[6] (ATree.add t0 tL)) := by rw [parseA9_Q_eq, htR]; rfl
  have htreeP0 : treeA P0 P0_ordA = t0 := by
    have hlow : ∀ i < 2, parseA i P0 = none := fun i hi => parseA_P_step 0 (by omega) i (by omega)
    have hpar : parL 3 P0 = some t0 := low_eq ht0 hlow (by omega)
    exact (parL_only P0_ordA hpar).symm
  have ht0_refl : ATree.le t0 t0 = true := by
    rw [← htreeP0]
    exact covA_refl P0_ordA
  have htreeP : treeA P P_ordA = ATree.times^[6] t0 := by
    have hlow : ∀ i < 8, parseA i P = none := fun i hi => parseA_P_step 6 le_rfl i (by omega)
    have hpar : parL 9 P = some (ATree.times^[6] t0) := low_eq hP8 hlow (by omega)
    exact (parL_only P_ordA hpar).symm
  have htreeQ : treeA Q Q_ordA = ATree.times^[6] (ATree.add t0 tL) := by
    have hlow : ∀ i < 9, parseA i Q = none := fun i hi => parseA_Q_step 6 le_rfl i (by omega)
    have hpar : parL 10 Q = some (ATree.times^[6] (ATree.add t0 tL)) := low_eq hQ9 hlow (by omega)
    exact (parL_only Q_ordA hpar).symm
  have hle0 : ATree.le t0 (ATree.add t0 tL) = true := by
    simp [ATree.le, ht0_refl]
  unfold covA
  rw [htreeP, htreeQ]
  exact atree_le_iter_times 6 hle0

/-! ## `covE P Q = false` -/

private theorem rd_none_of_preB_false {U : Pat} (h : preB U = false) :
    ∀ k, (WqoE.rd k).1 U = none
  | 0 => rfl
  | k + 1 => by
    change WqoE.rdB (WqoE.rd k).1 (WqoE.rd k).2 (rdA k) U = none
    unfold WqoE.rdB
    rw [h]
    rfl

private theorem prsE_omega_none {X : Pat}
    (heq : base ++ X.drop 2 = X)
    (hpre : preB ((omegaPointer (X.drop 2)).drop 3) = false)
    (hch : childOf (omegaPointer (X.drop 2)) = none)
    {k : ℕ}
    (hpar : parseA k (omegaPointer (X.drop 2)) = none)
    (hrec : prsE k X = none) :
    prsE (k + 1) (omegaPointer (X.drop 2)) = none := by
  let Y := omegaPointer (X.drop 2)
  have hrdA : rdA k Y = none := by
    cases h : rdA k Y with
    | none => rfl
    | some a => have := rdA_some h; rw [hpar] at this; cases this
  have hover : overE (WqoE.rd k).1 Y = none := by
    unfold overE
    split
    · exact rd_none_of_preB_false hpre k
    · rfl
  have hsum : firstSome (sumE (prsE k) Y) Y.length = none :=
    sum_none_of_omegaPointer (prsE k) (fun u v => .bin () u v)
  have hback : backE (prsE k) Y = none := by unfold backE; rw [hch]; rfl
  have homega : omegaE (prsE k) Y = none := by
    unfold omegaE
    dsimp only
    have hdrop : Y.dropLast.drop 2 = X.drop 2 := by
      simp [Y, omegaPointer, base, List.dropLast_cons_of_ne_nil]
    rw [hdrop, heq]
    split
    · rw [hrec]; rfl
    · rfl
  rw [prsE]
  split
  · rw [hrdA, hover, homega, hsum, hback]; rfl
  · rfl

private theorem prsE_Q_early : ∀ i ≤ Nat.find (parseA_ex Q_ordA), prsE i Q = none := by
  have hfind : Nat.find (parseA_ex Q_ordA) ≤ 9 := by
    refine Nat.find_min' (parseA_ex Q_ordA) ?_
    have hP0 : (parseA 2 P0).isSome = true := by rw [parseA2_P0_eq, Option.isSome_map]; decide +kernel
    have hL : (parseA 2 (base ++ Above.leaf)).isSome = true := parseA_up 1 _ (by decide +kernel)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hP0
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hL
    rw [parseA9_Q_eq, parseA3_R0_eq hu hv]; rfl
  have hR0 : ∀ k ≤ 3, prsE k R0 = none := by
    intro k hk
    rcases k with _ | k
    · rfl
    · by_contra hne
      have hpa := prsE_low k (by omega) R0 (Option.isSome_iff_ne_none.mpr hne)
      rw [show parseA k R0 = none from parseA_Q_step 0 (by omega) k (by omega)] at hpa
      cases hpa
  have hstep : ∀ n ≤ 6, ∀ k ≤ n + 3, prsE k (iterOmega n R0) = none := by
    intro n hn
    induction n with
    | zero => exact hR0
    | succ n ih =>
      intro k hk
      rcases k with _ | k
      · rfl
      · have hprev := ih (by omega) k (by omega)
        have hpar := parseA_Q_step (n + 1) hn k (by omega)
        have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact prsE_omega_none rfl (by decide) (by decide) hpar hprev
  intro i hi
  exact hstep 6 le_rfl i (by omega)

private theorem treeE_P_ne_leaf : ∀ a : WqoE.Lf, treeE P (ordA_ordE P_ordA) ≠ .leaf a := by
  intro a hleaf
  let m := Nat.find (prsE_ex (ordA_ordE P_ordA))
  have hm_le : m ≤ 8 := Nat.find_min' (prsE_ex (ordA_ordE P_ordA)) prsE8_P
  have hm_eq : prsE m P = some (.leaf a) := by
    rw [← hleaf]
    exact (Option.some_get _).symm
  rcases m with _ | k
  · cases hm_eq
  · have hpar : parseA k P = none := parseA_P_step 6 le_rfl k (by omega)
    have hrdA : rdA k P = none := by
      cases h : rdA k P with
      | none => rfl
      | some x => have := rdA_some h; rw [hpar] at this; cases this
    have hch : childOf P = none := by decide
    have hback : backE (prsE k) P = none := by unfold backE; rw [hch]; rfl
    rw [prsE] at hm_eq
    split at hm_eq
    swap; · cases hm_eq
    rw [hrdA, hback] at hm_eq
    rw [Option.map_none, Option.orElse_none] at hm_eq
    rcases orElse_split hm_eq with h | h
    · rcases orElse_split h with h | h
      · unfold overE at h
        split at h
        swap; · cases h
        rcases k with _ | j
        · cases h
        · change WqoE.rdB (WqoE.rd j).1 (WqoE.rd j).2 (rdA j) (P.drop 3) = some (.leaf a) at h
          unfold WqoE.rdB at h
          split at h
          swap; · cases h
          have hblk : Wide.blkAQ (P.drop 3) = false := blkAQ_P_drop_false 6 le_rfl
          have hn5 : next5 (P.drop 3) = none := by decide
          rw [hblk, hn5] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.orElse_none] at h
          rw [Option.orElse_none] at h
          obtain ⟨i, hi⟩ := firstSome_some h
          unfold rdCut at hi
          split at hi
          · cases hi
          · obtain ⟨t, _, hi⟩ := Option.bind_eq_some_iff.mp hi
            obtain ⟨w, _, heq⟩ := Option.map_eq_some_iff.mp hi
            cases heq
      · unfold omegaE at h
        dsimp only at h
        split at h
        swap; · cases h
        obtain ⟨u, _, heq⟩ := Option.map_eq_some_iff.mp h
        cases heq
    · rw [Option.orElse_none] at h
      obtain ⟨c, hc⟩ := firstSome_some h
      unfold sumE at hc
      dsimp only at hc
      split at hc
      swap; · cases hc
      obtain ⟨u, _, hc⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨v, _, heq⟩ := Option.map_eq_some_iff.mp hc
      cases heq

theorem covE_P_Q : covE P Q (ordA_ordE P_ordA) (ordA_ordE Q_ordA) = false := by
  obtain ⟨b, hb, _⟩ := treeE_early Q_ordA prsE_Q_early
  unfold covE
  rw [hb]
  cases ht : treeE P (ordA_ordE P_ordA) with
  | leaf a => exact absurd ht (treeE_P_ne_leaf a)
  | un _ _ => rfl
  | bin _ _ _ => rfl
  | app _ _ => rfl

/-! ## Main refutation -/

/-- **`covE` and `covA` do NOT agree on all of `OrdA`**: `P` (12 rows) and `Q` (13 rows) both lie
in `OrdA`, with `covA P Q = true` and `covE P Q = false`. -/
theorem covE_ne_covA_on_ordA :
    ∃ (P Q : Pat) (p : OrdA P) (q : OrdA Q),
      covE P Q (ordA_ordE p) (ordA_ordE q) = false ∧ covA P Q p q = true :=
  ⟨P, Q, P_ordA, Q_ordA, covE_P_Q, covA_P_Q⟩

/-- Direct negation of universal agreement of `covE` and `covA` on `OrdA`. -/
theorem not_covE_eq_covA_on_ordA :
    ¬ ∀ (P Q : Pat) (p : OrdA P) (q : OrdA Q),
      covE P Q (ordA_ordE p) (ordA_ordE q) = covA P Q p q := by
  intro hall
  have h := hall P Q P_ordA Q_ordA
  rw [covE_P_Q, covA_P_Q] at h
  cases h

end LogicUnity.CrossRepo.GeminiCrossRootCovECovAAgree

#print axioms LogicUnity.CrossRepo.GeminiCrossRootCovECovAAgree.P_ordA
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCovECovAAgree.Q_ordA
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCovECovAAgree.covA_P_Q
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCovECovAAgree.covE_P_Q
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCovECovAAgree.covE_ne_covA_on_ordA
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCovECovAAgree.not_covE_eq_covA_on_ordA
