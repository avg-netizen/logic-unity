import LogicUnity.CrossRepo.Walls3OpusCoveringReflection
import LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal
import LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption

/-!
# Walls3LocalizedIsoReflection: Unanchored Signed Reflection, Top-Covering-Is-Iso Hierarchy,
# and Universal Edge-Maximal Covering-Rigidity after A-R1602

Advances `ROADMAP.md` Queue target `WALLS3` (`HardWallConverseN 3 ↔ CoverRowOneN 3`,
components 1, 3, 6, 9) directly after `A-R1602` (`Walls3OpusCoveringReflection`).

All results are unconditional in every pure `R_n` presentation (`presents (· ≤ n) false rows`,
`1 ≤ n`), with zero `sorry`, zero `native_decide`, and standard axioms
`[propext, Classical.choice, Quot.sound]` only.

## Main results

1. **Bounded & Unanchored Signed Reflection (`IsoReflects`, `LocalIsoReflects`):**
   - `rows1_iff_isoReflects`: for every `δ ≤ b`, `rows 1 δ b ↔ IsoReflects rows n δ b`.
   - `isoReflects_iff_localIsoReflects_of_principal_limit` &
     `rows1_iff_localIsoReflects_of_principal_limit`: at every additively principal limit of
     hard walls `δ` and every `b ≥ δ`, the fixed parameter prefix `X < δ` is redundant:
     `rows 1 δ b ↔ LocalIsoReflects rows n δ b`.
   - `hardWallConverseN_iff_localIsoReflectsAtLimitsN` & `walls3_iff_localIsoReflectsAtLimits_three`:
     **`HardWallConverseN n ↔ CoverRowOneN n ↔ LocalIsoReflectsAtLimitsN n`** for every `n ≥ 1`.

2. **Localized Top-Covering-Is-Isomorphism & Strict-Upgrade Inversion Hierarchy:**
   - `IsTopMinCov`, `exists_isTopMinCov`, `HasIsoTopMinCov`, `NoStrictUpgradeInversion`.
   - `hasIsoTopMinCov_iff_noStrictUpgradeInversion`: for every finite nonempty `Y`, having an
     isomorphic top-minimal covering is equivalent to having no strict-upgrade inversion
     (`H_p(Y) = H_s(Y)`).
   - Hierarchy between `EveryFinsetHasIsoCopyN` and `HardWallConverseN`:
     `EveryFinsetHasIsoCopyN → TopCovEqTopIsoN → LocalTopCovIsIsoAtLimitsN → HardWallConverseN`,
     with `topCovEqTopIsoN_two` at `n = 2`.
   - `signedMin_iff_signedTopMinimal` & `hardWallConverseN_iff_exists_noUpgrade_witness`:
     `HardWallConverseN n` holds iff every hard wall `< coreBoundN n` admits a signed-minimal
     witness with no strict-upgrade inversion.

3. **Universal Edge-Maximal Covering-Rigidity (`CoveringRigidN`, `CoveringRigidBelowN`) & Sharp Obstruction:**
   - `CoveringRigidN rows n U`: every `R_n`-covering of `U` is an `R_n`-isomorphism on `U`.
   - `CoveringRigidBelowN rows n δ U`: every `R_n`-covering of `U` landing below `δ` is an `R_n`-isomorphism on `U`.
   - `exists_coveringRigid_image` & `exists_topMinimal_coveringRigid_image`: EVERY finite
     nonempty `S` admits an `R_n`-covering `f` whose image `U₀ = S.image f` is simultaneously
     `CoveringRigidN` and `TopMinimal` (`f (max S) ∈ PosMinSet`).
   - `exists_topMinimal_coveringRigidBelow_image`: whenever `S` has a covering below `δ`, it
     admits a covering below `δ` whose image is simultaneously `TopMinimal` and
     `CoveringRigidBelowN rows n δ`.
   - `signedTopMinimal_and_coveringRigid_mem_posMinSet`: any covering-rigid signed-minimal
     witness of a hard wall `H` forces `H ∈ PosMinSet`.
   - `leastNonPosWall_witness_obstruction`: at any `IsLeastNonPosWall rows n H₀` with
     `δ := prevWallSup rows H₀`, every signed-minimal witness `Y` fails `CoveringRigidBelowN`,
     admits a `TopMinimal` + `CoveringRigidBelowN` strict-upgrade image below `δ`, and admits
     strict-upgrade coverings with tops in `PosMinSet ∩ (β, δ)` for every `β < δ`.
-/

namespace LogicUnity.CrossRepo.Walls3LocalizedIsoReflection

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal
open LogicUnity.CrossRepo.Walls3OpusCoveringReflection
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Bounded & Unanchored Signed Reflection (`IsoReflects`, `LocalIsoReflects`) -/

section BoundedSignedReflection

variable {rows : Rows} {n : ℕ}

/-- Bounded signed reflection of `[δ, b)` below `δ`: every finite `X < δ` and `Y ⊆ [δ, b)`
have an `R_n`-isomorphism on `X ∪ Y` fixing `X` and sending `Y` below `δ`. -/
def IsoReflects (rows : Rows) (n : ℕ) (δ b : O) : Prop :=
  ∀ X Y : Finset O, (∀ x ∈ X, x < δ) → (∀ y ∈ Y, δ ≤ y ∧ y < b) →
    ∃ f : O → O, IsIsoOnN rows n (X ∪ Y) f ∧ (∀ x ∈ X, f x = x) ∧ (∀ y ∈ Y, f y < δ)

/-- Unanchored signed reflection of `[δ, b)` below `δ`: every finite `Y ⊆ [δ, b)` has an
`R_n`-isomorphism into `[0, δ)` (no fixed parameter prefix `X`). -/
def LocalIsoReflects (rows : Rows) (n : ℕ) (δ b : O) : Prop :=
  ∀ Y : Finset O, (∀ y ∈ Y, δ ≤ y ∧ y < b) →
    ∃ f : O → O, IsIsoOnN rows n Y f ∧ (∀ y ∈ Y, f y < δ)

private noncomputable def pairDiagL (rows : Rows) (n : ℕ) (w : ℕ → O) (i j : ℕ) : Mx :=
  let ordMat : Mx :=
    if w i ≤ w j then .le i j else .neg (.le i j)
  (List.range n).foldl (fun acc r =>
    let atom : Mx :=
      if rows (r + 1) (w i) (w j) then .row (r + 1) i j else .neg (.row (r + 1) i j)
    .conj acc atom) ordMat

private lemma pairDiagL_inScope {rows : Rows} {n N i j : ℕ} (hi : i < N) (hj : j < N)
    (w : ℕ → O) : (pairDiagL rows n w i j).inScope N := by
  unfold pairDiagL
  have hbase : (if w i ≤ w j then (OriginalProblems.Patterns.Matrix.le i j)
      else OriginalProblems.Patterns.Matrix.neg (.le i j)).inScope N := by
    split_ifs <;> exact ⟨hi, hj⟩
  have hfold : ∀ (L : List ℕ) (acc : Mx), acc.inScope N →
      (L.foldl (fun acc r =>
        let atom : Mx :=
          if rows (r + 1) (w i) (w j) then .row (r + 1) i j else .neg (.row (r + 1) i j)
        .conj acc atom) acc).inScope N := by
    intro L
    induction L with
    | nil => intro acc hacc; exact hacc
    | cons r rs ih =>
      intro acc hacc
      apply ih
      refine ⟨hacc, ?_⟩
      split_ifs <;> exact ⟨hi, hj⟩
  exact hfold (List.range n) _ hbase

private lemma pairDiagL_eval {rows : Rows} {n i j : ℕ} (w u : ℕ → O) :
    (pairDiagL rows n w i j).eval rows (· ≤ n) false u ↔
      (u i ≤ u j ↔ w i ≤ w j) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j)) := by
  unfold pairDiagL
  have hfold : ∀ (L : List ℕ) (acc : Mx),
      (L.foldl (fun acc r =>
        let atom : Mx :=
          if rows (r + 1) (w i) (w j) then .row (r + 1) i j else .neg (.row (r + 1) i j)
        .conj acc atom) acc).eval rows (· ≤ n) false u ↔
        acc.eval rows (· ≤ n) false u ∧
        ∀ r ∈ L, ((r + 1 ≤ n ∧ rows (r + 1) (u i) (u j)) ↔ rows (r + 1) (w i) (w j)) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons r rs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [OriginalProblems.Patterns.Matrix.eval, List.mem_cons, forall_eq_or_imp]
      have hatom : (if rows (r + 1) (w i) (w j) then OriginalProblems.Patterns.Matrix.row (r + 1) i j
          else OriginalProblems.Patterns.Matrix.neg (.row (r + 1) i j)).eval rows (· ≤ n) false u ↔
          ((r + 1 ≤ n ∧ rows (r + 1) (u i) (u j)) ↔ rows (r + 1) (w i) (w j)) := by
        split_ifs with hr <;> simp [OriginalProblems.Patterns.Matrix.eval, hr]
      rw [hatom, and_assoc]
  rw [hfold]
  have hord : (if w i ≤ w j then OriginalProblems.Patterns.Matrix.le i j
      else OriginalProblems.Patterns.Matrix.neg (.le i j)).eval
      rows (· ≤ n) false u ↔ (u i ≤ u j ↔ w i ≤ w j) := by
    split_ifs with h <;> simp [OriginalProblems.Patterns.Matrix.eval, h]
  rw [hord]
  apply and_congr_right
  intro _
  constructor
  · intro h k hk1 hkn
    have hmem : k - 1 ∈ List.range n := List.mem_range.mpr (by omega)
    have h1 := h (k - 1) hmem
    have hkeq : k - 1 + 1 = k := by omega
    rw [hkeq] at h1
    simpa [hkn] using h1
  · intro h r hr
    have hrn : r + 1 ≤ n := by have := List.mem_range.mp hr; omega
    simpa [hrn] using h (r + 1) (by omega) hrn

private noncomputable def fullDiagL (rows : Rows) (n N : ℕ) (w : ℕ → O) : Mx :=
  (List.range N).foldl (fun acc i =>
    (List.range N).foldl (fun acc' j => .conj acc' (pairDiagL rows n w i j)) acc) (.eqn 0 0)

private lemma fullDiagL_inScope {rows : Rows} {n N : ℕ} (hN : 0 < N) (w : ℕ → O) :
    (fullDiagL rows n N w).inScope N := by
  unfold fullDiagL
  have hinner : ∀ (i : ℕ), i < N → ∀ (L : List ℕ), (∀ j ∈ L, j < N) → ∀ (acc : Mx),
      acc.inScope N →
      (L.foldl (fun acc' j => OriginalProblems.Patterns.Matrix.conj acc' (pairDiagL rows n w i j)) acc).inScope N := by
    intro i hi L
    induction L with
    | nil => intro _ acc hacc; exact hacc
    | cons j js ih =>
      intro hL acc hacc
      apply ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact ⟨hacc, pairDiagL_inScope hi (hL j List.mem_cons_self) w⟩
  have houter : ∀ (L : List ℕ), (∀ i ∈ L, i < N) → ∀ (acc : Mx), acc.inScope N →
      (L.foldl (fun acc i =>
        (List.range N).foldl (fun acc' j => OriginalProblems.Patterns.Matrix.conj acc' (pairDiagL rows n w i j)) acc)
        acc).inScope N := by
    intro L
    induction L with
    | nil => intro _ acc hacc; exact hacc
    | cons i is ih =>
      intro hL acc hacc
      apply ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact hinner i (hL i List.mem_cons_self) (List.range N)
        (fun j hj => List.mem_range.mp hj) acc hacc
  exact houter (List.range N) (fun i hi => List.mem_range.mp hi) (.eqn 0 0) ⟨hN, hN⟩

private lemma fullDiagL_eval {rows : Rows} {n N : ℕ} (w u : ℕ → O) :
    (fullDiagL rows n N w).eval rows (· ≤ n) false u ↔
      ∀ i < N, ∀ j < N,
        (u i ≤ u j ↔ w i ≤ w j) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j)) := by
  unfold fullDiagL
  have hinner : ∀ (i : ℕ) (L : List ℕ) (acc : Matrix),
      (L.foldl (fun acc' j => Matrix.conj acc' (pairDiagL rows n w i j)) acc).eval
        rows (· ≤ n) false u ↔
      acc.eval rows (· ≤ n) false u ∧
      ∀ j ∈ L, (u i ≤ u j ↔ w i ≤ w j) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j)) := by
    intro i L
    induction L with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [Matrix.eval, pairDiagL_eval, List.mem_cons, forall_eq_or_imp, and_assoc]
  have houter : ∀ (L : List ℕ) (acc : Matrix),
      (L.foldl (fun acc i =>
        (List.range N).foldl (fun acc' j => Matrix.conj acc' (pairDiagL rows n w i j)) acc)
        acc).eval rows (· ≤ n) false u ↔
      acc.eval rows (· ≤ n) false u ∧
      ∀ i ∈ L, ∀ j < N,
        (u i ≤ u j ↔ w i ≤ w j) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j)) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons i is ih =>
      intro acc
      rw [List.foldl_cons, ih, hinner]
      simp only [List.mem_range, List.mem_cons, forall_eq_or_imp, and_assoc]
  rw [houter]
  simp [Matrix.eval]

/-- **Exact bounded signed reflection (`rows1_iff_isoReflects`):**
For every pure `R_n` presentation (`1 ≤ n`) and every `δ ≤ b`,
`rows 1 δ b ↔ IsoReflects rows n δ b`. -/
theorem rows1_iff_isoReflects
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {δ b : O} (hδb : δ ≤ b) :
    rows 1 δ b ↔ IsoReflects rows n δ b := by
  constructor
  · intro hrow1 X Y hX hY
    by_cases hYne : Y.Nonempty
    · let m : ℕ := Y.card
      have hm : 0 < m := Finset.card_pos.mpr hYne
      let p_n : ℕ := X.card
      let eY : Fin m ≃o Y := Y.orderIsoOfFin rfl
      let eX : Fin p_n ≃o X := X.orderIsoOfFin rfl
      let wY : Fin m → O := fun i => (eY i).1
      let vX : ℕ → O := fun j => if hj : j < p_n then (eX ⟨j, hj⟩).1 else 0
      have hNpos : 0 < m + p_n := by omega
      let w0 : ℕ → O := RnFiniteDiagramCap.assign wY vX
      let p : Matrix := fullDiagL rows n (m + p_n) w0
      have hp_scope : p.inScope (m + p_n) := fullDiagL_inScope hNpos w0
      have hvX_lt : ∀ j < p_n, vX j < δ := by
        intro j hj
        simp only [vX, dif_pos hj]
        exact hX _ (eX ⟨j, hj⟩).2
      have hreal_b : RnFiniteDiagramCap.RealizedBelow rows (· ≤ n) false m p vX b := by
        refine ⟨wY, fun i => (hY (wY i) (eY i).2).2, ?_⟩
        rw [fullDiagL_eval]
        intro i _ j _
        exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
      obtain ⟨uY, huY_lt, huY_eval⟩ :=
        (RnFiniteDiagramCap.finite_diagram_iff hR one_pos hn hrow1 m p_n p hp_scope vX hvX_lt).2
          hreal_b
      rw [fullDiagL_eval] at huY_eval
      let u0 : ℕ → O := RnFiniteDiagramCap.assign uY vX
      let f : O → O := fun z =>
        if hz : z ∈ Y then uY (eY.symm ⟨z, hz⟩) else z
      have hfX : ∀ x ∈ X, f x = x := by
        intro x hx
        have hnotY : x ∉ Y := fun hxY => (hX x hx).not_ge (hY x hxY).1
        simp [f, hnotY]
      have hfY : ∀ (y : O) (hy : y ∈ Y), f y = uY (eY.symm ⟨y, hy⟩) := fun y hy => by simp [f, hy]
      have hidx : ∀ z ∈ X ∪ Y, ∃ idx < m + p_n, w0 idx = z ∧ u0 idx = f z := by
        intro z hz
        rcases Finset.mem_union.mp hz with hzX | hzY
        · let j : Fin p_n := eX.symm ⟨z, hzX⟩
          refine ⟨m + j.val, by omega, ?_, ?_⟩
          · simp [w0, RnFiniteDiagramCap.assign, vX, j.isLt, j]
          · simp [u0, RnFiniteDiagramCap.assign, vX, j.isLt, j, hfX z hzX]
        · let i : Fin m := eY.symm ⟨z, hzY⟩
          refine ⟨i.val, by omega, ?_, ?_⟩
          · simp [w0, RnFiniteDiagramCap.assign, wY, i.isLt, i]
          · simp [u0, RnFiniteDiagramCap.assign, i.isLt, i, hfY z hzY]
      have hiso : IsIsoOnN rows n (X ∪ Y) f := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          obtain ⟨ia, hia, hwa, hua⟩ := hidx a ha
          obtain ⟨ib, hib, hwb, hub⟩ := hidx b hb
          have hle : u0 ib ≤ u0 ia ↔ w0 ib ≤ w0 ia := (huY_eval ib hib ia hia).1
          rw [hwa, hwb, hua, hub] at hle
          exact lt_of_not_ge (fun hge => hab.not_ge (hle.mp hge))
        · intro a ha b hb k hk1 hkn
          obtain ⟨ia, hia, hwa, hua⟩ := hidx a ha
          obtain ⟨ib, hib, hwb, hub⟩ := hidx b hb
          have hrows : rows k (u0 ia) (u0 ib) ↔ rows k (w0 ia) (w0 ib) :=
            (huY_eval ia hia ib hib).2 k hk1 hkn
          rwa [hwa, hwb, hua, hub] at hrows
      refine ⟨f, hiso, hfX, fun y hy => ?_⟩
      rw [hfY y hy]; exact huY_lt _
    · rw [Finset.not_nonempty_iff_eq_empty] at hYne
      subst hYne
      refine ⟨id, ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => Iff.rfl⟩,
        fun _ _ => rfl, fun y hy => absurd hy (Finset.notMem_empty y)⟩
  · intro hrefl
    rw [hR.2 1 one_pos hn δ b]
    refine ⟨hδb, ?_⟩
    intro blocks hlen p_n p hp v hv
    match blocks with
    | [] => exact Iff.rfl
    | [m] =>
      change (∃ x : Fin m → O, (∀ i, x i < δ) ∧ ¬ evN rows n p (push m x v)) ↔
        (∃ x : Fin m → O, (∀ i, x i < b) ∧ ¬ evN rows n p (push m x v))
      constructor
      · rintro ⟨x, hx, hev⟩
        exact ⟨x, fun i => lt_of_lt_of_le (hx i) hδb, hev⟩
      · rintro ⟨x, hx, hev⟩
        let S : Finset O :=
          ((Finset.range p_n).image v) ∪ ((Finset.univ : Finset (Fin m)).image x)
        let X : Finset O := S.filter (· < δ)
        let Y : Finset O := S.filter (δ ≤ ·)
        have hX : ∀ a ∈ X, a < δ := fun a ha => (Finset.mem_filter.mp ha).2
        have hY : ∀ y ∈ Y, δ ≤ y ∧ y < b := by
          intro y hy
          obtain ⟨hyS, hδy⟩ := Finset.mem_filter.mp hy
          refine ⟨hδy, ?_⟩
          rcases Finset.mem_union.mp hyS with hyV | hyX
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyV
            exact (hv j (Finset.mem_range.mp hj)).trans_le hδb
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyX
            exact hx i
        have hXY : ∀ z, z ∈ X ∪ Y ↔ z ∈ S := by
          intro z
          simp only [Finset.mem_union, X, Y, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hz
            rcases lt_or_ge z δ with hlt | hge
            · exact Or.inl ⟨hz, hlt⟩
            · exact Or.inr ⟨hz, hge⟩
        obtain ⟨f, hiso, hfix, hmap⟩ := hrefl X Y hX hY
        let x' : Fin m → O := fun i => f (x i)
        have hx'_lt : ∀ i, x' i < δ := by
          intro i
          have hmemS : x i ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
          rcases lt_or_ge (x i) δ with hlt | hge
          · have hmemX : x i ∈ X := Finset.mem_filter.mpr ⟨hmemS, hlt⟩
            simpa [x', hfix (x i) hmemX] using hlt
          · have hmemY : x i ∈ Y := Finset.mem_filter.mpr ⟨hmemS, hge⟩
            exact hmap (x i) hmemY
        have hpush_mem : ∀ idx < m + p_n, push m x v idx ∈ X ∪ Y := by
          intro idx hidx
          rw [hXY]
          by_cases hm : idx < m
          · have : push m x v idx = x ⟨idx, hm⟩ := by simp [push, hm]
            rw [this]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_univ _))
          · have hjn : idx - m < p_n := by omega
            have : push m x v idx = v (idx - m) := by simp [push, hm]
            rw [this]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_range.mpr hjn))
        have hpush_eq : ∀ idx < m + p_n, push m x' v idx = f (push m x v idx) := by
          intro idx hidx
          by_cases hm : idx < m
          · simp [push, hm, x']
          · have hjn : idx - m < p_n := by omega
            have hmemX : v (idx - m) ∈ X := Finset.mem_filter.mpr
              ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_range.mpr hjn)),
               hv (idx - m) hjn⟩
            simp [push, hm, hfix (v (idx - m)) hmemX]
        have hSame : SameTypeN rows n (m + p_n) (push m x' v) (push m x v) := by
          intro i hi j hj
          rw [hpush_eq i hi, hpush_eq j hj]
          have hiU := hpush_mem i hi
          have hjU := hpush_mem j hj
          refine ⟨?_, fun k hk1 hkn => hiso.2 _ hiU _ hjU k hk1 hkn⟩
          exact hiso.1.le_iff_le hiU hjU
        have hp' : p.inScope (m + p_n) := by simpa using hp
        exact ⟨x', hx'_lt, fun h => hev ((eval_congrN hR p (m + p_n) _ _ hp' hSame).mp h)⟩
    | _ :: _ :: _ => simp at hlen


/-- **Unanchoring theorem at additively principal limits of hard walls.**
When `δ > 0` is additively principal and a limit of hard walls, bounded signed reflection
with a fixed parameter prefix `X < δ` (`IsoReflects`) is equivalent to unanchored signed
reflection (`LocalIsoReflects`). -/
theorem isoReflects_iff_localIsoReflects_of_principal_limit
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ b : O} (hδ0 : 0 < δ) (hP : Ordinal.IsPrincipal (· + ·) δ)
    (hcof : ∀ β < δ, ∃ W, HardWall rows W ∧ β < W ∧ W < δ) :
    IsoReflects rows n δ b ↔ LocalIsoReflects rows n δ b := by
  constructor
  · intro hiso Y hY
    obtain ⟨f, hf, -, hmap⟩ := hiso ∅ Y (by simp) hY
    refine ⟨f, ?_, hmap⟩
    simpa using hf
  · intro hloc X Y hX hY
    let β : O := if h : X.Nonempty then X.max' h else 0
    have hβδ : β < δ := by
      by_cases hne : X.Nonempty
      · simp only [β, dif_pos hne]
        exact hX (X.max' hne) (Finset.max'_mem X hne)
      · simp only [β, dif_neg hne]
        exact hδ0
    have hXβ : ∀ x ∈ X, x ≤ β := by
      intro x hx
      have hne : X.Nonempty := ⟨x, hx⟩
      simp only [β, dif_pos hne]
      exact Finset.le_max' X x hx
    obtain ⟨W₁, hW₁, hβW₁, hW₁δ⟩ := hcof β hβδ
    obtain ⟨W₂, hW₂, hW₁W₂, hW₂δ⟩ := hcof W₁ hW₁δ
    obtain ⟨g, hg, hglt⟩ := hloc Y hY
    let f : O → O := fun z => if z < δ then z else W₂ + g z
    have hX_of_lt : ∀ z ∈ X ∪ Y, z < δ → z ∈ X := by
      intro z hz hlt
      rcases Finset.mem_union.mp hz with hx | hy
      · exact hx
      · exact absurd hlt (not_lt_of_ge (hY z hy).1)
    have hY_of_ge : ∀ z ∈ X ∪ Y, ¬ z < δ → z ∈ Y := by
      intro z hz hge
      rcases Finset.mem_union.mp hz with hx | hy
      · exact absurd (hX z hx) hge
      · exact hy
    refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro u hu v hv huv
      by_cases huδ : u < δ <;> by_cases hvδ : v < δ
      · simp only [f, if_pos huδ, if_pos hvδ]
        exact huv
      · simp only [f, if_pos huδ, if_neg hvδ]
        have huX : u ∈ X := hX_of_lt u hu huδ
        exact ((hXβ u huX).trans_lt hβW₁).trans (hW₁W₂.trans_le le_self_add)
      · exact absurd (huv.trans hvδ) huδ
      · simp only [f, if_neg huδ, if_neg hvδ]
        have huY : u ∈ Y := hY_of_ge u hu huδ
        have hvY : v ∈ Y := hY_of_ge v hv hvδ
        exact (add_lt_add_iff_left W₂).mpr (hg.1 huY hvY huv)
    · intro u hu v hv k hk1 hkn
      by_cases huδ : u < δ <;> by_cases hvδ : v < δ
      · simp only [f, if_pos huδ, if_pos hvδ]
      · simp only [f, if_pos huδ, if_neg hvδ]
        have huX : u ∈ X := hX_of_lt u hu huδ
        have huW₁ : u < W₁ := (hXβ u huX).trans_lt hβW₁
        have hvge : δ ≤ v := le_of_not_gt hvδ
        have h1 : ¬ rows k (W₂ + g v) u := fun hr => by
          have := Proofs.N61.presented_row_le hR hkn hr
          exact (huW₁.trans (hW₁W₂.trans_le le_self_add)).not_ge this
        have hL : ¬ rows k u (W₂ + g v) :=
          hardWall_not_rowsK hR hn hW₁ hk1 hkn huW₁.le (hW₁W₂.trans_le le_self_add)
        have hR' : ¬ rows k u v :=
          hardWall_not_rowsK hR hn hW₁ hk1 hkn huW₁.le (hW₁δ.trans_le hvge)
        exact iff_of_false hL hR'
      · simp only [f, if_neg huδ, if_pos hvδ]
        have hvX : v ∈ X := hX_of_lt v hv hvδ
        have hvW₁ : v < W₁ := (hXβ v hvX).trans_lt hβW₁
        have huge : δ ≤ u := le_of_not_gt huδ
        have hL : ¬ rows k (W₂ + g u) v := fun hr =>
          (hvW₁.trans (hW₁W₂.trans_le le_self_add)).not_ge
            (Proofs.N61.presented_row_le hR hkn hr)
        have hR' : ¬ rows k u v := fun hr =>
          (hvδ.trans_le huge).not_ge (Proofs.N61.presented_row_le hR hkn hr)
        exact iff_of_false hL hR'
      · simp only [f, if_neg huδ, if_neg hvδ]
        have huY : u ∈ Y := hY_of_ge u hu huδ
        have hvY : v ∈ Y := hY_of_ge v hv hvδ
        rcases le_or_gt u v with huv | hvu
        · have hguv : g u ≤ g v := hg.1.monotoneOn huY hvY huv
          rw [shift_iff_N hR hn hW₂ (g v) (g u) hguv k hk1 hkn]
          exact hg.2 u huY v hvY k hk1 hkn
        · have hgvu : g v < g u := hg.1 hvY huY hvu
          have hL : ¬ rows k (W₂ + g u) (W₂ + g v) := fun hr =>
            ((add_lt_add_iff_left W₂).mpr hgvu).not_ge
              (Proofs.N61.presented_row_le hR hkn hr)
          have hR' : ¬ rows k u v := fun hr =>
            hvu.not_ge (Proofs.N61.presented_row_le hR hkn hr)
          exact iff_of_false hL hR'
    · intro x hx
      simp only [f, if_pos (hX x hx)]
    · intro y hy
      have hge : ¬ y < δ := not_lt_of_ge (hY y hy).1
      simp only [f, if_neg hge]
      exact hP hW₂δ (hglt y hy)

/-- At an additively principal limit of hard walls `δ`, pure row one `rows 1 δ b` is
characterized by unanchored signed reflection `LocalIsoReflects rows n δ b`. -/
theorem rows1_iff_localIsoReflects_of_principal_limit
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ b : O} (hδ0 : 0 < δ) (hδb : δ ≤ b) (hP : Ordinal.IsPrincipal (· + ·) δ)
    (hcof : ∀ β < δ, ∃ W, HardWall rows W ∧ β < W ∧ W < δ) :
    rows 1 δ b ↔ LocalIsoReflects rows n δ b :=
  (rows1_iff_isoReflects hR hn hδb).trans
    (isoReflects_iff_localIsoReflects_of_principal_limit hR hn hδ0 hP hcof)

/-- **Unanchored covering-to-iso reflection at additively principal limits below the core.**
Every additively principal limit `δ` of `canonicalRange n` and every `b ∈ [δ, coreBoundN n]`
that satisfies `CoverReflects` also satisfies `LocalIsoReflects`. -/
def LocalIsoReflectsAtLimitsN (n : ℕ) : Prop :=
  ∀ δ b : O, 0 < δ → δ ≤ b → b ≤ coreBoundN n →
    Ordinal.IsPrincipal (· + ·) δ →
    (∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ) →
    CoverReflects (canon (· ≤ n) false) n δ b →
    LocalIsoReflects (canon (· ≤ n) false) n δ b

/-- **Main equivalence (Section 1):** `HardWallConverseN n` is equivalent to
`LocalIsoReflectsAtLimitsN n` for every `n ≥ 1`. -/
theorem hardWallConverseN_iff_localIsoReflectsAtLimitsN {n : ℕ} (hn : 1 ≤ n) :
    HardWallConverseN n ↔ LocalIsoReflectsAtLimitsN n := by
  have hR := presents_canon (· ≤ n) false
  have hP := posMinSet_eq_canonicalRange hn hR
  constructor
  · intro hconv δ b hδ0 hδb hb hprinc hcof hcr
    have hrow : canon (· ≤ n) false 1 δ b :=
      (hardWallConverseN_iff_coverRowOneN hn).mp hconv δ b hδ0 hδb hb hcof hcr
    have hiso : IsoReflects (canon (· ≤ n) false) n δ b :=
      (rows1_iff_isoReflects hR hn hδb).mp hrow
    have hcofW : ∀ β < δ, ∃ W, HardWall (canon (· ≤ n) false) W ∧ β < W ∧ W < δ := by
      intro β hβ
      obtain ⟨W, hW, h1, h2⟩ := hcof β hβ
      exact ⟨W, posMin_hardWall hR hn (hP.symm ▸ hW), h1, h2⟩
    exact (isoReflects_iff_localIsoReflects_of_principal_limit hR hn hδ0 hprinc hcofW).mp hiso
  · intro hloc
    by_contra hnot
    let Bad : Set O := { H : O | H < coreBoundN n ∧ HardWall (canon (· ≤ n) false) H ∧
        H ∉ PosMinSet (canon (· ≤ n) false) n }
    have hExists : Bad.Nonempty := by
      by_contra hall
      rw [Set.not_nonempty_iff_eq_empty] at hall
      apply hnot
      intro H hHlt hHW
      by_contra hnotC
      have hmem : H ∈ Bad := ⟨hHlt, hHW, fun hPmem => hnotC (hP ▸ hPmem)⟩
      rw [hall] at hmem
      exact hmem
    let H₀ := WellFounded.min wellFounded_lt Bad hExists
    have hH₀_mem : H₀ ∈ Bad := WellFounded.min_mem wellFounded_lt Bad hExists
    have hmin : IsLeastNonPosWall (canon (· ≤ n) false) n H₀ := by
      refine ⟨hH₀_mem.2.1, hH₀_mem.2.2, ?_⟩
      intro H hHH₀ hHW
      by_contra hnotP
      exact WellFounded.not_lt_min wellFounded_lt Bad
        ⟨hHH₀.trans hH₀_mem.1, hHW, hnotP⟩ hHH₀
    let δ := prevWallSup (canon (· ≤ n) false) H₀
    have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin
    have hδlt : δ < H₀ := leastNonPosWall_sup_lt hR hn hmin
    have hprinc : Ordinal.IsPrincipal (· + ·) δ :=
      leastNonPosWall_sup_isPrincipal hR hn hmin
    have hδ0 : 0 < δ := hlim.1
    have hcofP : ∀ β < δ, ∃ W ∈ PosMinSet (canon (· ≤ n) false) n, β < W ∧ W < δ := by
      intro β hβ
      obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
      exact ⟨W, hmin.2.2 W (hWδ.trans hδlt) hWW, hβW, hWδ⟩
    have hcofC : ∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ := by
      intro β hβ
      obtain ⟨W, hWP, h1, h2⟩ := hcofP β hβ
      exact ⟨W, hP ▸ hWP, h1, h2⟩
    have hcofW : ∀ β < δ, ∃ W, HardWall (canon (· ≤ n) false) W ∧ β < W ∧ W < δ := by
      intro β hβ
      obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
      exact ⟨W, hWW, hβW, hWδ⟩
    have hnoP : ∀ W ∈ PosMinSet (canon (· ≤ n) false) n, δ ≤ W → ¬ W < H₀ + 1 := by
      intro W hWP hδW hWlt
      have hWle : W ≤ H₀ := Order.lt_add_one_iff.mp hWlt
      rcases lt_or_eq_of_le hWle with hWltH₀ | rfl
      · exact leastNonPosWall_no_hardWall_between hR hn hmin hδW hWltH₀
          (posMin_hardWall hR hn hWP)
      · exact hmin.2.1 hWP
    have hcr : CoverReflects (canon (· ≤ n) false) n δ (H₀ + 1) :=
      coverReflects_of_cofinal_posMin hR hn hδ0 hcofP (fun W hWP hWlt => by
        by_contra hge
        exact hnoP W hWP (le_of_not_gt hge) hWlt)
    have hlocδ : LocalIsoReflects (canon (· ≤ n) false) n δ (H₀ + 1) :=
      hloc δ (H₀ + 1) hδ0 (hδlt.le.trans le_self_add) (Order.add_one_le_of_lt hH₀_mem.1)
        hprinc hcofC hcr
    have hrow : canon (· ≤ n) false 1 δ (H₀ + 1) :=
      (rows1_iff_localIsoReflects_of_principal_limit hR hn hδ0
        (hδlt.le.trans le_self_add) hprinc hcofW).mpr hlocδ
    exact hmin.1 δ hδlt.le (H₀ + 1) (lt_add_one H₀) hrow

/-- Direct equivalence with `CoverRowOneN n` (A-R1602). -/
theorem coverRowOneN_iff_localIsoReflectsAtLimitsN {n : ℕ} (hn : 1 ≤ n) :
    CoverRowOneN n ↔ LocalIsoReflectsAtLimitsN n :=
  (hardWallConverseN_iff_coverRowOneN hn).symm.trans
    (hardWallConverseN_iff_localIsoReflectsAtLimitsN hn)

/-- **WALLS3 restated in unanchored local-iso form.** -/
theorem walls3_iff_localIsoReflectsAtLimits_three :
    HardWallConverseN 3 ↔ LocalIsoReflectsAtLimitsN 3 :=
  hardWallConverseN_iff_localIsoReflectsAtLimitsN (by decide)

end BoundedSignedReflection

/-! ### 2. Top-Minimal Coverings & Strict-Upgrade Inversion Hierarchy -/

section TopMinimalCoveringHierarchy

variable {rows : Rows} {n : ℕ}

/-- `f` is a top-minimal `R_n`-covering of a nonempty finite set `Y`: it attains the least
possible top element `H_p(Y)` among all `R_n`-coverings of `Y`. -/
def IsTopMinCov (rows : Rows) (n : ℕ) (Y : Finset O) (hne : Y.Nonempty) (f : O → O) : Prop :=
  IsCoveringN rows n Y f ∧ ∀ g : O → O, IsCoveringN rows n Y g → f (Y.max' hne) ≤ g (Y.max' hne)

/-- Every nonempty finite set admits a top-minimal `R_n`-covering. -/
theorem exists_isTopMinCov (rows : Rows) (n : ℕ) (Y : Finset O) (hne : Y.Nonempty) :
    ∃ f : O → O, IsTopMinCov rows n Y hne f := by
  let S : Set O := { α | ∃ f : O → O, IsCoveringN rows n Y f ∧ f (Y.max' hne) = α }
  have hS : S.Nonempty := ⟨Y.max' hne, id, isCoveringN_id Y, rfl⟩
  obtain ⟨f, hf, hf_eq⟩ := WellFounded.min_mem wellFounded_lt S hS
  refine ⟨f, hf, fun g hg => ?_⟩
  rw [hf_eq]
  exact le_of_not_gt fun hlt =>
    WellFounded.not_lt_min wellFounded_lt S ⟨g, hg, rfl⟩ hlt

/-- The image of a top-minimal covering `f` of `Y` is `TopMinimal` at `f (Y.max' hne)`. -/
theorem topMinimal_image_of_isTopMinCov {Y : Finset O} {hne : Y.Nonempty} {f : O → O}
    (hf : IsTopMinCov rows n Y hne f) :
    TopMinimal rows n (Y.image f) (f (Y.max' hne)) := by
  refine ⟨Finset.mem_image_of_mem f (Finset.max'_mem Y hne), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact StrictMonoOn.monotoneOn hf.1.1 hy (Finset.max'_mem Y hne) (Finset.le_max' Y y hy)
  · intro g hg
    have hcomp : IsCoveringN rows n Y (g ∘ f) := covering_comp hf.1 hg
    exact hf.2 (g ∘ f) hcomp

/-- `Y` has an `R_n`-isomorphic top-minimal covering (`H_p(Y) = H_s(Y)`). -/
def HasIsoTopMinCov (rows : Rows) (n : ℕ) (Y : Finset O) (hne : Y.Nonempty) : Prop :=
  ∃ f : O → O, IsIsoOnN rows n Y f ∧ IsTopMinCov rows n Y hne f

/-- `Y` has no strict-upgrade inversion: no `R_n`-covering of `Y` can place its top strictly
below the top of every `R_n`-isomorphic copy of `Y`. -/
def NoStrictUpgradeInversion (rows : Rows) (n : ℕ) (Y : Finset O) (hne : Y.Nonempty) : Prop :=
  ∀ f : O → O, IsCoveringN rows n Y f →
    ∃ g : O → O, IsIsoOnN rows n Y g ∧ g (Y.max' hne) ≤ f (Y.max' hne)

/-- Having an isomorphic top-minimal covering is equivalent to having no strict-upgrade
inversion. -/
theorem hasIsoTopMinCov_iff_noStrictUpgradeInversion
    {Y : Finset O} {hne : Y.Nonempty} :
    HasIsoTopMinCov rows n Y hne ↔ NoStrictUpgradeInversion rows n Y hne := by
  constructor
  · rintro ⟨f₀, hiso, hmin⟩ f hf
    exact ⟨f₀, hiso, hmin.2 f hf⟩
  · intro hno
    obtain ⟨f₀, hf₀⟩ := exists_isTopMinCov rows n Y hne
    obtain ⟨g, hg_iso, hg_le⟩ := hno f₀ hf₀.1
    refine ⟨g, hg_iso, hg_iso.toCoveringN, fun h hh => hg_le.trans (hf₀.2 h hh)⟩

/-- Global top-covering-is-isomorphism: every nonempty finite `Y` has `H_p(Y) = H_s(Y)`. -/
def TopCovEqTopIsoN (rows : Rows) (n : ℕ) : Prop :=
  ∀ (Y : Finset O) (hne : Y.Nonempty), HasIsoTopMinCov rows n Y hne

/-- Localized top-covering-is-isomorphism at additively principal limits below the core. -/
def LocalTopCovIsIsoAtLimitsN (n : ℕ) : Prop :=
  ∀ δ b : O, 0 < δ → δ ≤ b → b ≤ coreBoundN n →
    Ordinal.IsPrincipal (· + ·) δ →
    (∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ) →
    CoverReflects (canon (· ≤ n) false) n δ b →
    ∀ (Y : Finset O) (hne : Y.Nonempty), (∀ y ∈ Y, δ ≤ y ∧ y < b) →
      HasIsoTopMinCov (canon (· ≤ n) false) n Y hne

/-- `EveryFinsetHasIsoCopyN` implies `TopCovEqTopIsoN`. -/
theorem everyFinsetHasIsoCopyN_implies_topCovEqTopIsoN
    (h : EveryFinsetHasIsoCopyN rows n) : TopCovEqTopIsoN rows n := by
  intro Y hne
  obtain ⟨e, he_iso, he_min⟩ := h Y
  have hcov := isoCopy_is_pointwiseLeastCov he_iso he_min
  exact ⟨e, he_iso, hcov.1, fun g hg => hcov.2 g hg (Y.max' hne) (Finset.max'_mem Y hne)⟩

/-- `TopCovEqTopIsoN` implies `LocalTopCovIsIsoAtLimitsN`. -/
theorem topCovEqTopIsoN_implies_localTopCovIsIsoAtLimitsN {n : ℕ}
    (h : TopCovEqTopIsoN (canon (· ≤ n) false) n) : LocalTopCovIsIsoAtLimitsN n :=
  fun _ _ _ _ _ _ _ _ Y hne _ => h Y hne

/-- `LocalTopCovIsIsoAtLimitsN n` implies `LocalIsoReflectsAtLimitsN n`. -/
theorem localTopCovIsIsoAtLimitsN_implies_localIsoReflectsAtLimitsN {n : ℕ}
    (h : LocalTopCovIsIsoAtLimitsN n) : LocalIsoReflectsAtLimitsN n := by
  intro δ b hδ0 hδb hb hprinc hcof hcr Y hY
  by_cases hne : Y.Nonempty
  · obtain ⟨f, hf_iso, hf_min⟩ := h δ b hδ0 hδb hb hprinc hcof hcr Y hne hY
    obtain ⟨g, hg_cov, -, hg_lt⟩ := hcr ∅ Y (by simp) hY
    have hg_covY : IsCoveringN (canon (· ≤ n) false) n Y g := by simpa using hg_cov
    have htop_lt : f (Y.max' hne) < δ :=
      (hf_min.2 g hg_covY).trans_lt (hg_lt (Y.max' hne) (Finset.max'_mem Y hne))
    refine ⟨f, hf_iso, fun y hy => ?_⟩
    exact (hf_iso.1.monotoneOn hy (Finset.max'_mem Y hne) (Finset.le_max' Y y hy)).trans_lt
      htop_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨id, ⟨by simp [StrictMonoOn], by simp⟩, by simp⟩

/-- `LocalTopCovIsIsoAtLimitsN n` implies `HardWallConverseN n`. -/
theorem localTopCovIsIsoAtLimitsN_implies_hardWallConverseN {n : ℕ} (hn : 1 ≤ n)
    (h : LocalTopCovIsIsoAtLimitsN n) : HardWallConverseN n :=
  (hardWallConverseN_iff_localIsoReflectsAtLimitsN hn).mpr
    (localTopCovIsIsoAtLimitsN_implies_localIsoReflectsAtLimitsN h)

/-- At `n = 2`, global `TopCovEqTopIsoN` holds unconditionally. -/
theorem topCovEqTopIsoN_two : TopCovEqTopIsoN (canon (· ≤ 2) false) 2 :=
  everyFinsetHasIsoCopyN_implies_topCovEqTopIsoN everyFinsetHasIsoCopyN_two

/-- A finite set `U` is signed-top-minimal at `H` if `H = max U` cannot be lowered by any
`R_n`-isomorphism on `U`. -/
def SignedTopMinimal (rows : Rows) (n : ℕ) (U : Finset O) (H : O) : Prop :=
  H ∈ U ∧ (∀ x ∈ U, x ≤ H) ∧ ∀ f : O → O, IsIsoOnN rows n U f → H ≤ f H

/-- `SignedMinSet` is characterized by `SignedTopMinimal` finite witnesses. -/
theorem signedMin_iff_signedTopMinimal {H : O} :
    H ∈ SignedMinSet rows n ↔ ∃ U : Finset O, SignedTopMinimal rows n U H := by
  constructor
  · rintro ⟨m, T, ⟨w, hw_mono, hw_real, hw_last⟩, hmin⟩
    have hmem : ∀ i, w i ∈ Finset.univ.image w := fun i =>
      Finset.mem_image_of_mem w (Finset.mem_univ i)
    refine ⟨Finset.univ.image w, ?_, ?_, ?_⟩
    · rw [← hw_last]
      exact hmem _
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [← hw_last]
      exact hw_mono.monotone (Fin.le_last i)
    · intro f hf
      have hreal : RealizesTbl rows n m T (f ∘ w) := by
        rw [RealizesTbl, ← hw_real]
        funext i j
        simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, dite_true, Function.comp]
        refine Prod.ext ?_ ?_
        · exact decide_eq_decide.mpr (hf.1.le_iff_le (hmem i) (hmem j))
        · funext r
          exact decide_eq_decide.mpr
            (hf.2 _ (hmem i) _ (hmem j) (r.val + 1) (by omega) (by omega))
      have hle := hmin (f ∘ w) hreal
      simpa [Function.comp, hw_last] using hle
  · rintro ⟨U, hHU, hUle, hUmin⟩
    have hne : U.Nonempty := ⟨H, hHU⟩
    have hcard : 0 < U.card := Finset.card_pos.mpr hne
    let m : ℕ := U.card - 1
    have hm : m + 1 = U.card := Nat.sub_add_cancel hcard
    let e : Fin (m + 1) ≃o U := (Fin.castOrderIso hm).trans (U.orderIsoOfFin rfl)
    let w : Fin (m + 1) → O := fun i => (e i).1
    have hw_mono : StrictMono w := fun i j hij => e.strictMono hij
    have hw_mem : ∀ i, w i ∈ U := fun i => (e i).2
    have hw_last : w (Fin.last m) = H := by
      apply le_antisymm (hUle _ (hw_mem _))
      obtain ⟨i, hi⟩ := e.surjective ⟨H, hHU⟩
      have hwi : w i = H := congrArg Subtype.val hi
      rw [← hwi]
      exact hw_mono.monotone (Fin.le_last i)
    let T : TblN n (m + 1) := tblN rows n (m + 1) (ext0 w)
    refine ⟨m, T, ⟨w, hw_mono, rfl, hw_last⟩, ?_⟩
    intro v hv
    let f : O → O := fun x =>
      if hx : x ∈ U then v (e.symm ⟨x, hx⟩) else x
    have hf_w : ∀ i, f (w i) = v i := by
      intro i
      simp only [f, dif_pos (hw_mem i)]
      have : (⟨w i, hw_mem i⟩ : U) = e i := Subtype.ext rfl
      rw [this, e.symm_apply_apply]
    have hv_eq : ∀ i j : Fin (m + 1),
        (v i ≤ v j ↔ w i ≤ w j) ∧
        ∀ r : Fin n, (rows (r.val + 1) (v i) (v j) ↔ rows (r.val + 1) (w i) (w j)) := by
      intro i j
      have hij := congrFun (congrFun hv i) j
      simp only [T, tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, dite_true, Prod.mk.injEq] at hij
      refine ⟨decide_eq_decide.mp hij.1, fun r => ?_⟩
      exact decide_eq_decide.mp (congrFun hij.2 r)
    have hf_iso : IsIsoOnN rows n U f := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
        obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
        have hwi : w i = x := congrArg Subtype.val hi
        have hwj : w j = y := congrArg Subtype.val hj
        rw [← hwi, ← hwj, hf_w i, hf_w j]
        rw [← not_le, (hv_eq j i).1, not_le]
        rwa [hwi, hwj]
      · intro x hx y hy k hk1 hkn
        obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
        obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
        have hwi : w i = x := congrArg Subtype.val hi
        have hwj : w j = y := congrArg Subtype.val hj
        rw [← hwi, ← hwj, hf_w i, hf_w j]
        let r : Fin n := ⟨k - 1, by omega⟩
        have hr : r.val + 1 = k := by simp [r]; omega
        simpa [hr] using (hv_eq i j).2 r
    calc
      H ≤ f H := hUmin f hf_iso
      _ = f (w (Fin.last m)) := by rw [hw_last]
      _ = v (Fin.last m) := hf_w _

/-- **Exact witness characterization of `HardWallConverseN n`:**
`HardWallConverseN n` holds iff every hard wall `< coreBoundN n` has a signed-top-minimal
witness with no strict-upgrade inversion. -/
theorem hardWallConverseN_iff_exists_noUpgrade_witness {n : ℕ} (hn : 1 ≤ n) :
    HardWallConverseN n ↔
      ∀ H : O, H < coreBoundN n → HardWall (canon (· ≤ n) false) H →
        ∃ (U : Finset O) (hne : U.Nonempty),
          SignedTopMinimal (canon (· ≤ n) false) n U H ∧
          NoStrictUpgradeInversion (canon (· ≤ n) false) n U hne := by
  have hR := presents_canon (· ≤ n) false
  have hP := posMinSet_eq_canonicalRange hn hR
  constructor
  · intro hconv H hHlt hHW
    have hHP : H ∈ PosMinSet (canon (· ≤ n) false) n := hP ▸ hconv H hHlt hHW
    obtain ⟨U, htop⟩ := topMinimal_of_posMin hHP
    have hne : U.Nonempty := ⟨H, htop.1⟩
    have hmax : U.max' hne = H :=
      le_antisymm (Finset.max'_le U hne H htop.2.1) (Finset.le_max' U H htop.1)
    refine ⟨U, hne, ⟨htop.1, htop.2.1, fun f hf => htop.2.2 f hf.toCoveringN⟩, ?_⟩
    intro f hf
    refine ⟨id, ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => Iff.rfl⟩, ?_⟩
    simpa [hmax] using htop.2.2 f hf
  · intro h H hHlt hHW
    obtain ⟨U, hne, hsmin, hno⟩ := h H hHlt hHW
    have hmax : U.max' hne = H :=
      le_antisymm (Finset.max'_le U hne H hsmin.2.1) (Finset.le_max' U H hsmin.1)
    have htop : TopMinimal (canon (· ≤ n) false) n U H := by
      refine ⟨hsmin.1, hsmin.2.1, fun f hf => ?_⟩
      obtain ⟨g, hg_iso, hg_le⟩ := hno f hf
      rw [hmax] at hg_le
      exact (hsmin.2.2 g hg_iso).trans hg_le
    exact hP ▸ posMin_of_topMinimal htop

end TopMinimalCoveringHierarchy

/-! ### 3. Universal Edge-Maximal Covering-Rigidity (`CoveringRigidN`, `CoveringRigidBelowN`) -/

section CoveringRigidity

variable {rows : Rows} {n : ℕ}

/-- A finite set `U` is `R_n`-covering-rigid if every `R_n`-covering of `U` is already an
`R_n`-isomorphism on `U` (no strict edge-upgrade exists). -/
def CoveringRigidN (rows : Rows) (n : ℕ) (U : Finset O) : Prop :=
  ∀ f : O → O, IsCoveringN rows n U f → IsIsoOnN rows n U f

/-- A finite set `U` is `R_n`-covering-rigid below `δ` if every `R_n`-covering of `U` landing
strictly below `δ` is already an `R_n`-isomorphism on `U`. -/
def CoveringRigidBelowN (rows : Rows) (n : ℕ) (δ : O) (U : Finset O) : Prop :=
  ∀ f : O → O, IsCoveringN rows n U f → (∀ u ∈ U, f u < δ) → IsIsoOnN rows n U f

/-- The finite set of positive `(x, y, k)` row-edges on `U` for `1 ≤ k ≤ n`. -/
noncomputable def edgeSet (rows : Rows) (n : ℕ) (U : Finset O) : Finset ((O × O) × ℕ) :=
  ((U ×ˢ U) ×ˢ Finset.Icc 1 n).filter (fun t => rows t.2 t.1.1 t.1.2)

/-- Number of positive `R_n`-edges on `U`. -/
noncomputable def edgeCount (rows : Rows) (n : ℕ) (U : Finset O) : ℕ :=
  (edgeSet rows n U).card

lemma edgeCount_le (rows : Rows) (n : ℕ) (U : Finset O) :
    edgeCount rows n U ≤ U.card * U.card * n := by
  unfold edgeCount edgeSet
  calc
    (((U ×ˢ U) ×ˢ Finset.Icc 1 n).filter (fun t => rows t.2 t.1.1 t.1.2)).card
      ≤ ((U ×ˢ U) ×ˢ Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = U.card * U.card * (Finset.Icc 1 n).card := by simp [Finset.card_product]
    _ = U.card * U.card * n := by simp

lemma edgeCount_le_of_covering {U : Finset O} {f : O → O} (hf : IsCoveringN rows n U f) :
    edgeCount rows n U ≤ edgeCount rows n (U.image f) := by
  let φ : (O × O) × ℕ → (O × O) × ℕ := fun t => ((f t.1.1, f t.1.2), t.2)
  have hsub : (edgeSet rows n U).image φ ⊆ edgeSet rows n (U.image f) := by
    intro t ht
    obtain ⟨⟨⟨x, y⟩, k⟩, hmem, rfl⟩ := Finset.mem_image.mp ht
    rw [edgeSet, Finset.mem_filter] at hmem ⊢
    obtain ⟨hprod, hrow⟩ := hmem
    simp only [Finset.mem_product, Finset.mem_Icc] at hprod ⊢
    exact ⟨⟨⟨Finset.mem_image_of_mem f hprod.1.1, Finset.mem_image_of_mem f hprod.1.2⟩, hprod.2⟩,
      hf.2 x hprod.1.1 y hprod.1.2 k hprod.2.1 hprod.2.2 hrow⟩
  have hinj : Set.InjOn φ (edgeSet rows n U : Set ((O × O) × ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, edgeSet, Finset.mem_filter] at ht₁ ht₂
    simp only [Finset.mem_product] at ht₁ ht₂
    simp only [φ, Prod.mk.injEq] at heq
    have hx := StrictMonoOn.injOn hf.1 ht₁.1.1.1 ht₂.1.1.1 heq.1.1
    have hy := StrictMonoOn.injOn hf.1 ht₁.1.1.2 ht₂.1.1.2 heq.1.2
    exact Prod.ext (Prod.ext hx hy) heq.2
  calc
    edgeCount rows n U = ((edgeSet rows n U).image φ).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ edgeCount rows n (U.image f) := Finset.card_le_card hsub

lemma edgeCount_lt_of_covering_not_iso {U : Finset O} {f : O → O}
    (hf : IsCoveringN rows n U f) (hnot : ¬ IsIsoOnN rows n U f) :
    edgeCount rows n U < edgeCount rows n (U.image f) := by
  let φ : (O × O) × ℕ → (O × O) × ℕ := fun t => ((f t.1.1, f t.1.2), t.2)
  have hsub : (edgeSet rows n U).image φ ⊆ edgeSet rows n (U.image f) := by
    intro t ht
    obtain ⟨⟨⟨x, y⟩, k⟩, hmem, rfl⟩ := Finset.mem_image.mp ht
    rw [edgeSet, Finset.mem_filter] at hmem ⊢
    obtain ⟨hprod, hrow⟩ := hmem
    simp only [Finset.mem_product, Finset.mem_Icc] at hprod ⊢
    exact ⟨⟨⟨Finset.mem_image_of_mem f hprod.1.1, Finset.mem_image_of_mem f hprod.1.2⟩, hprod.2⟩,
      hf.2 x hprod.1.1 y hprod.1.2 k hprod.2.1 hprod.2.2 hrow⟩
  have hinj : Set.InjOn φ (edgeSet rows n U : Set ((O × O) × ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, edgeSet, Finset.mem_filter] at ht₁ ht₂
    simp only [Finset.mem_product] at ht₁ ht₂
    simp only [φ, Prod.mk.injEq] at heq
    have hx := StrictMonoOn.injOn hf.1 ht₁.1.1.1 ht₂.1.1.1 heq.1.1
    have hy := StrictMonoOn.injOn hf.1 ht₁.1.1.2 ht₂.1.1.2 heq.1.2
    exact Prod.ext (Prod.ext hx hy) heq.2
  have hex : ∃ x ∈ U, ∃ y ∈ U, ∃ k, 1 ≤ k ∧ k ≤ n ∧ rows k (f x) (f y) ∧ ¬ rows k x y := by
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨hf.1, fun x hx y hy k hk1 hkn => ⟨?_, hf.2 x hx y hy k hk1 hkn⟩⟩
    intro hr
    exact hall x hx y hy k hk1 hkn hr
  obtain ⟨x, hx, y, hy, k, hk1, hkn, hr_img, hnr⟩ := hex
  have hmem_big : ((f x, f y), k) ∈ edgeSet rows n (U.image f) := by
    rw [edgeSet, Finset.mem_filter]
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨Finset.mem_image_of_mem f hx, Finset.mem_image_of_mem f hy⟩, ⟨hk1, hkn⟩⟩, hr_img⟩
  have hnot_mem_img : ((f x, f y), k) ∉ (edgeSet rows n U).image φ := by
    intro hmem
    obtain ⟨⟨⟨x', y'⟩, k'⟩, ht', heq⟩ := Finset.mem_image.mp hmem
    rw [edgeSet, Finset.mem_filter] at ht'
    simp only [Finset.mem_product] at ht'
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨⟨hx_eq, hy_eq⟩, hk_eq⟩
    have hx' : x' = x := StrictMonoOn.injOn hf.1 ht'.1.1.1 hx hx_eq
    have hy' : y' = y := StrictMonoOn.injOn hf.1 ht'.1.1.2 hy hy_eq
    subst hx'; subst hy'; subst hk_eq
    exact hnr ht'.2
  have hssub : (edgeSet rows n U).image φ ⊂ edgeSet rows n (U.image f) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnot_mem_img (heq ▸ hmem_big)⟩
  calc
    edgeCount rows n U = ((edgeSet rows n U).image φ).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ < edgeCount rows n (U.image f) := Finset.card_lt_card hssub

lemma coveringRigidN_of_iso {U : Finset O} {f : O → O}
    (hf : IsIsoOnN rows n U f) (hrig : CoveringRigidN rows n U) :
    CoveringRigidN rows n (U.image f) := by
  intro g hg
  have hcomp_cov : IsCoveringN rows n U (g ∘ f) := covering_comp hf.toCoveringN hg
  have hcomp_iso : IsIsoOnN rows n U (g ∘ f) := hrig (g ∘ f) hcomp_cov
  refine ⟨hg.1, fun a ha b hb k hk1 hkn => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  exact (hcomp_iso.2 x hx y hy k hk1 hkn).trans (hf.2 x hx y hy k hk1 hkn).symm

lemma coveringRigidBelowN_of_iso {δ : O} {U : Finset O} {f : O → O}
    (hf : IsIsoOnN rows n U f) (hrig : CoveringRigidBelowN rows n δ U) :
    CoveringRigidBelowN rows n δ (U.image f) := by
  intro g hg hglt
  have hcomp_cov : IsCoveringN rows n U (g ∘ f) := covering_comp hf.toCoveringN hg
  have hcomp_lt : ∀ x ∈ U, (g ∘ f) x < δ := fun x hx =>
    hglt (f x) (Finset.mem_image_of_mem f hx)
  have hcomp_iso : IsIsoOnN rows n U (g ∘ f) := hrig (g ∘ f) hcomp_cov hcomp_lt
  refine ⟨hg.1, fun a ha b hb k hk1 hkn => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  exact (hcomp_iso.2 x hx y hy k hk1 hkn).trans (hf.2 x hx y hy k hk1 hkn).symm

/-- **Universal edge-maximal covering-rigidity.**
Every finite set `S` admits an `R_n`-covering `f` whose image `S.image f` is `CoveringRigidN`. -/
theorem exists_coveringRigid_image (rows : Rows) (n : ℕ) (S : Finset O) :
    ∃ f : O → O, IsCoveringN rows n S f ∧ CoveringRigidN rows n (S.image f) := by
  let M := S.card * S.card * n
  let D : Set ℕ := { d | ∃ f : O → O, IsCoveringN rows n S f ∧
      edgeCount rows n (S.image f) + d = M }
  have hD : D.Nonempty := by
    refine ⟨M - edgeCount rows n S, id, isCoveringN_id S, ?_⟩
    simp only [Finset.image_id]
    exact Nat.add_sub_of_le (edgeCount_le rows n S)
  obtain ⟨f, hf_cov, hf_eq⟩ := WellFounded.min_mem wellFounded_lt D hD
  refine ⟨f, hf_cov, fun g hg => ?_⟩
  by_contra hnot_iso
  have hlt : edgeCount rows n (S.image f) < edgeCount rows n ((S.image f).image g) :=
    edgeCount_lt_of_covering_not_iso hg hnot_iso
  have hcomp_cov : IsCoveringN rows n S (g ∘ f) := covering_comp hf_cov hg
  have himg : S.image (g ∘ f) = (S.image f).image g := by
    ext z; simp [Finset.mem_image]
  have hcard_eq : (S.image (g ∘ f)).card = S.card :=
    Finset.card_image_of_injOn (StrictMonoOn.injOn hcomp_cov.1)
  have hle_M : edgeCount rows n (S.image (g ∘ f)) ≤ M := by
    simpa [M, hcard_eq] using edgeCount_le rows n (S.image (g ∘ f))
  have hlt' : edgeCount rows n (S.image f) < edgeCount rows n (S.image (g ∘ f)) := by
    rwa [himg]
  let d' := M - edgeCount rows n (S.image (g ∘ f))
  have hd'_mem : d' ∈ D := ⟨g ∘ f, hcomp_cov, Nat.add_sub_of_le hle_M⟩
  have hd'_lt : d' < WellFounded.min wellFounded_lt D hD := by omega
  exact WellFounded.not_lt_min wellFounded_lt D hd'_mem hd'_lt

/-- **Simultaneous `TopMinimal` + `CoveringRigidN` image.**
Every nonempty finite set `S` admits an `R_n`-covering `f` whose image `U₀ = S.image f` is
both `CoveringRigidN` and `TopMinimal` (so `f (S.max' hne) ∈ PosMinSet rows n`). -/
theorem exists_topMinimal_coveringRigid_image (rows : Rows) (n : ℕ)
    (S : Finset O) (hne : S.Nonempty) :
    ∃ f : O → O, IsCoveringN rows n S f ∧
      CoveringRigidN rows n (S.image f) ∧
      TopMinimal rows n (S.image f) (f (S.max' hne)) := by
  obtain ⟨f₁, hf₁_cov, hf₁_rig⟩ := exists_coveringRigid_image rows n S
  let U₁ := S.image f₁
  have hne₁ : U₁.Nonempty := hne.image f₁
  have hmax₁ : U₁.max' hne₁ = f₁ (S.max' hne) := by
    apply le_antisymm
    · refine Finset.max'_le U₁ hne₁ _ fun z hz => ?_
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact StrictMonoOn.monotoneOn hf₁_cov.1 hs (Finset.max'_mem S hne) (Finset.le_max' S s hs)
    · exact Finset.le_max' U₁ _ (Finset.mem_image_of_mem f₁ (Finset.max'_mem S hne))
  obtain ⟨f₂, hf₂_min⟩ := exists_isTopMinCov rows n U₁ hne₁
  have hf₂_iso : IsIsoOnN rows n U₁ f₂ := hf₁_rig f₂ hf₂_min.1
  have himg : S.image (f₂ ∘ f₁) = U₁.image f₂ := by
    ext z; simp [U₁, Finset.mem_image]
  refine ⟨f₂ ∘ f₁, covering_comp hf₁_cov hf₂_min.1, ?_, ?_⟩
  · rw [himg]
    exact coveringRigidN_of_iso hf₂_iso hf₁_rig
  · rw [himg]
    simpa [Function.comp, hmax₁] using topMinimal_image_of_isTopMinCov hf₂_min

/-- **Below-`δ` simultaneous `TopMinimal` + `CoveringRigidBelowN` image.**
Whenever a nonempty finite set `S` admits some covering strictly below `δ`, it admits a
covering `f₀` whose image `U₀ = S.image f₀` lies strictly below `δ` and is simultaneously
`TopMinimal` (`f₀ (S.max' hne) ∈ PosMinSet rows n`) and `CoveringRigidBelowN rows n δ U₀`. -/
theorem exists_topMinimal_coveringRigidBelow_image (rows : Rows) (n : ℕ) {δ : O}
    (S : Finset O) (hne : S.Nonempty)
    (hbelow : ∃ f : O → O, IsCoveringN rows n S f ∧ ∀ s ∈ S, f s < δ) :
    ∃ f₀ : O → O, IsCoveringN rows n S f₀ ∧
      (∀ s ∈ S, f₀ s < δ) ∧
      CoveringRigidBelowN rows n δ (S.image f₀) ∧
      TopMinimal rows n (S.image f₀) (f₀ (S.max' hne)) := by
  let M := S.card * S.card * n
  let D : Set ℕ := { d | ∃ f : O → O, IsCoveringN rows n S f ∧ (∀ s ∈ S, f s < δ) ∧
      edgeCount rows n (S.image f) + d = M }
  have hD : D.Nonempty := by
    obtain ⟨f, hf_cov, hf_lt⟩ := hbelow
    have hcard_eq : (S.image f).card = S.card :=
      Finset.card_image_of_injOn (StrictMonoOn.injOn hf_cov.1)
    have hle_M : edgeCount rows n (S.image f) ≤ M := by
      simpa [M, hcard_eq] using edgeCount_le rows n (S.image f)
    exact ⟨M - edgeCount rows n (S.image f), f, hf_cov, hf_lt, Nat.add_sub_of_le hle_M⟩
  obtain ⟨f₁, hf₁_cov, hf₁_lt, hf₁_eq⟩ := WellFounded.min_mem wellFounded_lt D hD
  let U₁ := S.image f₁
  have hU1_eq : edgeCount rows n U₁ + WellFounded.min wellFounded_lt D hD = M := hf₁_eq
  have hrig₁ : CoveringRigidBelowN rows n δ U₁ := by
    intro g hg hglt
    by_contra hnot_iso
    have hlt : edgeCount rows n U₁ < edgeCount rows n (U₁.image g) :=
      edgeCount_lt_of_covering_not_iso hg hnot_iso
    have hcomp_cov : IsCoveringN rows n S (g ∘ f₁) := covering_comp hf₁_cov hg
    have hcomp_lt : ∀ s ∈ S, (g ∘ f₁) s < δ := fun s hs =>
      hglt (f₁ s) (Finset.mem_image_of_mem f₁ hs)
    have himg : S.image (g ∘ f₁) = U₁.image g := by
      ext z; simp [U₁, Finset.mem_image]
    have hcard_eq : (S.image (g ∘ f₁)).card = S.card :=
      Finset.card_image_of_injOn (StrictMonoOn.injOn hcomp_cov.1)
    have hle_M : edgeCount rows n (S.image (g ∘ f₁)) ≤ M := by
      simpa [M, hcard_eq] using edgeCount_le rows n (S.image (g ∘ f₁))
    have hlt' : edgeCount rows n U₁ < edgeCount rows n (S.image (g ∘ f₁)) := by
      rwa [himg]
    let d' := M - edgeCount rows n (S.image (g ∘ f₁))
    have hd'_mem : d' ∈ D := ⟨g ∘ f₁, hcomp_cov, hcomp_lt, Nat.add_sub_of_le hle_M⟩
    have hd'_lt : d' < WellFounded.min wellFounded_lt D hD := by omega
    exact WellFounded.not_lt_min wellFounded_lt D hd'_mem hd'_lt
  have hne₁ : U₁.Nonempty := hne.image f₁
  have hmax₁ : U₁.max' hne₁ = f₁ (S.max' hne) := by
    apply le_antisymm
    · refine Finset.max'_le U₁ hne₁ _ fun z hz => ?_
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact StrictMonoOn.monotoneOn hf₁_cov.1 hs (Finset.max'_mem S hne) (Finset.le_max' S s hs)
    · exact Finset.le_max' U₁ _ (Finset.mem_image_of_mem f₁ (Finset.max'_mem S hne))
  obtain ⟨f₂, hf₂_min⟩ := exists_isTopMinCov rows n U₁ hne₁
  have hf₂_top_le : f₂ (U₁.max' hne₁) ≤ U₁.max' hne₁ :=
    hf₂_min.2 id (isCoveringN_id U₁)
  have hf₂_lt : ∀ u ∈ U₁, f₂ u < δ := by
    intro u hu
    have hle : f₂ u ≤ f₂ (U₁.max' hne₁) :=
      StrictMonoOn.monotoneOn hf₂_min.1.1 hu (Finset.max'_mem U₁ hne₁) (Finset.le_max' U₁ u hu)
    have hmax_lt : U₁.max' hne₁ < δ := by
      rw [hmax₁]
      exact hf₁_lt (S.max' hne) (Finset.max'_mem S hne)
    exact (hle.trans hf₂_top_le).trans_lt hmax_lt
  have hf₂_iso : IsIsoOnN rows n U₁ f₂ := hrig₁ f₂ hf₂_min.1 hf₂_lt
  have himg : S.image (f₂ ∘ f₁) = U₁.image f₂ := by
    ext z; simp [U₁, Finset.mem_image]
  refine ⟨f₂ ∘ f₁, covering_comp hf₁_cov hf₂_min.1,
    fun s hs => hf₂_lt (f₁ s) (Finset.mem_image_of_mem f₁ hs), ?_, ?_⟩
  · rw [himg]
    exact coveringRigidBelowN_of_iso hf₂_iso hrig₁
  · rw [himg]
    simpa [Function.comp, hmax₁] using topMinimal_image_of_isTopMinCov hf₂_min

/-- Any covering-rigid `SignedTopMinimal` witness of `H` is already `TopMinimal`, hence
forces `H ∈ PosMinSet rows n`. -/
theorem signedTopMinimal_and_coveringRigid_mem_posMinSet {U : Finset O} {H : O}
    (hs : SignedTopMinimal rows n U H) (hrig : CoveringRigidN rows n U) :
    H ∈ PosMinSet rows n :=
  posMin_of_topMinimal ⟨hs.1, hs.2.1, fun f hf => hs.2.2 f (hrig f hf)⟩

/-- **Sharp covering-rigidity obstruction at a least non-positive hard wall `H₀`.**
Every `SignedTopMinimal` witness `Y` of `H₀`:
1. fails `CoveringRigidN rows n Y` (in fact fails `CoveringRigidBelowN rows n δ Y` where
   `δ := prevWallSup rows H₀`),
2. admits a strict-upgrade covering `f₀` (`¬ IsIsoOnN rows n Y f₀`) landing strictly below `δ`
   whose image `Y.image f₀` is simultaneously `TopMinimal` (`f₀ H₀ ∈ PosMinSet rows n`) and
   `CoveringRigidBelowN rows n δ (Y.image f₀)`, and
3. admits strict-upgrade coverings with tops in `PosMinSet rows n ∩ (β, δ)` for every `β < δ`. -/
theorem leastNonPosWall_witness_obstruction
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : SignedTopMinimal rows n Y H₀) :
    let δ := prevWallSup rows H₀
    ¬ CoveringRigidBelowN rows n δ Y ∧
    (∃ f₀ : O → O, IsCoveringN rows n Y f₀ ∧ ¬ IsIsoOnN rows n Y f₀ ∧
      (∀ y ∈ Y, f₀ y < δ) ∧
      f₀ H₀ ∈ PosMinSet rows n ∧
      CoveringRigidBelowN rows n δ (Y.image f₀) ∧
      TopMinimal rows n (Y.image f₀) (f₀ H₀)) ∧
    (∀ β < δ, ∃ f : O → O, IsCoveringN rows n Y f ∧ ¬ IsIsoOnN rows n Y f ∧
      β < f H₀ ∧ f H₀ < δ ∧ f H₀ ∈ PosMinSet rows n) := by
  intro δ
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin
  have hδlt : δ < H₀ := leastNonPosWall_sup_lt hR hn hmin
  have hprinc : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hn hmin
  have hδ0 : 0 < δ := hlim.1
  have hcofP : ∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ := by
    intro β hβ
    obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
    exact ⟨W, hmin.2.2 W (hWδ.trans hδlt) hWW, hβW, hWδ⟩
  have hnoP : ∀ W ∈ PosMinSet rows n, δ ≤ W → ¬ W < H₀ + 1 := by
    intro W hWP hδW hWlt
    have hWle : W ≤ H₀ := Order.lt_add_one_iff.mp hWlt
    rcases lt_or_eq_of_le hWle with hWltH₀ | rfl
    · exact leastNonPosWall_no_hardWall_between hR hn hmin hδW hWltH₀
        (posMin_hardWall hR hn hWP)
    · exact hmin.2.1 hWP
  have hcr : CoverReflects rows n δ (H₀ + 1) :=
    coverReflects_of_cofinal_posMin hR hn hδ0 hcofP (fun W hWP hWlt => by
      by_contra hge
      exact hnoP W hWP (le_of_not_gt hge) hWlt)
  let X := Y.filter (fun z => z < δ)
  let Z := Y.filter (fun z => δ ≤ z)
  have hX : ∀ x ∈ X, x < δ := fun x hx => (Finset.mem_filter.mp hx).2
  have hZ : ∀ z ∈ Z, δ ≤ z ∧ z < H₀ + 1 := fun z hz =>
    ⟨(Finset.mem_filter.mp hz).2, Order.lt_add_one_iff.mpr (hY.2.1 z (Finset.mem_filter.mp hz).1)⟩
  have hXZ : X ∪ Z = Y := by
    ext z
    simp only [Finset.mem_union, X, Z, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hz
      rcases lt_or_ge z δ with hlt | hge
      · exact Or.inl ⟨hz, hlt⟩
      · exact Or.inr ⟨hz, hge⟩
  obtain ⟨fc, hfc_cov, hfc_fix, hfc_lt⟩ := hcr X Z hX hZ
  rw [hXZ] at hfc_cov
  have hfc_all_lt : ∀ y ∈ Y, fc y < δ := by
    intro y hy
    rcases lt_or_ge y δ with hlt | hge
    · have hyX : y ∈ X := Finset.mem_filter.mpr ⟨hy, hlt⟩
      simpa [hfc_fix y hyX] using hlt
    · have hyZ : y ∈ Z := Finset.mem_filter.mpr ⟨hy, hge⟩
      exact hfc_lt y hyZ
  have hne : Y.Nonempty := ⟨H₀, hY.1⟩
  have hmax : Y.max' hne = H₀ :=
    le_antisymm (Finset.max'_le Y hne H₀ hY.2.1) (Finset.le_max' Y H₀ hY.1)
  obtain ⟨f₀, hf₀_cov, hf₀_lt, hf₀_rig, hf₀_top⟩ :=
    exists_topMinimal_coveringRigidBelow_image rows n Y hne ⟨fc, hfc_cov, hfc_all_lt⟩
  rw [hmax] at hf₀_top
  have hf₀_not_iso : ¬ IsIsoOnN rows n Y f₀ := fun hiso =>
    (hf₀_lt H₀ hY.1).not_ge (hδlt.le.trans (hY.2.2 f₀ hiso))
  have hf₀_pos : f₀ H₀ ∈ PosMinSet rows n := posMin_of_topMinimal hf₀_top
  refine ⟨fun hrig => hf₀_not_iso (hrig f₀ hf₀_cov hf₀_lt),
    ⟨f₀, hf₀_cov, hf₀_not_iso, hf₀_lt, hf₀_pos, hf₀_rig, hf₀_top⟩, ?_⟩
  intro β hβ
  obtain ⟨W, hWP, hβW, hWδ⟩ := hcofP β hβ
  have hWW : HardWall rows W := posMin_hardWall hR hn hWP
  let g : O → O := fun y => W + f₀ y
  have hg_cov : IsCoveringN rows n Y g := by
    refine ⟨fun x hx y hy hxy => (add_lt_add_iff_left W).mpr (hf₀_cov.1 x hx y hy hxy), ?_⟩
    intro x hx y hy k hk1 hkn hr
    have hxy : x ≤ y := Proofs.N61.presented_row_le hR hkn hr
    have hfxy : f₀ x ≤ f₀ y := StrictMonoOn.monotoneOn hf₀_cov.1 hx hy hxy
    exact (shift_iff_N hR hn hWW (f₀ y) (f₀ x) hfxy k hk1 hkn).mpr
      (hf₀_cov.2 x hx y hy k hk1 hkn hr)
  have hg_top_lt : g H₀ < δ := hprinc hWδ (hf₀_lt H₀ hY.1)
  have hg_not_iso : ¬ IsIsoOnN rows n Y g := fun hiso =>
    hg_top_lt.not_ge (hδlt.le.trans (hY.2.2 g hiso))
  have hg_top_pos : g H₀ ∈ PosMinSet rows n := posMinSet_add_of_mem hR hn hWP hf₀_pos
  exact ⟨g, hg_cov, hg_not_iso, hβW.trans_le le_self_add, hg_top_lt, hg_top_pos⟩

end CoveringRigidity

end LogicUnity.CrossRepo.Walls3LocalizedIsoReflection

#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.rows1_iff_isoReflects
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.isoReflects_iff_localIsoReflects_of_principal_limit
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.rows1_iff_localIsoReflects_of_principal_limit
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.hardWallConverseN_iff_localIsoReflectsAtLimitsN
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.coverRowOneN_iff_localIsoReflectsAtLimitsN
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.walls3_iff_localIsoReflectsAtLimits_three
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.hasIsoTopMinCov_iff_noStrictUpgradeInversion
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.everyFinsetHasIsoCopyN_implies_topCovEqTopIsoN
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.topCovEqTopIsoN_implies_localTopCovIsIsoAtLimitsN
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.localTopCovIsIsoAtLimitsN_implies_hardWallConverseN
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.topCovEqTopIsoN_two
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.signedMin_iff_signedTopMinimal
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.hardWallConverseN_iff_exists_noUpgrade_witness
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.exists_coveringRigid_image
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.exists_topMinimal_coveringRigid_image
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.exists_topMinimal_coveringRigidBelow_image
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.signedTopMinimal_and_coveringRigid_mem_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3LocalizedIsoReflection.leastNonPosWall_witness_obstruction
