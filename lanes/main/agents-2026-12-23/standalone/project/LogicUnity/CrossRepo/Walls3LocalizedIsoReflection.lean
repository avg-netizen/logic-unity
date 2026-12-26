-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3LocalizedIsoReflection; 289 of 1201 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal

/-! (Text of the whole file in the library; not everything it names is kept here.)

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

open LogicUnity.CrossRepo.Walls3IsominimalCore

open LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal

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

end BoundedSignedReflection

end LogicUnity.CrossRepo.Walls3LocalizedIsoReflection
