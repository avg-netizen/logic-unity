import LogicUnity.CrossRepo.Walls3OpusCoveringReflection
import LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal
import LogicUnity.CrossRepo.Walls3MaxIsoCoreLift
import LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy
import R1Calculator.Correctness

/-!
# Walls3PointwiseLeastIso: Localized Pointwise-Least Covering = Isomorphism Bridge & Upgrade Obstruction for `WALLS3`

Target: `ROADMAP.md` Queue #3 (`WALLS3`: `HardWallConverseN 3`, components 1, 3, 6, 9),
directly addressing the handoff of `Walls3OpusCoveringReflection` (`A-R1602`).

Main results (all sorry-free, zero `native_decide`, standard axioms only, standalone against repo HEAD):

1. **Pointwise-Least Coverings & `IsominimalN` Isomorphic Copies (Section 1, all `n ≥ 1`):**
   - `IsPointwiseLeastCov`, `HasPointwiseLeastCov`, `HasIsoPointwiseLeastCov`.
   - `isPointwiseLeastCov_unique`, `isPointwiseLeastCov_le_id`.
   - `isPointwiseLeastCov_image_isominimalN`: **unconditionally** (without assuming `IsIsoOnN`),
     the image `U.image f` of any pointwise-least covering `f` of `U` is `n`-isominimal; hence
     every `f x ∈ IsoCoreN rows n` and `f (U.max' hU) ∈ MaxIsoCoreN rows n`.
   - `hasIsoPointwiseLeastCov_iff_exists_isoMinCopy`: `HasIsoPointwiseLeastCov rows n U` iff `U`
     admits an `n`-isominimal `R_n`-isomorphic copy.
   - `pointwiseLeastCov_lt_of_exists_covering_lt`: if `U` admits any covering below `δ`, its
     pointwise-least covering lands strictly below `δ`.
   - `hasIsoPointwiseLeastCov_two`: unconditional verification at `n = 2` for every finite `U`.

2. **Localized Pointwise-Least Covering = Isomorphism Bridge to `HardWallConverseN n` (Section 2):**
   - `PointwiseLeastCovIsIsoOn rows n δ b`: every finite `Y ⊆ [δ, b)` satisfies
     `HasIsoPointwiseLeastCov rows n Y` (purely on `[δ, b)`, with no parameters below `δ`).
   - `rowOne_of_coverReflects_and_pointwiseLeast`: at any additively principal limit `δ` of hard
     walls (`Ordinal.IsPrincipal (· + ·) δ` and cofinal hard walls below `δ`) and any `b ≥ δ`,
     `CoverReflects rows n δ b` plus `PointwiseLeastCovIsIsoOn rows n δ b` implies `rows 1 δ b`
     (combining `shift_iff_N` at a hard wall `W + 1 < δ` above `X` with additive principality).
   - `hardWallConverseN_of_pointwiseLeastCovIsIsoAtPrincipalLimitsN` &
     `walls3_of_pointwiseLeastCovIsIsoAtPrincipalLimits_three`: localized sufficient condition for
     `HardWallConverseN n` (and `HardWallConverseN 3`), unconditionally verified at `n = 2`.
   - `leastNonPosWall_pointwiseLeast_obstruction` &
     `leastNonPosWall_signedMin_pointwiseLeast_obstruction`: at `IsLeastNonPosWall rows n H₀`
     (`δ := prevWallSup rows H₀`), every finite `Y ⊆ [δ, H₀]` admitting no `R_n`-isomorphism into
     `Iio δ` — in particular every `IsSignedMinOf rows n m T H₀` witness `w` with `δ ≤ w 0`
     (including every `IsMinCardSignedMinOf` witness) — satisfies `¬ HasIsoPointwiseLeastCov rows n Y`,
     and any pointwise-least covering `f` of `Y` maps `Y` strictly below `δ` while failing to be an
     `R_n`-isomorphism.

3. **`k`-Level Upgrade Stratification & `R_3` `MinCardSignedMin` Covering-Upgrade Anatomy (Section 3):**
   - `UpgradesRowK rows k U f` and `not_isIsoOnN_iff_exists_upgradesRowK`.
   - `succ_top_covering_no_higher_upgrade`: if `β + 1 ∈ U` and `f (β + 1)` is a successor ordinal,
     no `2 ≤ k ≤ n` edge into `β + 1` is upgraded by `f`.
   - `minCardSignedMin_three_covering_upgrade_anatomy`: at `IsLeastNonPosWall R 3 H₀`
     (`δ := prevWallSup R H₀`), for any `IsMinCardSignedMinOf R 3 m T H₀` witness `w` and
     `Y := Finset.univ.image w`: `¬ HasIsoPointwiseLeastCov R 3 Y`, `Y` admits coverings strictly
     below `δ`, every such covering upgrades at least one `R 1`-, `R 2`-, or `R 3`-edge, never
     upgrades an `R 1`-edge out of `w 0`, and when `H₀` and `f H₀` are successors, never upgrades
     an `R 2`- or `R 3`-edge into `H₀`.

4. **`R1Calculator` `< ε₀` Verification (`by decide`, Section 4).**
-/

namespace LogicUnity.CrossRepo.Walls3PointwiseLeastIso

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3MaxIsoCoreLift
open LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal
open LogicUnity.CrossRepo.Walls3OpusCoveringReflection
open LogicUnity.CrossRepo.Walls3MinCardAnatomy
open LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination
open LogicUnity.CrossRepo.Walls3SignedMinTopAnatomy
open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma rows_le_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_down_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows)
    {k j : ℕ} (hkl : k ≤ level) (hjk : j ≤ k) {a b : O}
    (h : rows k a b) : rows j a b :=
  Proofs.N61.presented_row_down hR (hjk.trans hkl) hkl hjk h

private lemma hardWall_not_rows_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (_hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := fun h =>
  hH u hu y hy (rows_down_pres hR hkl hk1 h)

/-! ### 1. Pointwise-Least Coverings & `IsominimalN` Isomorphic Copies -/

section PointwiseLeast

variable {rows : Rows} {n : ℕ}

/-- `f` is a pointwise-least `R_n`-covering of the finite set `U`. -/
def IsPointwiseLeastCov (rows : Rows) (n : ℕ) (U : Finset O) (f : O → O) : Prop :=
  IsCoveringN rows n U f ∧ ∀ g : O → O, IsCoveringN rows n U g → ∀ x ∈ U, f x ≤ g x

/-- `U` admits a pointwise-least `R_n`-covering. -/
def HasPointwiseLeastCov (rows : Rows) (n : ℕ) (U : Finset O) : Prop :=
  ∃ f : O → O, IsPointwiseLeastCov rows n U f

/-- `U` admits a pointwise-least `R_n`-covering that is an `R_n`-isomorphism on `U`. -/
def HasIsoPointwiseLeastCov (rows : Rows) (n : ℕ) (U : Finset O) : Prop :=
  ∃ f : O → O, IsPointwiseLeastCov rows n U f ∧ IsIsoOnN rows n U f

/-- Pointwise-least coverings are unique on `U`. -/
theorem isPointwiseLeastCov_unique {U : Finset O} {f g : O → O}
    (hf : IsPointwiseLeastCov rows n U f) (hg : IsPointwiseLeastCov rows n U g) :
    ∀ x ∈ U, f x = g x := fun x hx =>
  le_antisymm (hf.2 g hg.1 x hx) (hg.2 f hf.1 x hx)

/-- Every pointwise-least covering satisfies `f x ≤ x` on `U`. -/
theorem isPointwiseLeastCov_le_id {U : Finset O} {f : O → O}
    (hf : IsPointwiseLeastCov rows n U f) :
    ∀ x ∈ U, f x ≤ x :=
  hf.2 id ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ hr => hr⟩

/-- **Unconditional `IsominimalN` image theorem:**
For ANY pointwise-least covering `f` of `U` (without assuming `IsIsoOnN`), the image `U.image f`
is `n`-isominimal. -/
theorem isPointwiseLeastCov_image_isominimalN {U : Finset O} {f : O → O}
    (hf : IsPointwiseLeastCov rows n U f) :
    IsominimalN rows n (U.image f) := by
  intro g hg z hz
  rcases Finset.mem_image.mp hz with ⟨x, hxU, rfl⟩
  have hcomp : IsCoveringN rows n U (g ∘ f) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      exact hg.1 (f a) (Finset.mem_image_of_mem f ha) (f b) (Finset.mem_image_of_mem f hb)
        (hf.1.1 a ha b hb hab)
    · intro a ha b hb k hk1 hkn hr
      exact hg.2 (f a) (Finset.mem_image_of_mem f ha) (f b) (Finset.mem_image_of_mem f hb)
        k hk1 hkn (hf.1.2 a ha b hb k hk1 hkn hr)
  exact hf.2 (g ∘ f) hcomp x hxU

/-- Every value of a pointwise-least covering lies in `IsoCoreN rows n`. -/
theorem isPointwiseLeastCov_mem_isoCoreN {U : Finset O} {f : O → O}
    (hf : IsPointwiseLeastCov rows n U f) :
    ∀ x ∈ U, f x ∈ IsoCoreN rows n := fun _ hx =>
  ⟨U.image f, Finset.mem_image_of_mem f hx, isPointwiseLeastCov_image_isominimalN hf⟩

/-- For any nonempty `U`, the top image `f (U.max' hU)` of a pointwise-least covering lies in
`MaxIsoCoreN rows n`. -/
theorem isPointwiseLeastCov_max_mem_maxIsoCoreN {U : Finset O} (hU : U.Nonempty) {f : O → O}
    (hf : IsPointwiseLeastCov rows n U f) :
    f (U.max' hU) ∈ MaxIsoCoreN rows n := by
  have hImg_ne : (U.image f).Nonempty := hU.image f
  refine ⟨U.image f, hImg_ne, isPointwiseLeastCov_image_isominimalN hf, ?_⟩
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨x, hxU, rfl⟩
    have hle : x ≤ U.max' hU := Finset.le_max' U x hxU
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hf.1.1 x hxU (U.max' hU) (Finset.max'_mem U hU) hlt).le
  · exact Finset.le_max' (U.image f) (f (U.max' hU))
      (Finset.mem_image_of_mem f (Finset.max'_mem U hU))

/-- **Exact equivalence:** `U` has an isomorphic pointwise-least covering iff `U` admits an
`n`-isominimal `R_n`-isomorphic copy. -/
theorem hasIsoPointwiseLeastCov_iff_exists_isoMinCopy {U : Finset O} :
    HasIsoPointwiseLeastCov rows n U ↔
      ∃ e : O → O, IsIsoOnN rows n U e ∧ IsominimalN rows n (U.image e) := by
  constructor
  · rintro ⟨f, hpl, hiso⟩
    exact ⟨f, hiso, isPointwiseLeastCov_image_isominimalN hpl⟩
  · rintro ⟨e, he, hiso⟩
    exact ⟨e, isoCopy_is_pointwiseLeastCov he hiso, he⟩

/-- If `U` admits any `R_n`-covering strictly below `δ`, then its pointwise-least covering maps
all of `U` strictly below `δ`. -/
theorem pointwiseLeastCov_lt_of_exists_covering_lt {U : Finset O} {f : O → O} {δ : O}
    (hf : IsPointwiseLeastCov rows n U f)
    (hcov : ∃ g : O → O, IsCoveringN rows n U g ∧ ∀ x ∈ U, g x < δ) :
    ∀ x ∈ U, f x < δ := by
  obtain ⟨g, hg, hlt⟩ := hcov
  intro x hx
  exact (hf.2 g hg x hx).trans_lt (hlt x hx)

/-- Unconditional verification at `n = 2`: every finite `U : Finset O` has an isomorphic
pointwise-least `R_2`-covering. -/
theorem hasIsoPointwiseLeastCov_two (U : Finset O) :
    HasIsoPointwiseLeastCov (canon (· ≤ 2) false) 2 U :=
  hasIsoPointwiseLeastCov_iff_exists_isoMinCopy.mpr (everyFinsetHasIsoCopyN_two U)

end PointwiseLeast

/-! ### 2. Localized Pointwise-Least Covering = Isomorphism Bridge to `HardWallConverseN n` -/

section LocalizedBridge

variable {rows : Rows} {n : ℕ}

/-- Pure-`R_n` matrix evaluation helper for `presents (· ≤ n) false rows`. -/
private def evN (rows : Rows) (n : ℕ) (p : OriginalProblems.Patterns.Matrix) (u : ℕ → O) : Prop :=
  p.eval rows (· ≤ n) false u

private def push (m : ℕ) (x : Fin m → O) (v : ℕ → O) : ℕ → O :=
  fun i => if h : i < m then x ⟨i, h⟩ else v (i - m)

private def SameTypeN (rows : Rows) (n N : ℕ) (u w : ℕ → O) : Prop :=
  ∀ i < N, ∀ j < N,
    (u i ≤ u j ↔ w i ≤ w j) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j))

private lemma eval_congrN (hR : presents (· ≤ n) false rows) :
    ∀ (p : OriginalProblems.Patterns.Matrix) (N : ℕ) (u w : ℕ → O),
      p.inScope N → SameTypeN rows n N u w → (evN rows n p u ↔ evN rows n p w) := by
  intro p
  induction p with
  | eqn i j =>
    intro N u w hsc hS
    simp only [evN, OriginalProblems.Patterns.Matrix.eval]
    have h1 := (hS i hsc.1 j hsc.2).1
    have h2 := (hS j hsc.2 i hsc.1).1
    exact ⟨fun h => le_antisymm (h1.mp h.le) (h2.mp h.ge),
      fun h => le_antisymm (h1.mpr h.le) (h2.mpr h.ge)⟩
  | le i j =>
    intro N u w hsc hS
    simp only [evN, OriginalProblems.Patterns.Matrix.eval]
    exact (hS i hsc.1 j hsc.2).1
  | row k i j =>
    intro N u w hsc hS
    simp only [evN, OriginalProblems.Patterns.Matrix.eval]
    by_cases hk : k ≤ n
    · by_cases hk0 : k = 0
      · subst hk0
        have hu := hR.1 (u i) (u j)
        have hw := hR.1 (w i) (w j)
        simp only [hk, true_and, hu, hw]
        exact (hS i hsc.1 j hsc.2).1
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        simp only [hk, true_and]
        exact (hS i hsc.1 j hsc.2).2 k hk1 hk
    · simp [hk]
  | add _ _ _ =>
    intro _ _ _ _ _
    simp [evN, OriginalProblems.Patterns.Matrix.eval]
  | neg p ih =>
    intro N u w hsc hS
    simp only [evN, OriginalProblems.Patterns.Matrix.eval]
    exact not_congr (ih N u w hsc hS)
  | conj p q ihp ihq =>
    intro N u w hsc hS
    simp only [evN, OriginalProblems.Patterns.Matrix.eval]
    exact and_congr (ihp N u w hsc.1 hS) (ihq N u w hsc.2 hS)

/-- Localized pointwise-least covering = isomorphism property on `[δ, b)`:
every finite subset `Y ⊆ [δ, b)` admits an isomorphic pointwise-least `R_n`-covering.
Note that no parameters below `δ` appear in this hypothesis. -/
def PointwiseLeastCovIsIsoOn (rows : Rows) (n : ℕ) (δ b : O) : Prop :=
  ∀ Y : Finset O, (∀ y ∈ Y, δ ≤ y ∧ y < b) → HasIsoPointwiseLeastCov rows n Y

/-- Localized pointwise-least covering = isomorphism at additively principal limits of canonical
values below `coreBoundN n`. -/
def PointwiseLeastCovIsIsoAtPrincipalLimitsN (n : ℕ) : Prop :=
  ∀ δ b : O, 0 < δ → δ ≤ b → b ≤ coreBoundN n →
    Ordinal.IsPrincipal (· + ·) δ →
    (∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ) →
    PointwiseLeastCovIsIsoOn (canon (· ≤ n) false) n δ b

/-- **Key Bridge (`rowOne_of_coverReflects_and_pointwiseLeast`):**
At any additively principal limit `δ` of hard walls and any `b ≥ δ`, if `[δ, b)` reflects below
`δ` by coverings (`CoverReflects rows n δ b`) and every finite `Y ⊆ [δ, b)` has an isomorphic
pointwise-least covering (`PointwiseLeastCovIsIsoOn rows n δ b`), then `rows 1 δ b` holds. -/
theorem rowOne_of_coverReflects_and_pointwiseLeast
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ b : O} (hδ0 : 0 < δ) (hδb : δ ≤ b)
    (hprin : Ordinal.IsPrincipal (· + ·) δ)
    (hcof : ∀ β < δ, ∃ W : O, HardWall rows W ∧ β < W ∧ W < δ)
    (hcr : CoverReflects rows n δ b)
    (hpl : PointwiseLeastCovIsIsoOn rows n δ b) :
    rows 1 δ b := by
  have hδ_pos : 0 < δ := hδ0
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
      have hX_lt : ∀ a ∈ X, a < δ := fun a ha => (Finset.mem_filter.mp ha).2
      have hY_mem : ∀ y ∈ Y, δ ≤ y ∧ y < b := by
        intro y hy
        obtain ⟨hyS, hyδ⟩ := Finset.mem_filter.mp hy
        refine ⟨hyδ, ?_⟩
        rcases Finset.mem_union.mp hyS with hyV | hyX
        · rcases Finset.mem_image.mp hyV with ⟨j, hj, rfl⟩
          exact absurd (hv j (Finset.mem_range.mp hj)) (not_lt.mpr hyδ)
        · rcases Finset.mem_image.mp hyX with ⟨i, _, rfl⟩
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
      -- Pick a hard wall `W < δ` strictly above all of `X`, and set `W₁ := W + 1 < δ`.
      obtain ⟨β, hβ_lt, hX_le_β⟩ : ∃ β < δ, ∀ a ∈ X, a ≤ β := by
        by_cases hXne : X.Nonempty
        · exact ⟨X.max' hXne, hX_lt _ (Finset.max'_mem X hXne), fun a ha => Finset.le_max' X a ha⟩
        · exact ⟨0, hδ_pos, fun a ha => absurd ⟨a, ha⟩ hXne⟩
      obtain ⟨W, hWW, hβW, hWδ⟩ := hcof β hβ_lt
      have hW1W : HardWall rows (W + 1) := by
        have h1P : (1 : O) ∈ PosMinSet rows n := by
          simpa using add_one_mem_posMinSet hR hn (zero_mem_posMinSet hR hn)
        have h1W : HardWall rows 1 :=
          signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n h1P)
        exact (wall_add_iff_of_wall_N hR hn hWW 1).2 h1W
      obtain ⟨f, hf_pl, hf_iso⟩ := hpl Y hY_mem
      have hf_lt : ∀ y ∈ Y, f y < δ := by
        refine pointwiseLeastCov_lt_of_exists_covering_lt hf_pl ?_
        obtain ⟨g, hg_cov, _, hg_lt⟩ := hcr ∅ Y (by simp) hY_mem
        exact ⟨g, hg_cov.mono Finset.subset_union_right, hg_lt⟩
      have h1_lt_δ : (1 : O) < δ := by
        obtain ⟨W', _, h0W', hW'δ⟩ := hcof 0 hδ_pos
        have h1_le : (1 : O) ≤ W' := Order.one_le_iff_pos.mpr h0W'
        obtain ⟨W'', _, hW'W'', hW''δ⟩ := hcof W' hW'δ
        exact h1_le.trans_lt (hW'W''.trans hW''δ)
      have hW1_lt : W + 1 < δ := hprin hWδ h1_lt_δ
      let h : O → O := fun z => if z < δ then z else (W + 1) + f z
      have hh_lt : ∀ y ∈ Y, h y < δ := by
        intro y hy
        have hnot : ¬ y < δ := not_lt.mpr (hY_mem y hy).1
        simp only [h, hnot, ↓reduceIte]
        exact hprin hW1_lt (hf_lt y hy)
      have hh_iso : IsIsoOnN rows n (X ∪ Y) h := by
        refine ⟨?_, ?_⟩
        · intro a ha b' hb' hab
          rcases Finset.mem_union.mp ha with haX | haY <;>
          rcases Finset.mem_union.mp hb' with hbX | hbY
          · simp only [h, hX_lt a haX, hX_lt b' hbX, ↓reduceIte]; exact hab
          · have hnotb : ¬ b' < δ := not_lt.mpr (hY_mem b' hbY).1
            simp only [h, hX_lt a haX, hnotb, ↓reduceIte]
            exact ((hX_le_β a haX).trans_lt hβW).trans
              ((lt_add_one W).trans_le (le_self_add : W + 1 ≤ (W + 1) + f b'))
          · exact absurd ((hX_lt b' hbX).trans_le (hY_mem a haY).1) hab.not_gt
          · have hnota : ¬ a < δ := not_lt.mpr (hY_mem a haY).1
            have hnotb : ¬ b' < δ := not_lt.mpr (hY_mem b' hbY).1
            simp only [h, hnota, hnotb, ↓reduceIte]
            exact (add_lt_add_iff_left (W + 1)).2 (hf_iso.1 haY hbY hab)
        · intro a ha b' hb' k hk1 hkn
          rcases Finset.mem_union.mp ha with haX | haY <;>
          rcases Finset.mem_union.mp hb' with hbX | hbY
          · simp only [h, hX_lt a haX, hX_lt b' hbX, ↓reduceIte]
          · have hnotb : ¬ b' < δ := not_lt.mpr (hY_mem b' hbY).1
            simp only [h, hX_lt a haX, hnotb, ↓reduceIte]
            have haW : a ≤ W := (hX_le_β a haX).trans hβW.le
            have hW_lt_fb : W < (W + 1) + f b' :=
              (lt_add_one W).trans_le (le_self_add : W + 1 ≤ (W + 1) + f b')
            have hW_lt_b : W < b' := hWδ.trans_le (hY_mem b' hbY).1
            exact iff_of_false
              (hardWall_not_rows_pres hR hn hWW hk1 hkn haW hW_lt_fb)
              (hardWall_not_rows_pres hR hn hWW hk1 hkn haW hW_lt_b)
          · have hnota : ¬ a < δ := not_lt.mpr (hY_mem a haY).1
            simp only [h, hnota, hX_lt b' hbX, ↓reduceIte]
            have h1 : ¬ (W + 1) + f a ≤ b' := by
              have hlt : b' < (W + 1) + f a :=
                ((hX_le_β b' hbX).trans_lt hβW).trans
                  ((lt_add_one W).trans_le (le_self_add : W + 1 ≤ (W + 1) + f a))
              exact hlt.not_ge
            have h2 : ¬ a ≤ b' := ((hX_lt b' hbX).trans_le (hY_mem a haY).1).not_ge
            exact iff_of_false (fun hr => h1 (rows_le_pres hR hkn hr))
              (fun hr => h2 (rows_le_pres hR hkn hr))
          · have hnota : ¬ a < δ := not_lt.mpr (hY_mem a haY).1
            have hnotb : ¬ b' < δ := not_lt.mpr (hY_mem b' hbY).1
            simp only [h, hnota, hnotb, ↓reduceIte]
            rcases le_or_gt a b' with hab | hba
            · have hfab : f a ≤ f b' := by
                rcases hab.eq_or_lt with rfl | hlt
                · exact le_rfl
                · exact (hf_iso.1 haY hbY hlt).le
              exact (shift_iff_N hR hn hW1W _ _ hfab k hk1 hkn).trans
                (hf_iso.2 a haY b' hbY k hk1 hkn)
            · have h1 : ¬ (W + 1) + f a ≤ (W + 1) + f b' :=
                ((add_lt_add_iff_left (W + 1)).2 (hf_iso.1 hbY haY hba)).not_ge
              have h2 : ¬ a ≤ b' := hba.not_ge
              exact iff_of_false (fun hr => h1 (rows_le_pres hR hkn hr))
                (fun hr => h2 (rows_le_pres hR hkn hr))
      let x' : Fin m → O := fun i => h (x i)
      have hx'_lt : ∀ i, x' i < δ := by
        intro i
        have hmemS : x i ∈ S :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
        rcases lt_or_ge (x i) δ with hlt | hge
        · simp [x', h, hlt]
        · exact hh_lt (x i) (Finset.mem_filter.mpr ⟨hmemS, hge⟩)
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
      have hpush_eq : ∀ idx < m + p_n, push m x' v idx = h (push m x v idx) := by
        intro idx hidx
        by_cases hm : idx < m
        · simp [push, hm, x']
        · have hjn : idx - m < p_n := by omega
          simp only [push, hm, ↓reduceDIte, h, hv (idx - m) hjn, ↓reduceIte]
      have hSame : SameTypeN rows n (m + p_n) (push m x' v) (push m x v) := by
        intro i hi j hj
        rw [hpush_eq i hi, hpush_eq j hj]
        have hiU := hpush_mem i hi
        have hjU := hpush_mem j hj
        exact ⟨hh_iso.1.le_iff_le hiU hjU,
          fun k hk1 hkn => hh_iso.2 _ hiU _ hjU k hk1 hkn⟩
      have hp' : p.inScope (m + p_n) := by simpa using hp
      exact ⟨x', hx'_lt, fun he => hev ((eval_congrN hR p (m + p_n) _ _ hp' hSame).mp he)⟩
  | _ :: _ :: _ => simp at hlen

/-- **Localized Sufficient Condition for `HardWallConverseN n` (all `n ≥ 1`):**
If every additively principal limit `δ < coreBoundN n` of canonical values satisfies
`PointwiseLeastCovIsIsoOn (canon (· ≤ n) false) n δ b` for `b ≤ coreBoundN n`, then
`HardWallConverseN n` holds. -/
theorem hardWallConverseN_of_pointwiseLeastCovIsIsoAtPrincipalLimitsN (hn : 1 ≤ n)
    (hpl : PointwiseLeastCovIsIsoAtPrincipalLimitsN n) :
    HardWallConverseN n := by
  by_contra hnot
  have hR := presents_canon (· ≤ n) false
  have hP := posMinSet_eq_canonicalRange hn hR
  obtain ⟨H₀, hH₀_lt, hmin⟩ := exists_leastNonPosWall_of_not_hardWallConverseN hn hnot
  let δ : O := prevWallSup (canon (· ≤ n) false) H₀
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin
  have hδ_lt_H₀ : δ < H₀ := leastNonPosWall_sup_lt hR hn hmin
  have hprin : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hn hmin
  have hcof_pos : ∀ β < δ, ∃ W ∈ PosMinSet (canon (· ≤ n) false) n, β < W ∧ W < δ := by
    intro β hβ
    obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
    exact ⟨W, hmin.2.2 W (hWδ.trans hδ_lt_H₀) hWW, hβW, hWδ⟩
  have hcof_canon : ∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ := by
    intro β hβ
    obtain ⟨W, hWP, h1, h2⟩ := hcof_pos β hβ
    exact ⟨W, hP ▸ hWP, h1, h2⟩
  have hno_pos : ∀ W ∈ PosMinSet (canon (· ≤ n) false) n, W < H₀ + 1 → W < δ := by
    intro W hWP hWlt
    have hWle : W ≤ H₀ := Order.le_of_lt_add_one hWlt
    have hWltH₀ : W < H₀ := lt_of_le_of_ne hWle (fun hEq => hmin.2.1 (hEq ▸ hWP))
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hn hmin hge hWltH₀
      (signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet _ n hWP))
  have hcr : CoverReflects (canon (· ≤ n) false) n δ (H₀ + 1) :=
    coverReflects_of_cofinal_posMin hR hn hlim.1 hcof_pos hno_pos
  have hrow1 : canon (· ≤ n) false 1 δ (H₀ + 1) :=
    rowOne_of_coverReflects_and_pointwiseLeast hR hn hlim.1 (hδ_lt_H₀.le.trans le_self_add) hprin
      (fun β hβ => by
        obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
        exact ⟨W, hWW, hβW, hWδ⟩)
      hcr
      (hpl δ (H₀ + 1) hlim.1 (hδ_lt_H₀.le.trans le_self_add)
        (Order.add_one_le_of_lt hH₀_lt) hprin hcof_canon)
  exact hmin.1 δ hδ_lt_H₀.le (H₀ + 1) (lt_add_one H₀) hrow1

/-- **`WALLS3` specialization:** `PointwiseLeastCovIsIsoAtPrincipalLimitsN 3 → HardWallConverseN 3`. -/
theorem walls3_of_pointwiseLeastCovIsIsoAtPrincipalLimits_three
    (hpl : PointwiseLeastCovIsIsoAtPrincipalLimitsN 3) :
    HardWallConverseN 3 :=
  hardWallConverseN_of_pointwiseLeastCovIsIsoAtPrincipalLimitsN (by decide) hpl

/-- Unconditional verification at `n = 2`. -/
theorem pointwiseLeastCovIsIsoAtPrincipalLimitsN_two :
    PointwiseLeastCovIsIsoAtPrincipalLimitsN 2 :=
  fun _ _ _ _ _ _ _ Y _ => hasIsoPointwiseLeastCov_two Y

/-- **Existence of a pointwise-least obstruction at any least non-positive hard wall:**
At `IsLeastNonPosWall rows n H₀` (`δ := prevWallSup rows H₀`), there exists a finite `Y ⊆ [δ, H₀]`
that does NOT admit an isomorphic pointwise-least `R_n`-covering. -/
theorem leastNonPosWall_exists_not_hasIsoPointwiseLeastCov
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀) :
    ∃ Y : Finset O, (∀ y ∈ Y, prevWallSup rows H₀ ≤ y ∧ y ≤ H₀) ∧
      ¬ HasIsoPointwiseLeastCov rows n Y := by
  let δ : O := prevWallSup rows H₀
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin
  have hδ_lt_H₀ : δ < H₀ := leastNonPosWall_sup_lt hR hn hmin
  have hprin : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hn hmin
  have hcof_pos : ∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ := by
    intro β hβ
    obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
    exact ⟨W, hmin.2.2 W (hWδ.trans hδ_lt_H₀) hWW, hβW, hWδ⟩
  have hno_pos : ∀ W ∈ PosMinSet rows n, W < H₀ + 1 → W < δ := by
    intro W hWP hWlt
    have hWltH₀ : W < H₀ := lt_of_le_of_ne (Order.le_of_lt_add_one hWlt)
      (fun hEq => hmin.2.1 (hEq ▸ hWP))
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hn hmin hge hWltH₀
      (signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hWP))
  have hcr : CoverReflects rows n δ (H₀ + 1) :=
    coverReflects_of_cofinal_posMin hR hn hlim.1 hcof_pos hno_pos
  by_contra hall
  push Not at hall
  have hpl : PointwiseLeastCovIsIsoOn rows n δ (H₀ + 1) := fun Y hY =>
    hall Y (fun y hy => ⟨(hY y hy).1, Order.le_of_lt_add_one (hY y hy).2⟩)
  have hrow1 : rows 1 δ (H₀ + 1) :=
    rowOne_of_coverReflects_and_pointwiseLeast hR hn hlim.1 (hδ_lt_H₀.le.trans le_self_add) hprin
      (fun β hβ => by
        obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
        exact ⟨W, hWW, hβW, hWδ⟩)
      hcr hpl
  exact hmin.1 δ hδ_lt_H₀.le (H₀ + 1) (lt_add_one H₀) hrow1

/-- **Explicit Pointwise-Least Obstruction on Any Non-Iso-Reflectable `Y ⊆ [δ, H₀]`:**
At `IsLeastNonPosWall rows n H₀` (`δ := prevWallSup rows H₀`), for EVERY finite `Y ⊆ [δ, H₀]`
that admits no `R_n`-isomorphism into `Iio δ`:
1. `Y` admits a covering strictly below `δ`,
2. `¬ HasIsoPointwiseLeastCov rows n Y` (`Y` has no `n`-isominimal `R_n`-isomorphic copy anywhere
   in `Ordinal`),
3. Every pointwise-least covering `f` of `Y` maps `Y` strictly below `δ` and is NOT an
   `R_n`-isomorphism on `Y`. -/
theorem leastNonPosWall_pointwiseLeast_obstruction
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {Y : Finset O} (hY : ∀ y ∈ Y, prevWallSup rows H₀ ≤ y ∧ y ≤ H₀)
    (hno_iso : ¬ ∃ f : O → O, IsIsoOnN rows n Y f ∧ ∀ y ∈ Y, f y < prevWallSup rows H₀) :
    (∃ g : O → O, IsCoveringN rows n Y g ∧ ∀ y ∈ Y, g y < prevWallSup rows H₀) ∧
    ¬ HasIsoPointwiseLeastCov rows n Y ∧
    (∀ f : O → O, IsPointwiseLeastCov rows n Y f →
      (∀ y ∈ Y, f y < prevWallSup rows H₀) ∧ ¬ IsIsoOnN rows n Y f) := by
  let δ : O := prevWallSup rows H₀
  have hlim := leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin
  have hδ_lt_H₀ : δ < H₀ := leastNonPosWall_sup_lt hR hn hmin
  have hcof_pos : ∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ := by
    intro β hβ
    obtain ⟨W, hβW, hWδ, hWW⟩ := hlim.2 β hβ
    exact ⟨W, hmin.2.2 W (hWδ.trans hδ_lt_H₀) hWW, hβW, hWδ⟩
  have hno_pos : ∀ W ∈ PosMinSet rows n, W < H₀ + 1 → W < δ := by
    intro W hWP hWlt
    have hWltH₀ : W < H₀ := lt_of_le_of_ne (Order.le_of_lt_add_one hWlt)
      (fun hEq => hmin.2.1 (hEq ▸ hWP))
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hn hmin hge hWltH₀
      (signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hWP))
  have hcr : CoverReflects rows n δ (H₀ + 1) :=
    coverReflects_of_cofinal_posMin hR hn hlim.1 hcof_pos hno_pos
  have hcov : ∃ g : O → O, IsCoveringN rows n Y g ∧ ∀ y ∈ Y, g y < δ := by
    obtain ⟨g, hg_cov, _, hg_lt⟩ :=
      hcr ∅ Y (by simp) (fun y hy => ⟨(hY y hy).1, Order.lt_add_one_iff.mpr (hY y hy).2⟩)
    exact ⟨g, hg_cov.mono Finset.subset_union_right, hg_lt⟩
  have hpl_obs : ∀ f : O → O, IsPointwiseLeastCov rows n Y f →
      (∀ y ∈ Y, f y < δ) ∧ ¬ IsIsoOnN rows n Y f := by
    intro f hf
    have hlt := pointwiseLeastCov_lt_of_exists_covering_lt hf hcov
    exact ⟨hlt, fun hiso => hno_iso ⟨f, hiso, hlt⟩⟩
  refine ⟨hcov, ?_, hpl_obs⟩
  rintro ⟨f, hf_pl, hf_iso⟩
  exact (hpl_obs f hf_pl).2 hf_iso

/-- **Signed-Minimal Witness Obstruction:**
At `IsLeastNonPosWall rows n H₀` (`δ := prevWallSup rows H₀`), for EVERY signed minimal table
`(m, T, w)` witnessing `H₀` with `δ ≤ w 0` (in particular every `IsMinCardSignedMinOf` witness),
`Y := Finset.univ.image w` satisfies:
- `Y` admits a covering strictly below `δ`,
- `¬ HasIsoPointwiseLeastCov rows n Y` (no `n`-isominimal `R_n`-isomorphic copy anywhere),
- every pointwise-least covering `f` of `Y` maps `Y` strictly below `δ` and is NOT an
  `R_n`-isomorphism. -/
theorem leastNonPosWall_signedMin_pointwiseLeast_obstruction
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    {m : ℕ} {T : TblN n (m + 1)} {w : Fin (m + 1) → O}
    (hT : IsSignedMinOf rows n m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows n m T w)
    (hw_last : w (Fin.last m) = H₀)
    (hw_ge : prevWallSup rows H₀ ≤ w ⟨0, Nat.zero_lt_succ m⟩) :
    let Y : Finset O := (Finset.univ : Finset (Fin (m + 1))).image w
    (∃ g : O → O, IsCoveringN rows n Y g ∧ ∀ y ∈ Y, g y < prevWallSup rows H₀) ∧
    ¬ HasIsoPointwiseLeastCov rows n Y ∧
    (∀ f : O → O, IsPointwiseLeastCov rows n Y f →
      (∀ y ∈ Y, f y < prevWallSup rows H₀) ∧ ¬ IsIsoOnN rows n Y f) := by
  intro Y
  have hδ_lt_H₀ : prevWallSup rows H₀ < H₀ := leastNonPosWall_sup_lt hR hn hmin
  have hY : ∀ y ∈ Y, prevWallSup rows H₀ ≤ y ∧ y ≤ H₀ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    refine ⟨hw_ge.trans (hw_mono.monotone (Fin.zero_le i)), ?_⟩
    exact hw_last ▸ hw_mono.monotone (Fin.le_last i)
  have hno_iso : ¬ ∃ f : O → O, IsIsoOnN rows n Y f ∧ ∀ y ∈ Y, f y < prevWallSup rows H₀ := by
    rintro ⟨f, hf_iso, hf_lt⟩
    let u : Fin (m + 1) → O := fun i => f (w i)
    have hu_mono : StrictMono u := fun i j hij =>
      hf_iso.1 (Finset.mem_image_of_mem w (Finset.mem_univ i))
        (Finset.mem_image_of_mem w (Finset.mem_univ j)) (hw_mono hij)
    have hu_real : RealizesTbl rows n m T u := by
      change tblN rows n (m + 1) (ext0 u) = T
      rw [← hw_real]
      funext i j
      refine Prod.ext ?_ ?_
      · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
          decide_eq_decide]
        exact hu_mono.le_iff_le.trans hw_mono.le_iff_le.symm
      · funext r
        simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
          decide_eq_decide]
        exact hf_iso.2 (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i))
          (w j) (Finset.mem_image_of_mem w (Finset.mem_univ j)) (r.val + 1) (by omega) r.isLt
    have hle : H₀ ≤ u (Fin.last m) := hT.2 u hu_real
    have hlt : u (Fin.last m) < H₀ :=
      (hf_lt (w (Fin.last m)) (Finset.mem_image_of_mem w (Finset.mem_univ _))).trans hδ_lt_H₀
    exact hle.not_gt hlt
  exact leastNonPosWall_pointwiseLeast_obstruction hR hn hmin hY hno_iso

end LocalizedBridge

/-! ### 3. `k`-Level Upgrade Stratification & `R_3` `MinCardSignedMin` Covering-Upgrade Anatomy -/

section UpgradeStratification

variable {rows : Rows} {n : ℕ}

/-- A covering `f` strictly upgrades a `rows k`-edge on `U`: some pair `(x, y)` in `U` fails
`rows k x y` but satisfies `rows k (f x) (f y)`. -/
def UpgradesRowK (rows : Rows) (k : ℕ) (U : Finset O) (f : O → O) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ¬ rows k x y ∧ rows k (f x) (f y)

/-- A covering fails to be an `R_n`-isomorphism iff it strictly upgrades some `rows k`-edge
for some `1 ≤ k ≤ n`. -/
theorem not_isIsoOnN_iff_exists_upgradesRowK {U : Finset O} {f : O → O}
    (hf : IsCoveringN rows n U f) :
    ¬ IsIsoOnN rows n U f ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ UpgradesRowK rows k U f := by
  constructor
  · intro hnot
    by_contra hno
    push Not at hno
    apply hnot
    refine ⟨hf.1, fun x hx y hy k hk1 hkn => ⟨fun hr => ?_, hf.2 x hx y hy k hk1 hkn⟩⟩
    by_contra hnr
    exact hno k hk1 hkn ⟨x, hx, y, hy, hnr, hr⟩
  · rintro ⟨k, hk1, hkn, x, hx, y, hy, hnr, hr⟩ hiso
    exact hnr ((hiso.2 x hx y hy k hk1 hkn).mp hr)

/-- **Successor-top higher-row exclusion:**
In any pure `presents (· ≤ n) false rows` (`2 ≤ n`), if `f` is a covering on `U`, `β + 1 ∈ U`,
and `f (β + 1)` is also a successor ordinal `γ + 1`, then `f` NEVER maps any strict predecessor
`x ∈ U` (`x < β + 1`) to a `rows k`-predecessor of `f (β + 1)` for any `2 ≤ k ≤ n`. -/
theorem succ_top_covering_no_higher_upgrade
    (hR : presents (· ≤ n) false rows) {U : Finset O} {f : O → O}
    (hf : IsCoveringN rows n U f) {β γ : O}
    (hmem : β + 1 ∈ U) (hsucc : f (β + 1) = γ + 1)
    {x : O} (hx : x ∈ U) (hlt : x < β + 1)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ¬ rows k (f x) (f (β + 1)) := by
  rw [hsucc]
  have hfx_lt : f x < γ + 1 := hsucc ▸ hf.1 x hx (β + 1) hmem hlt
  exact not_rows_ge_two_succ_right_N hR hk2 hkn hfx_lt

/-- **Covering-Upgrade Anatomy of `IsMinCardSignedMinOf` in Pure `R_3`:**
At `IsLeastNonPosWall R 3 H₀` (`δ := prevWallSup R H₀`), for any minimum-cardinality signed
witness `(m, T, w)` of `H₀` and `Y := Finset.univ.image w`:
1. `Y ⊆ [δ, H₀]`,
2. `¬ HasIsoPointwiseLeastCov R 3 Y`,
3. `Y` admits coverings strictly below `δ`,
4. Every covering `f` of `Y` strictly below `δ` upgrades at least one `R 1`-, `R 2`-, or `R 3`-edge,
   never upgrades an `R 1`-edge out of `w 0` (so any `R 1`-upgrade lies strictly among `0 < i < j`),
   and when `H₀ = β + 1` and `f H₀ = γ + 1` are successors, never upgrades an `R 2`- or `R 3`-edge
   into `H₀`. -/
theorem minCardSignedMin_three_covering_upgrade_anatomy
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {m : ℕ} {T : TblN 3 (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf R 3 m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl R 3 m T w)
    (hw_last : w (Fin.last m) = H₀) :
    let δ : O := prevWallSup R H₀
    let Y : Finset O := (Finset.univ : Finset (Fin (m + 1))).image w
    (∀ y ∈ Y, δ ≤ y ∧ y ≤ H₀) ∧
    ¬ HasIsoPointwiseLeastCov R 3 Y ∧
    (∃ g : O → O, IsCoveringN R 3 Y g ∧ ∀ y ∈ Y, g y < δ) ∧
    (∀ f : O → O, IsCoveringN R 3 Y f → (∀ y ∈ Y, f y < δ) →
      (UpgradesRowK R 1 Y f ∨ UpgradesRowK R 2 Y f ∨ UpgradesRowK R 3 Y f) ∧
      (∀ j : Fin (m + 1), ¬ (¬ R 1 (w ⟨0, Nat.zero_lt_succ m⟩) (w j) ∧
        R 1 (f (w ⟨0, Nat.zero_lt_succ m⟩)) (f (w j)))) ∧
      (∀ β γ : O, H₀ = β + 1 → f H₀ = γ + 1 →
        ∀ i : Fin (m + 1), i.val < m → ¬ R 2 (f (w i)) (f H₀) ∧ ¬ R 3 (f (w i)) (f H₀))) := by
  intro δ Y
  have hanat := minCardSignedMin_unconditional_anatomy hR (by decide : 2 ≤ 3) hmin hMC
    hw_mono hw_real hw_last
  have hw0_ge : δ ≤ w ⟨0, Nat.zero_lt_succ m⟩ := hanat.2.2.1.le
  have hrow1_from_0 : ∀ j : Fin (m + 1), R 1 (w ⟨0, Nat.zero_lt_succ m⟩) (w j) := hanat.2.2.2.2.1
  have hY : ∀ y ∈ Y, δ ≤ y ∧ y ≤ H₀ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact ⟨hw0_ge.trans (hw_mono.monotone (Fin.zero_le i)),
      hw_last ▸ hw_mono.monotone (Fin.le_last i)⟩
  have hobs := leastNonPosWall_signedMin_pointwiseLeast_obstruction hR (by decide : 1 ≤ 3)
    hmin hMC.1 hw_mono hw_real hw_last hw0_ge
  refine ⟨hY, hobs.2.1, hobs.1, ?_⟩
  intro f hf_cov hf_lt
  have hf_not_iso : ¬ IsIsoOnN R 3 Y f := by
    intro hiso
    let u : Fin (m + 1) → O := fun i => f (w i)
    have hu_mono : StrictMono u := fun i j hij =>
      hiso.1 (Finset.mem_image_of_mem w (Finset.mem_univ i))
        (Finset.mem_image_of_mem w (Finset.mem_univ j)) (hw_mono hij)
    have hu_real : RealizesTbl R 3 m T u := by
      change tblN R 3 (m + 1) (ext0 u) = T
      rw [← hw_real]
      funext i j
      refine Prod.ext ?_ ?_
      · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
          decide_eq_decide]
        exact hu_mono.le_iff_le.trans hw_mono.le_iff_le.symm
      · funext r
        simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
          decide_eq_decide]
        exact hiso.2 (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i))
          (w j) (Finset.mem_image_of_mem w (Finset.mem_univ j)) (r.val + 1) (by omega) r.isLt
    have hle : H₀ ≤ u (Fin.last m) := hMC.1.2 u hu_real
    have hlt : u (Fin.last m) < H₀ :=
      (hf_lt (w (Fin.last m)) (Finset.mem_image_of_mem w (Finset.mem_univ _))).trans
        (leastNonPosWall_sup_lt hR (by decide : 1 ≤ 3) hmin)
    exact hle.not_gt hlt
  obtain ⟨k, hk1, hk3, hup⟩ := (not_isIsoOnN_iff_exists_upgradesRowK hf_cov).mp hf_not_iso
  have hdisj : UpgradesRowK R 1 Y f ∨ UpgradesRowK R 2 Y f ∨ UpgradesRowK R 3 Y f := by
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · exact Or.inl hup
    · exact Or.inr (Or.inl hup)
    · exact Or.inr (Or.inr hup)
  refine ⟨hdisj, fun j ⟨hnr, _⟩ => hnr (hrow1_from_0 j), ?_⟩
  intro β γ hH₀ hfH₀ i hi
  have hmem_top : β + 1 ∈ Y := hH₀ ▸ hw_last ▸ Finset.mem_image_of_mem w (Finset.mem_univ (Fin.last m))
  have hmem_i : w i ∈ Y := Finset.mem_image_of_mem w (Finset.mem_univ i)
  have hlt_i : w i < β + 1 := hH₀ ▸ hw_last ▸ hw_mono (show i < Fin.last m from hi)
  have hf_top : f (β + 1) = γ + 1 := hH₀ ▸ hfH₀
  rw [hH₀]
  exact ⟨succ_top_covering_no_higher_upgrade hR hf_cov hmem_top hf_top hmem_i hlt_i
      (by decide : 2 ≤ 2) (by decide : 2 ≤ 3),
    succ_top_covering_no_higher_upgrade hR hf_cov hmem_top hf_top hmem_i hlt_i
      (by decide : 2 ≤ 3) (by decide : 3 ≤ 3)⟩

end UpgradeStratification

/-! ### 4. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nThree : NONote := ⟨ONote.oadd ONote.zero 3 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaPlus2 : NONote := ⟨ONote.oadd nOne.val 1 nTwo.val, by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmegaSqPlus2 : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaSqPlus3 : NONote := ⟨ONote.oadd nTwo.val 1 nThree.val, by decide⟩
private def nFour : NONote := ⟨ONote.oadd ONote.zero 4 ONote.zero, by decide⟩
private def nOmegaCube : NONote := ⟨ONote.oadd nThree.val 1 ONote.zero, by decide⟩
private def nOmegaCubePlus3 : NONote := ⟨ONote.oadd nThree.val 1 nThree.val, by decide⟩
private def nOmegaCubePlus4 : NONote := ⟨ONote.oadd nThree.val 1 nFour.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaPlusOmega1 : NONote :=
  ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩
private def nOmegaPowOmegaPlusOmega2 : NONote :=
  ⟨ONote.oadd nOmega.val 1 nOmegaPlus2.val, by decide⟩

/-- `< ε₀` calibration via `R1Calculator`: verifies the exact `R_1`-endpoints at the additively
principal limits `ω`, `ω²`, `ω³`, and `ω^ω`, confirming the exact boundary
`R_1(δ, H) ∧ ¬ R_1(δ, H + 1)` at `ω + 1`, `ω² + 2`, `ω³ + 3`, and `ω^ω + ω + 1`. -/
theorem r1calc_principal_limit_endpoints :
    endpoint nOmega.val = nOmegaPlus1.val ∧
    intervalCheck nOmega nOmegaPlus1 = true ∧
    intervalCheck nOmega nOmegaPlus2 = false ∧
    endpoint nOmegaSq.val = nOmegaSqPlus2.val ∧
    intervalCheck nOmegaSq nOmegaSqPlus2 = true ∧
    intervalCheck nOmegaSq nOmegaSqPlus3 = false ∧
    endpoint nOmegaCube.val = nOmegaCubePlus3.val ∧
    intervalCheck nOmegaCube nOmegaCubePlus3 = true ∧
    intervalCheck nOmegaCube nOmegaCubePlus4 = false ∧
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaPlusOmega1.val ∧
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOmega1 = true ∧
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOmega2 = false := by
  decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3PointwiseLeastIso

#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.isPointwiseLeastCov_unique
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.isPointwiseLeastCov_image_isominimalN
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.isPointwiseLeastCov_max_mem_maxIsoCoreN
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.hasIsoPointwiseLeastCov_iff_exists_isoMinCopy
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.hasIsoPointwiseLeastCov_two
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.rowOne_of_coverReflects_and_pointwiseLeast
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.hardWallConverseN_of_pointwiseLeastCovIsIsoAtPrincipalLimitsN
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.walls3_of_pointwiseLeastCovIsIsoAtPrincipalLimits_three
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.pointwiseLeastCovIsIsoAtPrincipalLimitsN_two
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.leastNonPosWall_exists_not_hasIsoPointwiseLeastCov
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.leastNonPosWall_pointwiseLeast_obstruction
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.leastNonPosWall_signedMin_pointwiseLeast_obstruction
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.not_isIsoOnN_iff_exists_upgradesRowK
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.succ_top_covering_no_higher_upgrade
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.minCardSignedMin_three_covering_upgrade_anatomy
#print axioms LogicUnity.CrossRepo.Walls3PointwiseLeastIso.r1calc_principal_limit_endpoints
