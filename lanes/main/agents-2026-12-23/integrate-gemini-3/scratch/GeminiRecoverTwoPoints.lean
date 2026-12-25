import LogicUnity.CrossRepo.RoadRecoverOne
import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge

/-!
# RECOVER for Unrelated Movers on Two Points (`Fin 2`)

Resolves Row 24 (and advances Row 12 / Queue target `RECOVER`) of `BLOCKED-OPUS56.md`:
investigates whether any two strong movers `z : Self ho` (at limit rank `o`) and
`z' : Self ho'` (at limit rank `o'`) show the same finite unlabelled patterns on two
arbitrary points (`Fin 2`).

## Main Results (all Lean-checked, zero `sorry`, standard axioms only)

1. **Unconditional Invariance for Degenerate & No-Edge Two-Point Patterns**:
   - `two_invariant_of_eq`: if `¬ P.lt 0 1 ∧ ¬ P.lt 1 0`, two-point patterns reduce to
     one-point patterns and are invariant across all movers and limit ranks (for any `W`,
     even infinite).
   - `two_no_edge_iff` and `two_invariant_of_no_edge`: for any **finite** `W : Set Code`
     and any `P : Pattern (Fin 2)` with no transfer edge (`∀ w ∈ W, ¬ P.move w 0 1 ∧ ¬ P.move w 1 0`),
     `Observes z W P ↔ Observes z' W P` holds unconditionally for all movers and limit ranks.
2. **Unconditional Invariance for Every Single-Code Set `W = {w}`**:
   - `two_invariant_singleton`: for every `w : Code` (arbitrary depth, no bound on `n`)
     and every `P : Pattern (Fin 2)`, `Observes z {w} P ↔ Observes z' {w} P`.
3. **Strict Separation from Critical Names (`ObservesNamed`)**:
   - `two_not_named_witness`: in sharp contrast to `RoadRecoverOne.one_named`, there is an
     explicit 3-code set `W3 = {num 1, num 2, num 4}` and a 2-point pattern `P3` such that
     every strong mover `z` satisfies `Observes z W3 P3 ∧ ¬ ObservesNamed z W3 P3`.
4. **Exact Finite-Atlas Reduction (`EqBandAtlas`) and Invariance Through Stage 5**:
   - `EqBandAtlas z n`: the equality-and-band signature set of `z` at stage `n`, recording
     for each `a₀ : Letters n` and `x < output z n a₀ x < γ n` the bands of `x` and
     `output z n a₀ x` up to `n` and the equality fiber `{a | output z n a x = output z n a₀ x}`.
   - `two_recover_iff_eqBandAtlas`: full two-point recovery between `z` and `z'` (all finite `W`,
     all `P : Pattern (Fin 2)`) holds **if and only if** `∀ n, EqBandAtlas z n ⊆ EqBandAtlas z' n`.
   - `eqBandAtlas_subset_of_atlas`: `Atlas z n ⊆ Atlas z' n → EqBandAtlas z n ⊆ EqBandAtlas z' n`.
   - `eqBandAtlas_eq_through_five`: `∀ n ≤ 5, EqBandAtlas z n = EqBandAtlas z' n` (unconditionally
     for all strong movers `z, z'` at any limit ranks `o, o'`).
   - `two_invariant_below_gamma_five`: every two-point pattern on any finite `W` with
     `∀ w ∈ W, index H w ≤ 5` that is witnessed below `γ 5` transfers unconditionally between
     `z` and `z'`.
   - `two_recover_iff_from_six`: full two-point recovery reduces to
     `∀ n, 6 ≤ n → EqBandAtlas z n ⊆ EqBandAtlas z' n`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverTwoPoints

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open scoped Classical

universe u v

/-! ## Section 1. Helpers on Bands, Critical Points, and Swapping -/

section Helpers

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma Alg

/-- Bare `Code` for the `(a + 1)`-th numeral. -/
def pureCode (a : ℕ) : Code := RealizeQiComparison.pure (shiftWord a)

/-- Bare `Code` for the `2^k`-th numeral (whose critical point is `γ k`). -/
def topCodeBare (k : ℕ) : Code := RealizeQiComparison.pure (shiftWord (2 ^ k - 1))

theorem eval_pureCode (z : Self ho) (a : ℕ) :
    RealizeQiSource.eval Cmp z (pureCode a) = num Alg z (a + 1) := by
  unfold pureCode
  rw [RealizeQiUniversality.eval_pure (C := Cmp) (j := z)]
  rfl

theorem eval_topCodeBare (z : Self ho) (k : ℕ) :
    RealizeQiSource.eval Cmp z (topCodeBare k) = num Alg z (2 ^ k) := by
  unfold topCodeBare
  rw [RealizeQiUniversality.eval_pure (C := Cmp) (j := z)]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have heq : 2 ^ k - 1 + 1 = 2 ^ k := by omega
  change num Alg z (2 ^ k - 1 + 1) = num Alg z (2 ^ k)
  rw [heq]

theorem crit_topCodeBare (z : Self ho) (k : ℕ) :
    (Alg).crit (RealizeQiSource.eval Cmp z (topCodeBare k)) = γ z k := by
  rw [eval_topCodeBare]
  rfl

theorem topCodeBare_fixed_iff (z : Self ho) (k : ℕ) (x : Set.Iio o) :
    (Alg).act (RealizeQiSource.eval Cmp z (topCodeBare k)) x = x ↔ x < γ z k := by
  rw [RoadRecover.fixed_iff, crit_topCodeBare]

/-- Every critical name `γ z m` is a limit ordinal (in particular closed under `succ`). -/
theorem gamma_prelimit (z : Self ho) (m : ℕ) : IsSuccPrelimit (γ z m).val :=
  Strong.prelimit (num Alg z (2 ^ m)).prop

/-- In every band `m : ℕ`, there is a strictly increasing `ℕ`-sequence of points `x_k`
    (starting at the band floor for `k = 0`) all lying in band `m`. -/
noncomputable def bandBase (z : Self ho) : ℕ → Set.Iio o
  | 0 =>
    let h0 : (0 : Ordinal.{u}) < o :=
      (omega0_pos.trans (Strong.above_omega (a := z.val) z.prop)).trans ((Alg).crit z).prop
    ⟨0, h0⟩
  | k + 1 => γ z k

theorem bandBase_lt_gamma (z : Self ho) (m : ℕ) : bandBase z m < γ z m := by
  cases m with
  | zero =>
    exact Subtype.coe_lt_coe.mp (omega0_pos.trans (Strong.above_omega (a := z.val) z.prop))
  | succ k =>
    exact RealizeAbstractTables.strict Alg z (Nat.lt_succ_self k)

theorem bandBase_band (z : Self ho) (m n : ℕ) : bandBase z m < γ z n ↔ m ≤ n := by
  have mono := RealizeAbstractTables.strict Alg z
  cases m with
  | zero =>
    exact iff_of_true ((bandBase_lt_gamma z 0).trans_le (mono.monotone (Nat.zero_le n))) (Nat.zero_le n)
  | succ k =>
    exact mono.lt_iff_lt.trans Nat.lt_iff_add_one_le

/-- Iterate `succ` `k` times above an ordinal `a < γ z m`, staying strictly below `γ z m`. -/
private noncomputable def bandStepAux (z : Self ho) (m : ℕ) : ℕ → { x : Set.Iio o // x < γ z m }
  | 0 => ⟨bandBase z m, bandBase_lt_gamma z m⟩
  | k + 1 =>
    let prev := bandStepAux z m k
    ⟨⟨succ prev.1.val, ((gamma_prelimit z m).succ_lt prev.2).trans (γ z m).prop⟩,
     (gamma_prelimit z m).succ_lt prev.2⟩

noncomputable def bandStep (z : Self ho) (m : ℕ) (k : ℕ) : Set.Iio o :=
  (bandStepAux z m k).1

theorem bandStep_lt_gamma (z : Self ho) (m k : ℕ) : bandStep z m k < γ z m :=
  (bandStepAux z m k).2

theorem bandStep_strictMono (z : Self ho) (m : ℕ) : StrictMono (bandStep z m) :=
  strictMono_nat_of_lt_succ fun k => lt_succ (bandStep z m k).val

theorem bandStep_band (z : Self ho) (m k n : ℕ) : bandStep z m k < γ z n ↔ m ≤ n := by
  have mono := RealizeAbstractTables.strict Alg z
  constructor
  · intro h
    have hge : bandBase z m ≤ bandStep z m k := (bandStep_strictMono z m).monotone (Nat.zero_le k)
    exact (bandBase_band z m n).mp (hge.trans_lt h)
  · intro h
    exact (bandStep_lt_gamma z m k).trans_le (mono.monotone h)

/-- Swap the two coordinates of a `Fin 2` pattern. -/
def swapFin2 : Fin 2 → Fin 2
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩

theorem swapFin2_involutive : Function.Involutive swapFin2 := by
  intro i; fin_cases i <;> rfl

def swapPattern (P : Pattern (Fin 2)) : Pattern (Fin 2) where
  lt i j := P.lt (swapFin2 i) (swapFin2 j)
  move w i j := P.move w (swapFin2 i) (swapFin2 j)

theorem shows_swap {W : Set Code} {P : Pattern (Fin 2)} {z : Self ho} {x : Fin 2 → Set.Iio o} :
    Shows Cmp z W (swapPattern P) (x ∘ swapFin2) ↔ Shows Cmp z W P x := by
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun w hw i j => ?_⟩
    · have h1 := h.1 (swapFin2 i) (swapFin2 j)
      simpa only [swapPattern, Function.comp_apply, swapFin2_involutive i, swapFin2_involutive j] using h1
    · have h2 := h.2 w hw (swapFin2 i) (swapFin2 j)
      simpa only [swapPattern, Function.comp_apply, swapFin2_involutive i, swapFin2_involutive j] using h2
  · intro h
    exact ⟨fun i j => h.1 (swapFin2 i) (swapFin2 j),
      fun w hw i j => h.2 w hw (swapFin2 i) (swapFin2 j)⟩

theorem observes_swap {W : Set Code} {P : Pattern (Fin 2)} {z : Self ho} :
    Observes Cmp z W (swapPattern P) ↔ Observes Cmp z W P := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ swapFin2, ?_⟩
    have h1 : (x ∘ swapFin2) ∘ swapFin2 = x := by
      funext i; exact congrArg x (swapFin2_involutive i)
    exact shows_swap.mp (h1.symm ▸ hx)
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ swapFin2, shows_swap.mpr hx⟩

end Helpers

/-! ## Section 2. Degenerate, No-Edge, and Single-Code Two-Point Invariance -/

section UnconditionalCases

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma Alg

/-- Helper: collapse a constant-point `Fin 2` pattern to a `Unit` pattern. -/
private def toUnitPattern (P : Pattern (Fin 2)) : Pattern Unit where
  lt _ _ := P.lt 0 0
  move w _ _ := P.move w 0 0

/-- **Case 0 (`¬ P.lt 0 1 ∧ ¬ P.lt 1 0`)**: two-point patterns with equal points reduce
    to one-point patterns and are invariant across all movers and limit ranks (even for
    infinite `W`). -/
theorem two_invariant_of_eq (z : Self ho) (z' : Self ho')
    (W : Set Code) (P : Pattern (Fin 2))
    (h01 : ¬ P.lt 0 1) (h10 : ¬ P.lt 1 0) :
    Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P := by
  have reduce : ∀ {o₁ : Ordinal.{u}} {ho₁ : IsSuccPrelimit o₁} (a : Self ho₁),
      Observes (universeComp ho₁) a W P ↔
        (¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧
         (∀ w ∈ W, ∀ i j : Fin 2, P.move w i j ↔ P.move w 0 0) ∧
         Observes (universeComp ho₁) a W (toUnitPattern P)) := by
    intro o₁ ho₁ a
    constructor
    · rintro ⟨x, hx⟩
      have hxeq : x 0 = x 1 := by
        rcases lt_trichotomy (x 0) (x 1) with hlt | heq | hgt
        · exact absurd ((hx.1 0 1).mp hlt) h01
        · exact heq
        · exact absurd ((hx.1 1 0).mp hgt) h10
      have hconst : ∀ i : Fin 2, x i = x 0 := fun i => by fin_cases i; rfl; exact hxeq.symm
      refine ⟨fun c => lt_irrefl _ ((hx.1 0 0).mpr c),
              fun c => lt_irrefl _ ((hx.1 1 1).mpr c),
              fun w hw i j => ?_,
              ⟨fun _ => x 0, fun _ _ => hx.1 0 0, fun w hw _ _ => hx.2 w hw 0 0⟩⟩
      rw [← hx.2 w hw i j, ← hx.2 w hw 0 0, hconst i, hconst j]
    · rintro ⟨h00, h11, hsym, ⟨u, hu⟩⟩
      refine ⟨fun _ => u (), fun i j => ?_, fun w hw i j => ?_⟩
      · fin_cases i <;> fin_cases j
        · exact iff_of_false (lt_irrefl _) h00
        · exact iff_of_false (lt_irrefl _) h01
        · exact iff_of_false (lt_irrefl _) h10
        · exact iff_of_false (lt_irrefl _) h11
      · rw [hsym w hw i j]
        exact hu.2 w hw () ()
  have reduce' : Observes (universeComp ho') z' W P ↔
        (¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧
         (∀ w ∈ W, ∀ i j : Fin 2, P.move w i j ↔ P.move w 0 0) ∧
         Observes (universeComp ho') z' W (toUnitPattern P)) := by
    constructor
    · rintro ⟨x, hx⟩
      have hxeq : x 0 = x 1 := by
        rcases lt_trichotomy (x 0) (x 1) with hlt | heq | hgt
        · exact absurd ((hx.1 0 1).mp hlt) h01
        · exact heq
        · exact absurd ((hx.1 1 0).mp hgt) h10
      have hconst : ∀ i : Fin 2, x i = x 0 := fun i => by fin_cases i; rfl; exact hxeq.symm
      refine ⟨fun c => lt_irrefl _ ((hx.1 0 0).mpr c),
              fun c => lt_irrefl _ ((hx.1 1 1).mpr c),
              fun w hw i j => ?_,
              ⟨fun _ => x 0, fun _ _ => hx.1 0 0, fun w hw _ _ => hx.2 w hw 0 0⟩⟩
      rw [← hx.2 w hw i j, ← hx.2 w hw 0 0, hconst i, hconst j]
    · rintro ⟨h00, h11, hsym, ⟨u, hu⟩⟩
      refine ⟨fun _ => u (), fun i j => ?_, fun w hw i j => ?_⟩
      · fin_cases i <;> fin_cases j
        · exact iff_of_false (lt_irrefl _) h00
        · exact iff_of_false (lt_irrefl _) h01
        · exact iff_of_false (lt_irrefl _) h10
        · exact iff_of_false (lt_irrefl _) h11
      · rw [hsym w hw i j]
        exact hu.2 w hw () ()
  rw [reduce z, reduce']
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    RoadRecover.one_invariant z z' W (toUnitPattern P)

/-- **Exact characterization of ordered no-edge two-point patterns (finite `W`)**:
    when `P.lt 0 1` and no `w ∈ W` maps `0` to `1`, `Observes z W P` depends only on
    `RealizeQiComparison.index H w` and two band numbers `m₀ ≤ m₁`. -/
theorem two_no_edge_iff_ordered (H : Leveled) (z : Self ho)
    {W : Set Code} (hW : W.Finite) (P : Pattern (Fin 2))
    (h01 : P.lt 0 1) (hno : ∀ w ∈ W, ¬ P.move w 0 1) :
    Observes Cmp z W P ↔
      ¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧ ¬ P.lt 1 0 ∧
      (∀ w ∈ W, ¬ P.move w 1 0) ∧
      ∃ m₀ m₁ : ℕ, m₀ ≤ m₁ ∧
        (∀ w ∈ W, P.move w 0 0 ↔ m₀ ≤ RealizeQiComparison.index H w) ∧
        (∀ w ∈ W, P.move w 1 1 ↔ m₁ ≤ RealizeQiComparison.index H w) := by
  have crit (w : Code) := RealizeQiUniversality.critical H z (universeLaws ho) w
  have mono := RealizeAbstractTables.strict Alg z
  constructor
  · rintro ⟨x, hx⟩
    have hx01 : x 0 < x 1 := (hx.1 0 1).mpr h01
    have h00 : ¬ P.lt 0 0 := fun c => lt_irrefl _ ((hx.1 0 0).mpr c)
    have h11 : ¬ P.lt 1 1 := fun c => lt_irrefl _ ((hx.1 1 1).mpr c)
    have h10 : ¬ P.lt 1 0 := fun c => hx01.asymm ((hx.1 1 0).mpr c)
    have hmv10 : ∀ w ∈ W, ¬ P.move w 1 0 := fun w hw hm => by
      have heq := (hx.2 w hw 1 0).mpr hm
      have hle : x 1 ≤ (Alg).act (RealizeQiSource.eval Cmp z w) (x 1) :=
        ((Alg).act_strictMono _).le_apply
      rw [heq] at hle
      exact hx01.not_ge hle
    have e0 := chart_cofinal z (x 0)
    have e1 := chart_cofinal z (x 1)
    let m₀ := Nat.find e0
    let m₁ := Nat.find e1
    have hm01 : m₀ ≤ m₁ := Nat.find_min' e0 (hx01.trans (Nat.find_spec e1))
    refine ⟨h00, h11, h10, hmv10, m₀, m₁, hm01, fun w hw => ?_, fun w hw => ?_⟩
    · rw [← hx.2 w hw 0 0, RoadRecover.fixed_iff, crit, Nat.find_le_iff]
      exact ⟨fun l => ⟨_, le_rfl, l⟩, fun ⟨n, l, i⟩ => i.trans_le (mono.monotone l)⟩
    · rw [← hx.2 w hw 1 1, RoadRecover.fixed_iff, crit, Nat.find_le_iff]
      exact ⟨fun l => ⟨_, le_rfl, l⟩, fun ⟨n, l, i⟩ => i.trans_le (mono.monotone l)⟩
  · rintro ⟨h00, h11, h10, hmv10, m₀, m₁, hm01, hband0, hband1⟩
    let x₀ : Set.Iio o := bandBase z m₀
    -- Avoid the finite image `{eval w x₀ | w ∈ W}` using the injective sequence `k ↦ bandStep z m₁ (k + 1)`.
    let bad : Set (Set.Iio o) := (fun w => (Alg).act (RealizeQiSource.eval Cmp z w) x₀) '' W
    have hbad_fin : bad.Finite := hW.image _
    let seq : ℕ → Set.Iio o := fun k => bandStep z m₁ (k + 1)
    have hseq_inj : Function.Injective seq :=
      (bandStep_strictMono z m₁).injective.comp (fun _ _ h => Nat.succ.inj h)
    have hseq_inf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
    obtain ⟨y, ⟨k, rfl⟩, hy_not_bad⟩ := (hseq_inf.sdiff hbad_fin).nonempty
    let x₁ : Set.Iio o := bandStep z m₁ (k + 1)
    have hx01 : x₀ < x₁ := by
      have h0le : bandBase z m₀ ≤ bandBase z m₁ := by
        cases m₀ with
        | zero =>
          cases m₁ with
          | zero => exact le_rfl
          | succ j => exact le_of_lt ((bandBase_lt_gamma z 0).trans_le (mono.monotone (Nat.zero_le j)))
        | succ i =>
          cases m₁ with
          | zero => omega
          | succ j => exact mono.monotone (Nat.le_of_succ_le_succ hm01)
      exact h0le.trans_lt (bandStep_strictMono z m₁ (Nat.succ_pos k))
    refine ⟨![x₀, x₁], fun i j => ?_, fun w hw i j => ?_⟩
    · fin_cases i <;> fin_cases j
      · exact iff_of_false (lt_irrefl _) h00
      · exact iff_of_true hx01 h01
      · exact iff_of_false hx01.asymm h10
      · exact iff_of_false (lt_irrefl _) h11
    · fin_cases i <;> fin_cases j
      · change (Alg).act (RealizeQiSource.eval Cmp z w) x₀ = x₀ ↔ P.move w 0 0
        rw [RoadRecover.fixed_iff, crit, bandBase_band, hband0 w hw]
      · change (Alg).act (RealizeQiSource.eval Cmp z w) x₀ = x₁ ↔ P.move w 0 1
        refine iff_of_false ?_ (hno w hw)
        intro heq
        exact hy_not_bad ⟨w, hw, heq⟩
      · change (Alg).act (RealizeQiSource.eval Cmp z w) x₁ = x₀ ↔ P.move w 1 0
        refine iff_of_false ?_ (hmv10 w hw)
        intro heq
        have hle : x₁ ≤ (Alg).act (RealizeQiSource.eval Cmp z w) x₁ := ((Alg).act_strictMono _).le_apply
        rw [heq] at hle
        exact hx01.not_ge hle
      · change (Alg).act (RealizeQiSource.eval Cmp z w) x₁ = x₁ ↔ P.move w 1 1
        rw [RoadRecover.fixed_iff, crit, bandStep_band, hband1 w hw]

/-- **Case 1 (No transfer edges, finite `W`)**: for any two strong movers at any two limit
    ranks, any finite `W : Set Code`, and any `P : Pattern (Fin 2)` with no cross-point move
    edge, `Observes z W P ↔ Observes z' W P` holds unconditionally. -/
theorem two_invariant_of_no_edge (z : Self ho) (z' : Self ho')
    {W : Set Code} (hW : W.Finite) (P : Pattern (Fin 2))
    (hno01 : ∀ w ∈ W, ¬ P.move w 0 1) (hno10 : ∀ w ∈ W, ¬ P.move w 1 0) :
    Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P := by
  by_cases h01 : P.lt 0 1
  · exact (two_no_edge_iff_ordered (levelled z) z hW P h01 hno01).trans
      (two_no_edge_iff_ordered (levelled z) z' hW P h01 hno01).symm
  · by_cases h10 : P.lt 1 0
    · rw [← observes_swap (P := P) (z := z), ← observes_swap (P := P) (z := z')]
      exact (two_no_edge_iff_ordered (levelled z) z hW (swapPattern P) h10 hno10).trans
        (two_no_edge_iff_ordered (levelled z) z' hW (swapPattern P) h10 hno10).symm
    · exact two_invariant_of_eq z z' W P h01 h10

/-- Helper for single-code two-point patterns with a cross-point edge `0 → 1`. -/
private theorem two_singleton_edge_iff (z : Self ho) (w : Code) (P : Pattern (Fin 2))
    (h01 : P.lt 0 1) (hedge : P.move w 0 1) :
    Observes Cmp z {w} P ↔
      ¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧ ¬ P.lt 1 0 ∧
      ¬ P.move w 0 0 ∧ ¬ P.move w 1 0 ∧ ¬ P.move w 1 1 := by
  let g := RealizeQiSource.eval Cmp z w
  constructor
  · rintro ⟨x, hx⟩
    have hx01 : x 0 < x 1 := (hx.1 0 1).mpr h01
    have hgx0 : (Alg).act g (x 0) = x 1 := (hx.2 w rfl 0 1).mpr hedge
    have hnot00 : ¬ P.move w 0 0 := fun hm => by
      have heq : (Alg).act g (x 0) = x 0 := (hx.2 w rfl 0 0).mpr hm
      exact hx01.ne (heq.symm.trans hgx0)
    have hnot10 : ¬ P.move w 1 0 := fun hm => by
      have heq : (Alg).act g (x 1) = x 0 := (hx.2 w rfl 1 0).mpr hm
      exact hx01.not_ge (heq ▸ ((Alg).act_strictMono g).le_apply)
    have hnot11 : ¬ P.move w 1 1 := fun hm => by
      have heq : (Alg).act g (x 1) = x 1 := (hx.2 w rfl 1 1).mpr hm
      have hcrit1 : x 1 < (Alg).crit g := (RoadRecover.fixed_iff g (x 1)).mp heq
      have hcrit0 : x 0 < (Alg).crit g := hx01.trans hcrit1
      have hfix0 : (Alg).act g (x 0) = x 0 := (Alg).crit_fix g (x 0) hcrit0
      exact hx01.ne (hfix0.symm.trans hgx0)
    exact ⟨fun c => lt_irrefl _ ((hx.1 0 0).mpr c),
           fun c => lt_irrefl _ ((hx.1 1 1).mpr c),
           fun c => hx01.asymm ((hx.1 1 0).mpr c),
           hnot00, hnot10, hnot11⟩
  · rintro ⟨h00, h11, h10, hmv00, hmv10, hmv11⟩
    let x₀ : Set.Iio o := (Alg).crit g
    let x₁ : Set.Iio o := (Alg).act g x₀
    have hx01 : x₀ < x₁ := (Alg).crit_lt g
    refine ⟨![x₀, x₁], fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact iff_of_false (lt_irrefl _) h00
      · exact iff_of_true hx01 h01
      · exact iff_of_false hx01.asymm h10
      · exact iff_of_false (lt_irrefl _) h11
    · rintro w' rfl i j
      fin_cases i <;> fin_cases j <;> dsimp
      · exact iff_of_false hx01.ne' hmv00
      · exact iff_of_true rfl hedge
      · exact iff_of_false (fun h => hx01.not_ge (h ▸ ((Alg).act_strictMono g).le_apply)) hmv10
      · exact iff_of_false (fun h => (((Alg).act_strictMono g) hx01).ne' h) hmv11

/-- **Single-code two-point invariance (arbitrary `w : Code`, no bound on stage)**:
    for any two strong movers at any two limit ranks, any single code `w : Code`,
    and any `P : Pattern (Fin 2)`, `Observes z {w} P ↔ Observes z' {w} P`. -/
theorem two_invariant_singleton (z : Self ho) (z' : Self ho')
    (w : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z {w} P ↔ Observes (universeComp ho') z' {w} P := by
  by_cases h01 : P.lt 0 1
  · by_cases he01 : P.move w 0 1
    · exact (two_singleton_edge_iff z w P h01 he01).trans
        (two_singleton_edge_iff z' w P h01 he01).symm
    · by_cases he10 : P.move w 1 0
      · -- Impossible in any mover since `x 0 < x 1 ≤ g(x 1)`
        have himp : ∀ {o₁ : Ordinal.{u}} {ho₁ : IsSuccPrelimit o₁} (a : Self ho₁),
            ¬ Observes (universeComp ho₁) a {w} P := by
          rintro o₁ ho₁ a ⟨x, hx⟩
          have hx01 := (hx.1 0 1).mpr h01
          have heq := (hx.2 w rfl 1 0).mpr he10
          exact hx01.not_ge (heq ▸ ((universeAlgebra ho₁).act_strictMono _).le_apply)
        have himp' : ¬ Observes (universeComp ho') z' {w} P := by
          rintro ⟨x, hx⟩
          have hx01 := (hx.1 0 1).mpr h01
          have heq := (hx.2 w rfl 1 0).mpr he10
          exact hx01.not_ge (heq ▸ ((universeAlgebra ho').act_strictMono _).le_apply)
        exact iff_of_false (himp z) himp'
      · exact two_invariant_of_no_edge z z' (Set.finite_singleton w) P
          (by rintro _ rfl; exact he01) (by rintro _ rfl; exact he10)
  · by_cases h10 : P.lt 1 0
    · rw [← observes_swap (P := P) (z := z), ← observes_swap (P := P) (z := z')]
      by_cases he10 : P.move w 1 0
      · exact (two_singleton_edge_iff z w (swapPattern P) h10 he10).trans
          (two_singleton_edge_iff z' w (swapPattern P) h10 he10).symm
      · by_cases he01 : P.move w 0 1
        · have himp : ¬ Observes (universeComp ho) z {w} (swapPattern P) := by
            rintro ⟨x, hx⟩
            have hx01 := (hx.1 0 1).mpr h10
            have heq := (hx.2 w rfl 1 0).mpr he01
            exact hx01.not_ge (heq ▸ ((universeAlgebra ho).act_strictMono _).le_apply)
          have himp' : ¬ Observes (universeComp ho') z' {w} (swapPattern P) := by
            rintro ⟨x, hx⟩
            have hx01 := (hx.1 0 1).mpr h10
            have heq := (hx.2 w rfl 1 0).mpr he01
            exact hx01.not_ge (heq ▸ ((universeAlgebra ho').act_strictMono _).le_apply)
          exact iff_of_false himp himp'
        · exact two_invariant_of_no_edge z z' (Set.finite_singleton w) (swapPattern P)
            (by rintro _ rfl; exact he10) (by rintro _ rfl; exact he01)
    · exact two_invariant_of_eq z z' {w} P h01 h10

end UnconditionalCases

/-! ## Section 3. Strict Separation of Two-Point Patterns from `ObservesNamed` -/

section SeparationFromNamed

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma Alg

/-- The three-code set `{num 1, num 2, num 4}`. -/
def W3 : Set Code := {pureCode 0, pureCode 1, pureCode 3}

/-- The two-point pattern `x₀ < x₁`, `num 1 (x₀) = x₁`, `num 2 (x₀) ≠ x₁`,
    `κ₁ ≤ x₀ < κ₂ ≤ x₁`. -/
def P3 : Pattern (Fin 2) where
  lt i j := i = 0 ∧ j = 1
  move w i j :=
    (w = pureCode 0 ∧ i = 0 ∧ j = 1) ∨
    (w = pureCode 3 ∧ i = 0 ∧ j = 0)

/-- **Two-point patterns genuinely leave the critical-name regime**:
    in contrast to `RoadRecoverOne.one_named`, every strong mover `z` shows `P3` on `W3`
    (witnessed by an off-range gap point in `(κ₁, μ)`), whereas `P3` is never shown on
    critical names (`¬ ObservesNamed`). -/
theorem two_not_named_witness (z : Self ho) :
    Observes Cmp z W3 P3 ∧ ¬ ObservesNamed Cmp z W3 P3 := by
  have h1 : RealizeQiSource.eval Cmp z (pureCode 0) = z := by
    rw [eval_pureCode]; rfl
  have h2 : RealizeQiSource.eval Cmp z (pureCode 1) = (Alg).app z z := by
    rw [eval_pureCode]; rfl
  have h4 : RealizeQiSource.eval Cmp z (pureCode 3) = num Alg z 4 := by
    rw [eval_pureCode]
  have hc01 : pureCode 0 ≠ pureCode 1 := fun h => by
    have := congrArg (fun c => (Alg).crit (RealizeQiSource.eval Cmp z c)) h
    rw [h1, h2, (Alg).crit_app] at this
    exact ((Alg).crit_lt z).ne this
  have hc03 : pureCode 0 ≠ pureCode 3 := fun h => by
    have := congrArg (fun c => (Alg).crit (RealizeQiSource.eval Cmp z c)) h
    rw [h1, h4] at this
    exact (RealizeAbstractTables.strict Alg z (show 0 < 2 by decide)).ne this
  have hc13 : pureCode 1 ≠ pureCode 3 := fun h => by
    have := congrArg (fun c => (Alg).crit (RealizeQiSource.eval Cmp z c)) h
    rw [h2, h4] at this
    exact (RealizeAbstractTables.strict Alg z (show 1 < 2 by decide)).ne this
  have hk0_lt_k1 : γ z 0 < γ z 1 := RealizeAbstractTables.strict Alg z (show 0 < 1 by decide)
  have hg1 : γ z 1 = (Alg).act z ((Alg).crit z) := (Alg).crit_app z z
  have hg2 : γ z 2 = (Alg).act z (γ z 1) := by
    have h30 : (Alg).act (num Alg z 3) (γ z 0) = (Alg).act z (γ z 1) := by
      have hfix : (Alg).act (num Alg z 2) (γ z 0) = γ z 0 :=
        (Alg).crit_fix (num Alg z 2) (γ z 0) hk0_lt_k1
      change (Alg).act ((Alg).app (num Alg z 2) z) (γ z 0) = _
      rw [← hfix, (Alg).act_app]
      change (Alg).act ((Alg).app z z) ((Alg).act z ((Alg).crit z)) = _
      rw [(Alg).act_app, hg1]
    change (Alg).crit ((Alg).app (num Alg z 3) z) = _
    rw [(Alg).crit_app]
    exact h30
  constructor
  · -- Existence: witness with `x₀ ∈ (κ₁, μ) \ range(z)` and `x₁ = z(x₀)`
    obtain ⟨x₀, hk1_lt', hx0_lt_mu, hnot_rng⟩ := GeminiRecoverUnrelatedMovers.exists_gap_below_mu z
    have hk1_lt : γ z 1 < x₀ := by rw [hg1]; exact hk1_lt'
    have hmu_lt_k2 : GeminiRecoverUnrelatedMovers.mu z < γ z 2 := by
      rw [hg2, hg1]; exact GeminiRecoverUnrelatedMovers.mu_lt_k2 z
    have hx0_lt_k2 : x₀ < γ z 2 := hx0_lt_mu.trans hmu_lt_k2
    have hk0_lt_x0 : γ z 0 < x₀ := hk0_lt_k1.trans hk1_lt
    let x₁ : Set.Iio o := (Alg).act z x₀
    have hx01 : x₀ < x₁ := by
      have hne : (Alg).act z x₀ ≠ x₀ := fun heq =>
        hk0_lt_x0.not_gt ((RoadRecover.fixed_iff z x₀).mp heq)
      exact lt_of_le_of_ne ((Alg).act_strictMono z).le_apply hne.symm
    have hk2_lt_x1 : γ z 2 < x₁ := by
      rw [hg2]
      exact (Alg).act_strictMono z hk1_lt
    have h2_ne_x1 : (Alg).act ((Alg).app z z) x₀ ≠ x₁ := by
      have hlt := (GeminiRecoverUnrelatedMovers.self_app_lt_iff_not_mem_range z x₀).mpr
        (fun ⟨y, hy⟩ => hnot_rng y hy)
      exact hlt.ne
    refine ⟨![x₀, x₁], fun i j => ?_, fun w hw i j => ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp
      · exact iff_of_false (lt_irrefl _) (by simp [P3])
      · exact iff_of_true hx01 (by simp [P3])
      · exact iff_of_false hx01.asymm (by simp [P3])
      · exact iff_of_false (lt_irrefl _) (by simp [P3])
    · rcases hw with rfl | rfl | rfl
      · -- w = pureCode 0 (`z`)
        rw [h1]
        fin_cases i <;> fin_cases j <;> dsimp
        · exact iff_of_false hx01.ne' (by simp [P3, hc03])
        · exact iff_of_true rfl (by simp [P3])
        · exact iff_of_false (fun h => hx01.not_ge (h ▸ ((Alg).act_strictMono z).le_apply)) (by simp [P3])
        · exact iff_of_false (fun h => ((Alg).act_strictMono z hx01).ne' h) (by simp [P3])
      · -- w = pureCode 1 (`z · z`)
        rw [h2]
        fin_cases i <;> fin_cases j <;> dsimp
        · exact iff_of_false (fun h => hk1_lt.not_gt ((RoadRecover.fixed_iff (num Alg z 2) x₀).mp h))
            (by simp [P3, hc13])
        · exact iff_of_false h2_ne_x1 (by simp [P3, hc01.symm])
        · exact iff_of_false (fun h => hx01.not_ge (h ▸ ((Alg).act_strictMono _).le_apply)) (by simp [P3])
        · exact iff_of_false (fun h => (hk1_lt.trans hx01).not_gt ((RoadRecover.fixed_iff (num Alg z 2) x₁).mp h))
            (by simp [P3])
      · -- w = pureCode 3 (`num 4`)
        rw [h4]
        fin_cases i <;> fin_cases j <;> dsimp
        · exact iff_of_true ((Alg).crit_fix (num Alg z 4) x₀ hx0_lt_k2) (by simp [P3])
        · exact iff_of_false (by rw [(Alg).crit_fix (num Alg z 4) x₀ hx0_lt_k2]; exact hx01.ne)
            (by simp [P3, hc03.symm])
        · exact iff_of_false (fun h => hx01.not_ge (h ▸ ((Alg).act_strictMono _).le_apply)) (by simp [P3])
        · exact iff_of_false (fun h => hk2_lt_x1.not_gt ((RoadRecover.fixed_iff (num Alg z 4) x₁).mp h))
            (by simp [P3])
  · -- Non-existence on critical names
    rintro ⟨n, hn⟩
    have hnot2 : ¬ (Alg).act ((Alg).app z z) (γ z (n 0)) = γ z (n 0) := by
      intro heq
      have hm := (hn.2 (pureCode 1) (Or.inr (Or.inl rfl)) 0 0).mp (by rwa [h2])
      simp [P3, hc13] at hm
    have hfix4 : (Alg).act (num Alg z 4) (γ z (n 0)) = γ z (n 0) := by
      have hm : P3.move (pureCode 3) 0 0 := Or.inr ⟨rfl, rfl, rfl⟩
      have := (hn.2 (pureCode 3) (Or.inr (Or.inr rfl)) 0 0).mpr hm
      rwa [h4] at this
    have hge1 : 1 ≤ n 0 := by
      by_contra! hlt
      have hlt' : γ z (n 0) < (Alg).crit ((Alg).app z z) := by
        rw [(Alg).crit_app, ← hg1]
        exact RealizeAbstractTables.strict Alg z hlt
      exact hnot2 ((Alg).crit_fix _ _ hlt')
    have hlt2 : n 0 < 2 := by
      have hlt' : γ z (n 0) < γ z 2 := (RoadRecover.fixed_iff (num Alg z 4) _).mp hfix4
      exact (RealizeAbstractTables.strict Alg z).lt_iff_lt.mp hlt'
    have hn0 : n 0 = 1 := by omega
    have h1_01 : (Alg).act z (γ z (n 0)) = γ z (n 1) := by
      have hm : P3.move (pureCode 0) 0 1 := Or.inl ⟨rfl, rfl, rfl⟩
      have := (hn.2 (pureCode 0) (Or.inl rfl) 0 1).mpr hm
      rwa [h1] at this
    have h2_01 : (Alg).act ((Alg).app z z) (γ z (n 0)) = γ z (n 1) := by
      rw [← h1_01, hn0, hg1]
      exact (Alg).act_app z z ((Alg).crit z)
    have hm2 : P3.move (pureCode 1) 0 1 :=
      (hn.2 (pureCode 1) (Or.inr (Or.inl rfl)) 0 1).mp (by rwa [h2])
    simp [P3, hc01.symm] at hm2

end SeparationFromNamed


/-! ## Section 4. Exact Finite-Atlas Characterization (`EqBandAtlas`) and Stage-5 Invariance -/

section EqBandAtlasSection

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma Alg
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ'" => RealizeAbstractTables.gamma Alg'

/-- Finite equality-and-band signature for a genuine two-point edge witness
    `x < output z n a₀ x < γ z n`:
    1. the witnessing numeral letter `a₀ : Letters n`,
    2. the band profile of `x` below `γ z 0, ..., γ z n`,
    3. the band profile of `output z n a₀ x` below `γ z 0, ..., γ z n`,
    4. the equality fiber `{a : Letters n | output z n a x = output z n a₀ x}`. -/
abbrev EqBandSig (n : ℕ) :=
  Letters n × (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) × (Letters n → Bool)

noncomputable def eqBandSig (z : Self ho) (n : ℕ) (a₀ : Letters n) (x : Set.Iio o) :
    EqBandSig n :=
  (a₀,
   fun k => decide (x < γ z k.val),
   fun k => decide (output z n a₀ x < γ z k.val),
   fun a => decide (output z n a x = output z n a₀ x))

/-- The set of all equality-and-band signatures realized by genuine edge pairs
    `x < output z n a₀ x < γ z n` for mover `z` at stage `n`. -/
def EqBandAtlas (z : Self ho) (n : ℕ) : Set (EqBandSig n) :=
  { s | ∃ (a₀ : Letters n) (x : Set.Iio o),
      x < output z n a₀ x ∧ output z n a₀ x < γ z n ∧ s = eqBandSig z n a₀ x }

/-- Extract the component equivalences from an equality of `eqBandSig`s. -/
private theorem eqBandSig_components {z : Self ho} {z' : Self ho'} {n : ℕ}
    {a₀ a₀' : Letters n} {x : Set.Iio o} {y : Set.Iio o'}
    (h : eqBandSig z n a₀ x = eqBandSig z' n a₀' y) :
    a₀ = a₀' ∧
    (∀ k : Fin (n + 1), x < γ z k.val ↔ y < γ' z' k.val) ∧
    (∀ k : Fin (n + 1), output z n a₀ x < γ z k.val ↔ output z' n a₀' y < γ' z' k.val) ∧
    (∀ a : Letters n, output z n a x = output z n a₀ x ↔ output z' n a y = output z' n a₀' y) := by
  refine ⟨congrArg Prod.fst h, fun k => ?_, fun k => ?_, fun a => ?_⟩
  · have e := congrFun (congrArg (fun p => p.2.1) h) k
    exact decide_eq_decide.mp e
  · have e := congrFun (congrArg (fun p => p.2.2.1) h) k
    exact decide_eq_decide.mp e
  · have e := congrFun (congrArg (fun p => p.2.2.2) h) a
    exact decide_eq_decide.mp e

/-- Forward direction: if every finite two-point pattern transfers from `z` to `z'`,
    then `EqBandAtlas z n ⊆ EqBandAtlas z' n` for every `n`. -/
theorem eqBandAtlas_of_two_recover (z : Self ho) (z' : Self ho')
    (H : ∀ (W : Set Code), W.Finite → ∀ P : Pattern (Fin 2),
      Observes Cmp z W P → Observes Cmp' z' W P) (n : ℕ) :
    EqBandAtlas z n ⊆ EqBandAtlas z' n := by
  rintro _ ⟨a₀, x, hx_lt, hout_lt, rfl⟩
  let f : Fin 2 → Set.Iio o := ![x, output z n a₀ x]
  let W : Set Code :=
    Set.range (fun a : Letters n => pureCode a.val) ∪
    Set.range (fun k : Fin (n + 1) => topCodeBare k.val)
  have hW : W.Finite := (Set.finite_range _).union (Set.finite_range _)
  let P : Pattern (Fin 2) :=
    { lt := fun i j => f i < f j
      move := fun w i j => (Alg).act (RealizeQiSource.eval Cmp z w) (f i) = f j }
  have hObs : Observes Cmp z W P := ⟨f, fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨g, hg⟩ := H W hW P hObs
  let y : Set.Iio o' := g 0
  have hpure_mem (a : Letters n) : pureCode a.val ∈ W := Or.inl ⟨a, rfl⟩
  have htop_mem (k : Fin (n + 1)) : topCodeBare k.val ∈ W := Or.inr ⟨k, rfl⟩
  have hg1 : output z' n a₀ y = g 1 := by
    have h0 := (hg.2 (pureCode a₀.val) (hpure_mem a₀) 0 1).mpr (by
      show (Alg).act (RealizeQiSource.eval Cmp z (pureCode a₀.val)) x = output z n a₀ x
      rw [eval_pureCode]; rfl)
    simpa [output, eval_pureCode] using h0
  have hy_lt : y < output z' n a₀ y := by
    rw [hg1]
    exact (hg.1 0 1).mpr hx_lt
  have hband0 (k : Fin (n + 1)) : x < γ z k.val ↔ y < γ' z' k.val := by
    rw [← topCodeBare_fixed_iff z k.val x, ← topCodeBare_fixed_iff z' k.val y]
    exact (hg.2 (topCodeBare k.val) (htop_mem k) 0 0).symm
  have hband1 (k : Fin (n + 1)) : output z n a₀ x < γ z k.val ↔ output z' n a₀ y < γ' z' k.val := by
    rw [← topCodeBare_fixed_iff z k.val (output z n a₀ x),
        ← topCodeBare_fixed_iff z' k.val (output z' n a₀ y), hg1]
    exact (hg.2 (topCodeBare k.val) (htop_mem k) 1 1).symm
  have hy_out_lt : output z' n a₀ y < γ' z' n :=
    (hband1 ⟨n, Nat.lt_succ_self n⟩).mp hout_lt
  have hfiber (a : Letters n) :
      output z n a x = output z n a₀ x ↔ output z' n a y = output z' n a₀ y := by
    rw [hg1]
    have h := (hg.2 (pureCode a.val) (hpure_mem a) 0 1).symm
    simpa [P, f, output, eval_pureCode] using h
  refine ⟨a₀, y, hy_lt, hy_out_lt, ?_⟩
  unfold eqBandSig
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext k; exact decide_eq_decide.mpr (hband0 k)
  · funext k; exact decide_eq_decide.mpr (hband1 k)
  · funext a; exact decide_eq_decide.mpr (hfiber a)

/-- Parameterized stage-`n` transfer: if `EqBandAtlas z n ⊆ EqBandAtlas z' n`, and an
    ordered two-point pattern with an edge `w₀ ∈ W` (`P.move w₀ 0 1`) is witnessed in `z`
    by `x : Fin 2 → Set.Iio o` with `x 1 < γ z n` and all `w ∈ W` having critical index
    `RealizeQiComparison.index H w ≤ n`, then `Observes Cmp' z' W P`. -/
theorem two_transfer_of_eqBandAtlas_at (H : Leveled) (z : Self ho) (z' : Self ho')
    {n : ℕ} (hAtlas : EqBandAtlas z n ⊆ EqBandAtlas z' n)
    {W : Set Code} {P : Pattern (Fin 2)} {x : Fin 2 → Set.Iio o}
    (hx : Shows Cmp z W P x) (h01 : P.lt 0 1)
    {w₀ : Code} (hw₀ : w₀ ∈ W) (hedge : P.move w₀ 0 1)
    (hx1_lt : x 1 < γ z n)
    (hidx : ∀ w ∈ W, RealizeQiComparison.index H w ≤ n) :
    Observes Cmp' z' W P := by
  have hx01 : x 0 < x 1 := (hx.1 0 1).mpr h01
  have hw0_eq : (Alg).act (RealizeQiSource.eval Cmp z w₀) (x 0) = x 1 :=
    (hx.2 w₀ hw₀ 0 1).mpr hedge
  let a₀ : Letters n := letterOf n (some w₀)
  have hout_eq : output z n a₀ (x 0) = x 1 := by
    have hm := match_core z n (some w₀) (x 0) (Or.inl (hw0_eq.trans_lt hx1_lt))
    exact hm.symm.trans hw0_eq
  have hx_lt_out : x 0 < output z n a₀ (x 0) := hout_eq.symm ▸ hx01
  have hout_lt_gn : output z n a₀ (x 0) < γ z n := hout_eq.symm ▸ hx1_lt
  obtain ⟨a₀', y, hy_lt, hy_out_lt, hsig⟩ :=
    hAtlas ⟨a₀, x 0, hx_lt_out, hout_lt_gn, rfl⟩
  obtain ⟨ha₀, hband0, hband1, hfiber⟩ := eqBandSig_components hsig
  subst ha₀
  let y₁ : Set.Iio o' := output z' n a₀ y
  have hcrit (w : Code) := RealizeQiUniversality.critical H z (universeLaws ho) w
  have hcrit' (w : Code) := RealizeQiUniversality.critical H z' (universeLaws ho') w
  refine ⟨![y, y₁], fun i j => ?_, fun w hw i j => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact iff_of_false (lt_irrefl _) (fun c => lt_irrefl _ ((hx.1 0 0).mpr c))
    · exact iff_of_true hy_lt h01
    · exact iff_of_false hy_lt.asymm (fun c => hx01.asymm ((hx.1 1 0).mpr c))
    · exact iff_of_false (lt_irrefl _) (fun c => lt_irrefl _ ((hx.1 1 1).mpr c))
  · let k : Fin (n + 1) := ⟨RealizeQiComparison.index H w, Nat.lt_succ_of_le (hidx w hw)⟩
    fin_cases i <;> fin_cases j
    · change (Alg').act (RealizeQiSource.eval Cmp' z' w) y = y ↔ P.move w 0 0
      rw [RoadRecover.fixed_iff, hcrit', ← hband0 k, ← hcrit, ← RoadRecover.fixed_iff]
      exact hx.2 w hw 0 0
    · change (Alg').act (RealizeQiSource.eval Cmp' z' w) y = y₁ ↔ P.move w 0 1
      let a : Letters n := letterOf n (some w)
      have hact' : (Alg').act (RealizeQiSource.eval Cmp' z' w) y = y₁ ↔ output z' n a y = y₁ := by
        constructor
        · intro heq
          have hm := match_core z' n (some w) y (Or.inl (heq.trans_lt hy_out_lt))
          exact hm.symm.trans heq
        · intro heq
          have hm := match_core z' n (some w) y (Or.inr (heq.trans_lt hy_out_lt))
          exact hm.trans heq
      have hact : (Alg).act (RealizeQiSource.eval Cmp z w) (x 0) = x 1 ↔ output z n a (x 0) = x 1 := by
        constructor
        · intro heq
          have hm := match_core z n (some w) (x 0) (Or.inl (heq.trans_lt hx1_lt))
          exact hm.symm.trans heq
        · intro heq
          have hm := match_core z n (some w) (x 0) (Or.inr (heq.trans_lt hx1_lt))
          exact hm.trans heq
      rw [hact', ← hfiber a, hout_eq, ← hact]
      exact hx.2 w hw 0 1
    · change (Alg').act (RealizeQiSource.eval Cmp' z' w) y₁ = y ↔ P.move w 1 0
      refine iff_of_false ?_ ?_
      · intro heq
        have hle : y₁ ≤ (Alg').act (RealizeQiSource.eval Cmp' z' w) y₁ :=
          ((Alg').act_strictMono _).le_apply
        rw [heq] at hle
        exact hy_lt.not_ge hle
      · intro hm
        have heq := (hx.2 w hw 1 0).mpr hm
        have hle : x 1 ≤ (Alg).act (RealizeQiSource.eval Cmp z w) (x 1) :=
          ((Alg).act_strictMono _).le_apply
        rw [heq] at hle
        exact hx01.not_ge hle
    · change (Alg').act (RealizeQiSource.eval Cmp' z' w) y₁ = y₁ ↔ P.move w 1 1
      rw [RoadRecover.fixed_iff, hcrit']
      have hb1 := (hband1 k).symm
      rw [hout_eq] at hb1
      rw [hb1, ← hcrit, ← RoadRecover.fixed_iff]
      exact hx.2 w hw 1 1

/-- Backward direction: if `EqBandAtlas z n ⊆ EqBandAtlas z' n` for every `n`,
    then every finite two-point pattern transfers from `z` to `z'`. -/
theorem two_recover_of_eqBandAtlas (z : Self ho) (z' : Self ho')
    (H : ∀ n, EqBandAtlas z n ⊆ EqBandAtlas z' n)
    (W : Set Code) (hW : W.Finite) (P : Pattern (Fin 2))
    (hObs : Observes Cmp z W P) :
    Observes Cmp' z' W P := by
  by_cases hno : (∀ w ∈ W, ¬ P.move w 0 1) ∧ (∀ w ∈ W, ¬ P.move w 1 0)
  · exact (two_invariant_of_no_edge z z' hW P hno.1 hno.2).mp hObs
  · by_cases h01 : P.lt 0 1
    · obtain ⟨x, hx⟩ := hObs
      have hx01 : x 0 < x 1 := (hx.1 0 1).mpr h01
      have hno10 : ∀ w ∈ W, ¬ P.move w 1 0 := fun w hw hm => by
        have heq := (hx.2 w hw 1 0).mpr hm
        have hle : x 1 ≤ (Alg).act (RealizeQiSource.eval Cmp z w) (x 1) :=
          ((Alg).act_strictMono _).le_apply
        rw [heq] at hle
        exact hx01.not_ge hle
      have hedge_ex : ∃ w₀ ∈ W, P.move w₀ 0 1 := by
        by_contra hnot
        push Not at hnot
        exact hno ⟨hnot, hno10⟩
      obtain ⟨w₀, hw₀, hedge⟩ := hedge_ex
      let L : Leveled := levelled z
      obtain ⟨k₁, hk₁⟩ := chart_cofinal z (x 1)
      let n : ℕ := max k₁ (hW.toFinset.sup (RealizeQiComparison.index L))
      have hx1_lt : x 1 < γ z n :=
        hk₁.trans_le ((RealizeAbstractTables.strict Alg z).monotone (le_max_left _ _))
      have hidx : ∀ w ∈ W, RealizeQiComparison.index L w ≤ n := fun w hw =>
        (Finset.le_sup (f := RealizeQiComparison.index L) (hW.mem_toFinset.mpr hw)).trans
          (le_max_right _ _)
      exact two_transfer_of_eqBandAtlas_at L z z' (H n) hx h01 hw₀ hedge hx1_lt hidx
    · by_cases h10 : P.lt 1 0
      · rw [← observes_swap (P := P) (z := z')]
        obtain ⟨x, hx⟩ := observes_swap.mpr hObs
        have hx01 : x 0 < x 1 := (hx.1 0 1).mpr h10
        have hno10 : ∀ w ∈ W, ¬ (swapPattern P).move w 1 0 := fun w hw hm => by
          have heq := (hx.2 w hw 1 0).mpr hm
          have hle : x 1 ≤ (Alg).act (RealizeQiSource.eval Cmp z w) (x 1) :=
            ((Alg).act_strictMono _).le_apply
          rw [heq] at hle
          exact hx01.not_ge hle
        have hedge_ex : ∃ w₀ ∈ W, (swapPattern P).move w₀ 0 1 := by
          by_contra hnot
          push Not at hnot
          exact hno ⟨hno10, hnot⟩
        obtain ⟨w₀, hw₀, hedge⟩ := hedge_ex
        let L : Leveled := levelled z
        obtain ⟨k₁, hk₁⟩ := chart_cofinal z (x 1)
        let n : ℕ := max k₁ (hW.toFinset.sup (RealizeQiComparison.index L))
        have hx1_lt : x 1 < γ z n :=
          hk₁.trans_le ((RealizeAbstractTables.strict Alg z).monotone (le_max_left _ _))
        have hidx : ∀ w ∈ W, RealizeQiComparison.index L w ≤ n := fun w hw =>
          (Finset.le_sup (f := RealizeQiComparison.index L) (hW.mem_toFinset.mpr hw)).trans
            (le_max_right _ _)
        exact two_transfer_of_eqBandAtlas_at L z z' (H n) hx h10 hw₀ hedge hx1_lt hidx
      · exact (two_invariant_of_eq z z' W P h01 h10).mp hObs

/-- **Exact finite-atlas characterization of two-point RECOVER**:
    two-point pattern transfer between `z` and `z'` (across all finite `W` and all
    `P : Pattern (Fin 2)`) holds if and only if `EqBandAtlas z n ⊆ EqBandAtlas z' n`
    for every `n : ℕ`. -/
theorem two_recover_iff_eqBandAtlas (z : Self ho) (z' : Self ho') :
    (∀ (W : Set Code), W.Finite → ∀ P : Pattern (Fin 2),
      Observes Cmp z W P → Observes Cmp' z' W P) ↔
    ∀ n, EqBandAtlas z n ⊆ EqBandAtlas z' n :=
  ⟨eqBandAtlas_of_two_recover z z', two_recover_of_eqBandAtlas z z'⟩

/-- Helper: when `sig z n x = sig z' n y` and `output z n b x < γ z n`, equality of any
    letter output `a` with `b` is preserved. -/
private theorem sigEq {z : Self ho} {z' : Self ho'} {n : ℕ}
    {x : Set.Iio o} {y : Set.Iio o'}
    (hxy : sig z n x = sig z' n y) (a b : Letters n)
    (hb : output z n b x < γ z n) :
    output z n a x = output z n b x ↔ output z' n a y = output z' n b y := by
  have hb' : output z' n b y < γ' z' n := (sigBelow z hxy b).mp hb
  constructor
  · intro heq
    have ha : output z n a x < γ z n := heq.symm ▸ hb
    have hlt1 : ¬ output z' n a y < output z' n b y := fun h =>
      (lt_irrefl (output z n b x)) (heq ▸ (sigCompare z hxy a b ha hb).mpr h)
    have hlt2 : ¬ output z' n b y < output z' n a y := fun h =>
      (lt_irrefl (output z n b x)) (heq ▸ (sigCompare z hxy b a hb ha).mpr h)
    exact le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1)
  · intro heq'
    have ha' : output z' n a y < γ' z' n := heq'.symm ▸ hb'
    have ha : output z n a x < γ z n := (sigBelow z hxy a).mpr ha'
    have hlt1 : ¬ output z n a x < output z n b x := fun h =>
      (lt_irrefl (output z' n b y)) (heq' ▸ (sigCompare z hxy a b ha hb).mp h)
    have hlt2 : ¬ output z n b x < output z n a x := fun h =>
      (lt_irrefl (output z' n b y)) (heq' ▸ (sigCompare z hxy b a hb ha).mp h)
    exact le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1)

/-- Full orbit-atlas inclusion at stage `n` implies `EqBandAtlas` inclusion at stage `n`. -/
theorem eqBandAtlas_subset_of_atlas (z : Self ho) (z' : Self ho') {n : ℕ}
    (hA : Atlas z n ⊆ Atlas z' n) :
    EqBandAtlas z n ⊆ EqBandAtlas z' n := by
  rintro _ ⟨a₀, x, hx_lt, hout_lt, rfl⟩
  obtain ⟨y, hy⟩ := hA (Set.mem_range_self x)
  have hxy : sig z n x = sig z' n y := hy.symm
  have hx_lt_gn : x < γ z n := hx_lt.trans hout_lt
  let idL : Letters n := letterOf n none
  have hid_x : output z n idL x = x :=
    (match_core z n none x (Or.inl hx_lt_gn)).symm
  have hid_lt_x : output z n idL x < γ z n := hid_x.symm ▸ hx_lt_gn
  have hid_lt_y : output z' n idL y < γ' z' n := (sigBelow z hxy idL).mp hid_lt_x
  have hid_y : output z' n idL y = y :=
    (match_core z' n none y (Or.inr hid_lt_y)).symm
  have hy_lt_gn : y < γ' z' n := hid_y ▸ hid_lt_y
  have hy_out_lt : output z' n a₀ y < γ' z' n := (sigBelow z hxy a₀).mp hout_lt
  have hy_lt : y < output z' n a₀ y :=
    calc y = output z' n idL y := hid_y.symm
      _ < output z' n a₀ y := (sigCompare z hxy idL a₀ hid_lt_x hout_lt).mp (hid_x.symm ▸ hx_lt)
  have hband0 (k : Fin (n + 1)) : x < γ z k.val ↔ y < γ' z' k.val := by
    let t : Letters n := letterOf n (some (topCodeBare k.val))
    have hx_iff : x < γ z k.val ↔ output z n t x = output z n idL x := by
      rw [← topCodeBare_fixed_iff z k.val x, hid_x]
      constructor
      · intro heq
        have hm := match_core z n (some (topCodeBare k.val)) x (Or.inl (heq.trans_lt hx_lt_gn))
        exact hm.symm.trans heq
      · intro heq
        have hm := match_core z n (some (topCodeBare k.val)) x (Or.inr (heq.trans_lt hx_lt_gn))
        exact hm.trans heq
    have hy_iff : y < γ' z' k.val ↔ output z' n t y = output z' n idL y := by
      rw [← topCodeBare_fixed_iff z' k.val y, hid_y]
      constructor
      · intro heq
        have hm := match_core z' n (some (topCodeBare k.val)) y (Or.inl (heq.trans_lt hy_lt_gn))
        exact hm.symm.trans heq
      · intro heq
        have hm := match_core z' n (some (topCodeBare k.val)) y (Or.inr (heq.trans_lt hy_lt_gn))
        exact hm.trans heq
    rw [hx_iff, hy_iff]
    exact sigEq hxy t idL hid_lt_x
  have hband1 (k : Fin (n + 1)) :
      output z n a₀ x < γ z k.val ↔ output z' n a₀ y < γ' z' k.val := by
    let c : Code := Code.comp (topCodeBare k.val) (pureCode a₀.val)
    let ct : Letters n := letterOf n (some c)
    have hcomp_x :
        (Alg).act (RealizeQiSource.eval Cmp z c) x =
          (Alg).act (RealizeQiSource.eval Cmp z (topCodeBare k.val)) (output z n a₀ x) := by
      change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z (topCodeBare k.val))
        (RealizeQiSource.eval Cmp z (pureCode a₀.val))) x = _
      rw [(Cmp).act_comp, eval_pureCode]; rfl
    have hcomp_y :
        (Alg').act (RealizeQiSource.eval Cmp' z' c) y =
          (Alg').act (RealizeQiSource.eval Cmp' z' (topCodeBare k.val)) (output z' n a₀ y) := by
      change (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' (topCodeBare k.val))
        (RealizeQiSource.eval Cmp' z' (pureCode a₀.val))) y = _
      rw [(Cmp').act_comp, eval_pureCode]; rfl
    have hx_iff : output z n a₀ x < γ z k.val ↔ output z n ct x = output z n a₀ x := by
      rw [← topCodeBare_fixed_iff z k.val (output z n a₀ x), ← hcomp_x]
      constructor
      · intro heq
        have hm := match_core z n (some c) x (Or.inl (heq.trans_lt hout_lt))
        exact hm.symm.trans heq
      · intro heq
        have hm := match_core z n (some c) x (Or.inr (heq.trans_lt hout_lt))
        exact hm.trans heq
    have hy_iff : output z' n a₀ y < γ' z' k.val ↔ output z' n ct y = output z' n a₀ y := by
      rw [← topCodeBare_fixed_iff z' k.val (output z' n a₀ y), ← hcomp_y]
      constructor
      · intro heq
        have hm := match_core z' n (some c) y (Or.inl (heq.trans_lt hy_out_lt))
        exact hm.symm.trans heq
      · intro heq
        have hm := match_core z' n (some c) y (Or.inr (heq.trans_lt hy_out_lt))
        exact hm.trans heq
    rw [hx_iff, hy_iff]
    exact sigEq hxy ct a₀ hout_lt
  refine ⟨a₀, y, hy_lt, hy_out_lt, ?_⟩
  unfold eqBandSig
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext k; exact decide_eq_decide.mpr (hband0 k)
  · funext k; exact decide_eq_decide.mpr (hband1 k)
  · funext a; exact decide_eq_decide.mpr (sigEq hxy a a₀ hout_lt)

/-- **Unconditional equality of `EqBandAtlas` through stage 5** across all strong movers
    `z, z'` at any limit ranks `o, o'`. -/
theorem eqBandAtlas_eq_through_five (z : Self ho) (z' : Self ho') {n : ℕ} (hn : n ≤ 5) :
    EqBandAtlas z n = EqBandAtlas z' n :=
  Set.Subset.antisymm
    (eqBandAtlas_subset_of_atlas z z' (atlas_eq_through_five z z' hn).subset)
    (eqBandAtlas_subset_of_atlas z' z (atlas_eq_through_five z' z hn).subset)

/-- **Unconditional transfer of every two-point pattern witnessed below `γ 5`** (with all
    codes of critical index `≤ 5`), for any two strong movers at any two limit ranks. -/
theorem two_invariant_below_gamma_five (H : Leveled) (z : Self ho) (z' : Self ho')
    {W : Set Code} (hW : W.Finite) {P : Pattern (Fin 2)} {x : Fin 2 → Set.Iio o}
    (hx : Shows Cmp z W P x)
    (hbound : ∀ i : Fin 2, x i < γ z 5)
    (hidx : ∀ w ∈ W, RealizeQiComparison.index H w ≤ 5) :
    Observes Cmp' z' W P := by
  by_cases hno : (∀ w ∈ W, ¬ P.move w 0 1) ∧ (∀ w ∈ W, ¬ P.move w 1 0)
  · exact (two_invariant_of_no_edge z z' hW P hno.1 hno.2).mp ⟨x, hx⟩
  · by_cases h01 : P.lt 0 1
    · have hx01 : x 0 < x 1 := (hx.1 0 1).mpr h01
      have hno10 : ∀ w ∈ W, ¬ P.move w 1 0 := fun w hw hm => by
        have heq := (hx.2 w hw 1 0).mpr hm
        have hle : x 1 ≤ (Alg).act (RealizeQiSource.eval Cmp z w) (x 1) :=
          ((Alg).act_strictMono _).le_apply
        rw [heq] at hle
        exact hx01.not_ge hle
      have hedge_ex : ∃ w₀ ∈ W, P.move w₀ 0 1 := by
        by_contra hnot
        push Not at hnot
        exact hno ⟨hnot, hno10⟩
      obtain ⟨w₀, hw₀, hedge⟩ := hedge_ex
      exact two_transfer_of_eqBandAtlas_at H z z'
        (eqBandAtlas_eq_through_five z z' (by decide : 5 ≤ 5)).subset
        hx h01 hw₀ hedge (hbound 1) hidx
    · by_cases h10 : P.lt 1 0
      · rw [← observes_swap (P := P) (z := z')]
        have hx' : Shows Cmp z W (swapPattern P) (x ∘ swapFin2) := shows_swap.mpr hx
        have hx01 : (x ∘ swapFin2) 0 < (x ∘ swapFin2) 1 := (hx'.1 0 1).mpr h10
        have hno10 : ∀ w ∈ W, ¬ (swapPattern P).move w 1 0 := fun w hw hm => by
          have heq := (hx'.2 w hw 1 0).mpr hm
          have hle : (x ∘ swapFin2) 1 ≤ (Alg).act (RealizeQiSource.eval Cmp z w) ((x ∘ swapFin2) 1) :=
            ((Alg).act_strictMono _).le_apply
          rw [heq] at hle
          exact hx01.not_ge hle
        have hedge_ex : ∃ w₀ ∈ W, (swapPattern P).move w₀ 0 1 := by
          by_contra hnot
          push Not at hnot
          exact hno ⟨hno10, hnot⟩
        obtain ⟨w₀, hw₀, hedge⟩ := hedge_ex
        exact two_transfer_of_eqBandAtlas_at H z z'
          (eqBandAtlas_eq_through_five z z' (by decide : 5 ≤ 5)).subset
          hx' h10 hw₀ hedge (hbound 0) hidx
      · exact (two_invariant_of_eq z z' W P h01 h10).mp ⟨x, hx⟩

/-- **Exact reduction of two-point RECOVER to stage 6 and above**:
    full two-point pattern transfer between `z` and `z'` holds if and only if
    `∀ n, 6 ≤ n → EqBandAtlas z n ⊆ EqBandAtlas z' n`. -/
theorem two_recover_iff_from_six (z : Self ho) (z' : Self ho') :
    (∀ (W : Set Code), W.Finite → ∀ P : Pattern (Fin 2),
      Observes Cmp z W P → Observes Cmp' z' W P) ↔
    ∀ n, 6 ≤ n → EqBandAtlas z n ⊆ EqBandAtlas z' n := by
  rw [two_recover_iff_eqBandAtlas]
  constructor
  · exact fun h n _ => h n
  · intro h n
    by_cases hn : n ≤ 5
    · exact (eqBandAtlas_eq_through_five z z' hn).subset
    · exact h n (by omega)

end EqBandAtlasSection

/-! ## Section 5. Axiom Audit -/

#print axioms two_invariant_of_eq
#print axioms two_no_edge_iff_ordered
#print axioms two_invariant_of_no_edge
#print axioms two_invariant_singleton
#print axioms two_not_named_witness
#print axioms eqBandAtlas_of_two_recover
#print axioms two_transfer_of_eqBandAtlas_at
#print axioms two_recover_of_eqBandAtlas
#print axioms two_recover_iff_eqBandAtlas
#print axioms eqBandAtlas_subset_of_atlas
#print axioms eqBandAtlas_eq_through_five
#print axioms two_invariant_below_gamma_five
#print axioms two_recover_iff_from_six

end LogicUnity.CrossRepo.GeminiRecoverTwoPoints
