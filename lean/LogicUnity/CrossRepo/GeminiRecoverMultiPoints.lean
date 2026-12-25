import LogicUnity.CrossRepo.GeminiRecoverTwoPoints
import Mathlib.Algebra.Order.Field.Rat

/-!
# RECOVER for Unrelated Movers on Three or More Points (`Fin k` / Arbitrary Finite `I`)

Advances Row 12 of `BLOCKED-OPUS56.md` (Queue target `RECOVER` in `ROADMAP.md`,
open row "three or more points, for movers not related in this way" in `OPEN-TARGETS.md` §7).

## Main Results (all Lean-checked, zero `sorry`, standard axioms only)

1. **Unconditional Multi-Point Invariance for No-Edge Patterns (`∀ [Finite I]`)**:
   - `fin_no_edge_iff`: exact mover-independent characterization of `Observes z W P`
     for any finite `I`, any finite `W : Set Code`, and any `P : Pattern I` with no
     cross-point move edges (`∀ w ∈ W, ∀ i j, P.lt i j ∨ P.lt j i → ¬ P.move w i j`).
   - `fin_invariant_of_no_edge`: `Observes z W P ↔ Observes z' W P` holds unconditionally
     for all strong movers `z, z'` at any limit ranks `o, o'`.
2. **Unconditional Multi-Point Invariance for Every Single-Code Set `W = {w}` (`∀ [Finite I]`)**:
   - `critGrid`: lexicographic order-embedding of `ℕ × ℕ` into `[crit g, o)` with
     `act g (critGrid g r k) = critGrid g (r + 1) k`.
   - `embed_moved_chain`: every finite order-preserving strictly-increasing partial injection
     embeds into `(ℕ × ℕ, <ₗₑₓ)` with `(r, k) ↦ (r + 1, k)`.
   - `fin_singleton_iff` and `fin_invariant_singleton`: for EVERY finite `I`, EVERY single
     code `w : Code` (arbitrary depth, no stage bound), and EVERY `P : Pattern I`,
     `Observes z {w} P ↔ Observes z' {w} P` holds unconditionally for all strong movers
     `z, z'` at any limit ranks `o, o'` (and does not even require `Leveled`).
3. **Unconditional Single-Orbit Multi-Point Transfer Below `γ 5` (`∀ [Finite I]`)**:
   - `fin_singleOrbit_transfer_of_atlas`: if `Atlas z n ⊆ Atlas z' n`, any finite `I`-pattern
     witnessed below `γ z n` in the forward orbit of a single root point `x r` (covering all
     chains, forks/stars, out-trees, and single-source DAGs) transfers to `z'`.
   - `fin_singleOrbit_invariant_below_gamma_five`: unconditional transfer for `n = 5` across
     all strong movers `z, z'` at any limit ranks `o, o'`.
4. **Three-Point Pairwise-Comparison Atlas (`PairCmpAtlas z n`)**:
   - `pairCmpAtlas_of_three_recover`, `pairCmpAtlas_subset_of_atlas`,
     `pairCmpAtlas_eq_through_five`, and `two_recover_of_three_recover`: exact pairwise
     output-comparison signatures captured by `Fin 3` patterns beyond `Fin 2`'s `EqBandAtlas`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverMultiPoints

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas DotRecoverFullActualOrbitIff GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints
open scoped Classical

universe u v w

/-! ## Section 1. Strict Weak Order Quotient and No-Edge Multi-Point Invariance -/

section NoEdge

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma Alg

/-- Strict weak order predicate on `P.lt`. -/
def IsStrictWeakOrder {I : Type w} (R : I → I → Prop) : Prop :=
  (∀ i, ¬ R i i) ∧
  (∀ i j, R i j → ¬ R j i) ∧
  (∀ i j k, R i j → R j k → R i k) ∧
  (∀ i j k, ¬ R i j → ¬ R j i → (R i k ↔ R j k))

/-- Rank of an element in a finite strict weak order: number of strictly smaller elements. -/
noncomputable def swoRank {I : Type w} [Fintype I] (R : I → I → Prop) (i : I) : ℕ :=
  (Finset.univ.filter (fun j => R j i)).card

theorem swoRank_lt_of_rel {I : Type w} [Fintype I] {R : I → I → Prop}
    (hR : IsStrictWeakOrder R) {i j : I} (hij : R i j) :
    swoRank R i < swoRank R j := by
  unfold swoRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun k hk => ?_, fun heq => ?_⟩
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ k, hR.2.2.1 k i j hk.2 hij⟩
  · have hi : i ∈ Finset.univ.filter (fun k => R k j) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, hij⟩
    rw [← heq, Finset.mem_filter] at hi
    exact hR.1 i hi.2

theorem swoRank_eq_of_incomp {I : Type w} [Fintype I] {R : I → I → Prop}
    (hR : IsStrictWeakOrder R) {i j : I} (hij : ¬ R i j) (hji : ¬ R j i) :
    swoRank R i = swoRank R j := by
  unfold swoRank
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hki
    by_contra hkj
    by_cases hjk : R j k
    · exact hji (hR.2.2.1 j k i hjk hki)
    · have := (hR.2.2.2 j k i hjk hkj).mp
      have := (hR.2.2.2 k j i hkj hjk).mp hki
      exact hji this
  · intro hkj
    by_contra hki
    by_cases hik : R i k
    · exact hij (hR.2.2.1 i k j hik hkj)
    · exact hij ((hR.2.2.2 k i j hki hik).mp hkj)

theorem swoRank_lt_iff {I : Type w} [Fintype I] {R : I → I → Prop}
    (hR : IsStrictWeakOrder R) (i j : I) :
    swoRank R i < swoRank R j ↔ R i j := by
  constructor
  · intro hlt
    by_contra hij
    by_cases hji : R j i
    · exact hlt.asymm (swoRank_lt_of_rel hR hji)
    · exact hlt.ne (swoRank_eq_of_incomp hR hij hji)
  · exact swoRank_lt_of_rel hR

theorem swoRank_eq_iff {I : Type w} [Fintype I] {R : I → I → Prop}
    (hR : IsStrictWeakOrder R) (i j : I) :
    swoRank R i = swoRank R j ↔ ¬ R i j ∧ ¬ R j i := by
  constructor
  · intro heq
    exact ⟨fun h => (swoRank_lt_of_rel hR h).ne heq,
           fun h => (swoRank_lt_of_rel hR h).ne' heq⟩
  · rintro ⟨h1, h2⟩
    exact swoRank_eq_of_incomp hR h1 h2

/-- Inductive construction of a strictly increasing sequence of points in bands `m : ℕ → ℕ`
    avoiding all `W`-images of earlier points. -/
private noncomputable def buildNoEdgeAux (z : Self ho) {W : Set Code} (hW : W.Finite)
    (m : ℕ → ℕ) (hm : Monotone m) :
    (t : ℕ) → { f : Fin t → ℕ //
      (∀ i j : Fin t, i < j → bandStep z (m i.val) (f i) < bandStep z (m j.val) (f j)) ∧
      (∀ i j : Fin t, i < j → ∀ w ∈ W,
        (Alg).act (RealizeQiSource.eval Cmp z w) (bandStep z (m i.val) (f i)) ≠
          bandStep z (m j.val) (f j)) }
  | 0 => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | t + 1 =>
    let prev := buildNoEdgeAux z hW m hm t
    let f := prev.1
    let hord := prev.2.1
    let havoid := prev.2.2
    let K : ℕ := Finset.univ.sup (fun i : Fin t => f i + 1)
    let bad : Set (Set.Iio o) :=
      ⋃ i : Fin t, (fun w => (Alg).act (RealizeQiSource.eval Cmp z w)
        (bandStep z (m i.val) (f i))) '' W
    have hbad_fin : bad.Finite := Set.finite_iUnion fun _ => hW.image _
    let seq : ℕ → Set.Iio o := fun k => bandStep z (m t) (K + k)
    have hseq_inj : Function.Injective seq :=
      (bandStep_strictMono z (m t)).injective.comp (fun _ _ h => Nat.add_left_cancel h)
    have hseq_inf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
    let hk₀_ne : ∃ y, y ∈ Set.range seq \ bad := (hseq_inf.sdiff hbad_fin).nonempty
    let k₀ : Set.Iio o := Classical.choose hk₀_ne
    let hk₀_spec := Classical.choose_spec hk₀_ne
    let r₀ : ℕ := Classical.choose hk₀_spec.1
    let hr₀_eq : seq r₀ = k₀ := Classical.choose_spec hk₀_spec.1
    let f' : Fin (t + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) f (K + r₀)
    have hf'_last : f' (Fin.last t) = K + r₀ := Fin.snoc_last (α := fun _ => ℕ) (K + r₀) f
    have hf'_cast (i : Fin t) : f' i.castSucc = f i := Fin.snoc_castSucc (α := fun _ => ℕ) (K + r₀) f i
    have hlt_last (i : Fin t) :
        bandStep z (m i.val) (f i) < bandStep z (m t) (K + r₀) := by
      have hmi : m i.val ≤ m t := hm (Nat.le_of_lt i.isLt)
      rcases lt_or_eq_of_le hmi with hlt | heq
      · have h1 : bandStep z (m i.val) (f i) < γ z (m i.val) := bandStep_lt_gamma z (m i.val) (f i)
        have h2 : γ z (m i.val) ≤ bandBase z (m t) := by
          cases hmt : m t with
          | zero => omega
          | succ s =>
            exact (RealizeAbstractTables.strict Alg z).monotone (by omega)
        have h3 : bandBase z (m t) ≤ bandStep z (m t) (K + r₀) :=
          (bandStep_strictMono z (m t)).monotone (Nat.zero_le _)
        exact h1.trans_le (h2.trans h3)
      · rw [heq]
        have hfk : f i < K + r₀ := by
          have hle : f i + 1 ≤ K := Finset.le_sup (f := fun j : Fin t => f j + 1) (Finset.mem_univ i)
          omega
        exact bandStep_strictMono z (m t) hfk
    have havoid_last (i : Fin t) (w : Code) (hw : w ∈ W) :
        (Alg).act (RealizeQiSource.eval Cmp z w) (bandStep z (m i.val) (f i)) ≠
          bandStep z (m t) (K + r₀) := by
      intro heq
      apply hk₀_spec.2
      change k₀ ∈ bad
      rw [← hr₀_eq]
      exact Set.mem_iUnion.mpr ⟨i, ⟨w, hw, heq⟩⟩
    ⟨f',
     fun i j hij => by
       refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j hij
       · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_) i hij
         simp only [Fin.val_castSucc, Fin.val_last, hf'_cast, hf'_last]
         exact hlt_last i'
       · refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun i' h => ?_) i hij
         simp only [Fin.val_castSucc, hf'_cast]
         exact hord i' j' (Fin.castSucc_lt_castSucc_iff.mp h),
     fun i j hij w hw => by
       refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j hij
       · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_) i hij
         simp only [Fin.val_castSucc, Fin.val_last, hf'_cast, hf'_last]
         exact havoid_last i' w hw
       · refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun i' h => ?_) i hij
         simp only [Fin.val_castSucc, hf'_cast]
         exact havoid i' j' (Fin.castSucc_lt_castSucc_iff.mp h) w hw⟩

/-- **Exact mover-independent characterization of no-edge multi-point patterns** (for any
    finite `I` and any finite `W : Set Code`). -/
theorem fin_no_edge_iff {I : Type w} [Fintype I] (H : Leveled) (z : Self ho)
    {W : Set Code} (hW : W.Finite) (P : Pattern I)
    (hno : ∀ w ∈ W, ∀ i j : I, P.lt i j ∨ P.lt j i → ¬ P.move w i j) :
    Observes Cmp z W P ↔
      IsStrictWeakOrder P.lt ∧
      (∀ w ∈ W, ∀ i j : I, ¬ P.lt i j → ¬ P.lt j i →
        (P.move w i j ↔ P.move w i i) ∧ (P.move w i i ↔ P.move w j j)) ∧
      ∃ m : I → ℕ,
        (∀ i j : I, P.lt i j → m i ≤ m j) ∧
        (∀ i j : I, ¬ P.lt i j → ¬ P.lt j i → m i = m j) ∧
        (∀ w ∈ W, ∀ i : I, P.move w i i ↔ m i ≤ RealizeQiComparison.index H w) := by
  have crit (w : Code) := RealizeQiUniversality.critical H z (universeLaws ho) w
  have mono := RealizeAbstractTables.strict Alg z
  constructor
  · rintro ⟨x, hx⟩
    have hlt_iff (i j : I) : x i < x j ↔ P.lt i j := hx.1 i j
    have heq_of_incomp {i j : I} (h1 : ¬ P.lt i j) (h2 : ¬ P.lt j i) : x i = x j :=
      le_antisymm (not_lt.mp (fun h => h2 ((hlt_iff j i).mp h)))
                  (not_lt.mp (fun h => h1 ((hlt_iff i j).mp h)))
    have hswo : IsStrictWeakOrder P.lt := by
      refine ⟨fun i h => lt_irrefl _ ((hlt_iff i i).mpr h),
              fun i j hij hji => ((hlt_iff i j).mpr hij).asymm ((hlt_iff j i).mpr hji),
              fun i j k hij hjk => (hlt_iff i k).mp (((hlt_iff i j).mpr hij).trans ((hlt_iff j k).mpr hjk)),
              fun i j k h1 h2 => ?_⟩
      have heq := heq_of_incomp h1 h2
      rw [← hlt_iff i k, ← hlt_iff j k, heq]
    have hcong : ∀ w ∈ W, ∀ i j : I, ¬ P.lt i j → ¬ P.lt j i →
        (P.move w i j ↔ P.move w i i) ∧ (P.move w i i ↔ P.move w j j) := by
      intro w hw i j h1 h2
      have heq := heq_of_incomp h1 h2
      rw [← hx.2 w hw i j, ← hx.2 w hw i i, ← hx.2 w hw j j, heq]
      exact ⟨Iff.rfl, Iff.rfl⟩
    let m : I → ℕ := fun i => Nat.find (chart_cofinal z (x i))
    refine ⟨hswo, hcong, m, fun i j hij => ?_, fun i j h1 h2 => ?_, fun w hw i => ?_⟩
    · exact Nat.find_min' (chart_cofinal z (x i))
        (((hlt_iff i j).mpr hij).trans (Nat.find_spec (chart_cofinal z (x j))))
    · have heq := heq_of_incomp h1 h2
      show Nat.find (chart_cofinal z (x i)) = Nat.find (chart_cofinal z (x j))
      simp only [heq]
    · rw [← hx.2 w hw i i, RoadRecover.fixed_iff, crit, Nat.find_le_iff]
      exact ⟨fun l => ⟨_, le_rfl, l⟩, fun ⟨n, l, hi⟩ => hi.trans_le (mono.monotone l)⟩
  · rintro ⟨hswo, hcong, m, hm_lt, hm_eq, hm_band⟩
    let N : ℕ := Fintype.card I
    have hrk_lt (i : I) : swoRank P.lt i < N := by
      unfold swoRank N
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hi : i ∈ Finset.univ.filter (fun j => P.lt j i) := by
        rw [heq]; exact Finset.mem_univ i
      exact hswo.1 i (Finset.mem_filter.mp hi).2
    -- Define a monotone band function `mNat : ℕ → ℕ` extending `m` on `range (swoRank P.lt)`.
    let mNat : ℕ → ℕ := fun t =>
      (Finset.univ.filter (fun i : I => swoRank P.lt i ≤ t)).sup m
    have hmNat_mono : Monotone mNat := fun a b hab =>
      Finset.sup_mono (fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ i, hi.2.trans hab⟩)
    have hmNat_eq (i : I) : mNat (swoRank P.lt i) = m i := by
      apply le_antisymm
      · apply Finset.sup_le
        intro j hj
        rw [Finset.mem_filter] at hj
        rcases lt_or_eq_of_le hj.2 with hlt | heq
        · exact hm_lt j i ((swoRank_lt_iff hswo j i).mp hlt)
        · have hin := (swoRank_eq_iff hswo j i).mp heq
          exact (hm_eq j i hin.1 hin.2).le
      · exact Finset.le_sup (f := m) (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, le_rfl⟩)
    let built := buildNoEdgeAux z hW mNat hmNat_mono N
    let f := built.1
    let x : I → Set.Iio o := fun i =>
      bandStep z (mNat (swoRank P.lt i)) (f ⟨swoRank P.lt i, hrk_lt i⟩)
    refine ⟨x, fun i j => ?_, fun w hw i j => ?_⟩
    · constructor
      · intro hxij
        by_contra hnot
        by_cases hji : P.lt j i
        · have hlt := built.2.1 ⟨swoRank P.lt j, hrk_lt j⟩ ⟨swoRank P.lt i, hrk_lt i⟩
            ((swoRank_lt_iff hswo j i).mpr hji)
          exact hxij.asymm hlt
        · have heq : swoRank P.lt i = swoRank P.lt j :=
            (swoRank_eq_iff hswo i j).mpr ⟨hnot, hji⟩
          have hxeq : x i = x j := by
            show bandStep z (mNat (swoRank P.lt i)) (f ⟨swoRank P.lt i, hrk_lt i⟩) =
                 bandStep z (mNat (swoRank P.lt j)) (f ⟨swoRank P.lt j, hrk_lt j⟩)
            simp only [heq]
          exact hxij.ne hxeq
      · intro hij
        exact built.2.1 ⟨swoRank P.lt i, hrk_lt i⟩ ⟨swoRank P.lt j, hrk_lt j⟩
          ((swoRank_lt_iff hswo i j).mpr hij)
    · by_cases hij : P.lt i j
      · refine iff_of_false ?_ (hno w hw i j (Or.inl hij))
        exact built.2.2 ⟨swoRank P.lt i, hrk_lt i⟩ ⟨swoRank P.lt j, hrk_lt j⟩
          ((swoRank_lt_iff hswo i j).mpr hij) w hw
      · by_cases hji : P.lt j i
        · refine iff_of_false ?_ (hno w hw i j (Or.inr hji))
          intro heq
          have hxj_lt : x j < x i :=
            built.2.1 ⟨swoRank P.lt j, hrk_lt j⟩ ⟨swoRank P.lt i, hrk_lt i⟩
              ((swoRank_lt_iff hswo j i).mpr hji)
          have hle : x i ≤ (Alg).act (RealizeQiSource.eval Cmp z w) (x i) :=
            ((Alg).act_strictMono _).le_apply
          rw [heq] at hle
          exact hxj_lt.not_ge hle
        · have hrkeq : swoRank P.lt i = swoRank P.lt j :=
            (swoRank_eq_iff hswo i j).mpr ⟨hij, hji⟩
          have hxeq : x i = x j := by
            show bandStep z (mNat (swoRank P.lt i)) (f ⟨swoRank P.lt i, hrk_lt i⟩) =
                 bandStep z (mNat (swoRank P.lt j)) (f ⟨swoRank P.lt j, hrk_lt j⟩)
            simp only [hrkeq]
          rw [← hxeq, RoadRecover.fixed_iff, crit]
          change bandStep z (mNat (swoRank P.lt i)) (f ⟨swoRank P.lt i, hrk_lt i⟩) <
              γ z (RealizeQiComparison.index H w) ↔ P.move w i j
          rw [bandStep_band, hmNat_eq i, ← hm_band w hw i, (hcong w hw i j hij hji).1]

/-- **Unconditional multi-point invariance for no-edge patterns (`∀ [Finite I]`)**:
    for any finite `I`, any finite `W : Set Code`, and any `P : Pattern I` with no cross-point
    move edges, `Observes z W P ↔ Observes z' W P` holds across all strong movers `z, z'` at
    any limit ranks `o, o'`. -/
theorem fin_invariant_of_no_edge {I : Type w} [Finite I] (z : Self ho) (z' : Self ho')
    {W : Set Code} (hW : W.Finite) (P : Pattern I)
    (hno : ∀ w ∈ W, ∀ i j : I, P.lt i j ∨ P.lt j i → ¬ P.move w i j) :
    Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P := by
  haveI : Fintype I := Fintype.ofFinite I
  exact (fin_no_edge_iff (levelled z) z hW P hno).trans
    (fin_no_edge_iff (levelled z) z' hW P hno).symm

end NoEdge

/-! ## Section 2. Arbitrary Finite `I` Invariance for Every Single Code `W = {w}` -/

section SingletonCode

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- For any mover `g : Self ho`, `act g (crit g)` is a limit ordinal (being `crit (app g g)`). -/
theorem act_crit_prelimit (g : Self ho) :
    IsSuccPrelimit ((Alg).act g ((Alg).crit g)).val := by
  rw [← (Alg).crit_app g g]
  exact Strong.prelimit ((Alg).app g g).prop

/-- Strictly increasing `ℕ`-sequence inside `[crit g, act g (crit g))`. -/
private noncomputable def critGridBaseAux (g : Self ho) :
    ℕ → { x : Set.Iio o // (Alg).crit g ≤ x ∧ x < (Alg).act g ((Alg).crit g) }
  | 0 => ⟨(Alg).crit g, le_rfl, (Alg).crit_lt g⟩
  | k + 1 =>
    let prev := critGridBaseAux g k
    let hlim := act_crit_prelimit g
    ⟨⟨succ prev.1.val, (hlim.succ_lt prev.2.2).trans ((Alg).act g ((Alg).crit g)).prop⟩,
     prev.2.1.trans (lt_succ prev.1.val).le,
     hlim.succ_lt prev.2.2⟩

/-- Lexicographic `ℕ × ℕ` grid inside `[crit g, o)` with `act g (critGrid g r k) = critGrid g (r+1) k`. -/
noncomputable def critGrid (g : Self ho) (r k : ℕ) : Set.Iio o :=
  ((Alg).act g)^[r] (critGridBaseAux g k).1

theorem critGridBase_strictMono (g : Self ho) :
    StrictMono (fun k => (critGridBaseAux g k).1) :=
  strictMono_nat_of_lt_succ fun k => lt_succ (critGridBaseAux g k).1.val

theorem critGrid_ge_crit (g : Self ho) (r k : ℕ) : (Alg).crit g ≤ critGrid g r k := by
  induction r with
  | zero => exact (critGridBaseAux g k).2.1
  | succ r ih =>
    unfold critGrid at ih ⊢
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Alg).act_strictMono g).le_apply

theorem critGrid_act (g : Self ho) (r k : ℕ) :
    (Alg).act g (critGrid g r k) = critGrid g (r + 1) k := by
  unfold critGrid
  rw [Function.iterate_succ_apply']

private theorem act_iterate_strictMono (g : Self ho) (r : ℕ) :
    StrictMono (((Alg).act g)^[r]) := by
  induction r with
  | zero => exact strictMono_id
  | succ r ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (Alg).act_strictMono g (ih hab)

private theorem act_iterate_le_self (g : Self ho) (d : ℕ) (x : Set.Iio o) :
    x ≤ ((Alg).act g)^[d] x := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Alg).act_strictMono g).le_apply

/-- Exact lexicographic order characterization of `critGrid`. -/
theorem critGrid_lt_iff (g : Self ho) (r₁ k₁ r₂ k₂ : ℕ) :
    critGrid g r₁ k₁ < critGrid g r₂ k₂ ↔ r₁ < r₂ ∨ (r₁ = r₂ ∧ k₁ < k₂) := by
  have hlt_of_r : ∀ {a b : ℕ} (hab : a < b) (ka kb : ℕ),
      critGrid g a ka < critGrid g b kb := by
    intro a b hab ka kb
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    unfold critGrid
    rw [Function.iterate_add_apply]
    apply act_iterate_strictMono g a
    have h1 : (critGridBaseAux g ka).1 < (Alg).act g ((Alg).crit g) :=
      (critGridBaseAux g ka).2.2
    have h2 : (Alg).act g ((Alg).crit g) ≤ (Alg).act g (critGridBaseAux g kb).1 :=
      ((Alg).act_strictMono g).monotone (critGridBaseAux g kb).2.1
    have h3 : (Alg).act g (critGridBaseAux g kb).1 ≤
        ((Alg).act g)^[d + 1] (critGridBaseAux g kb).1 := by
      rw [Function.iterate_succ_apply]
      exact act_iterate_le_self g d _
    exact h1.trans_le (h2.trans h3)
  constructor
  · intro h
    rcases lt_trichotomy r₁ r₂ with hr | rfl | hr
    · exact Or.inl hr
    · refine Or.inr ⟨rfl, ?_⟩
      exact (critGridBase_strictMono g).lt_iff_lt.mp ((act_iterate_strictMono g r₁).lt_iff_lt.mp h)
    · exact absurd (hlt_of_r hr k₂ k₁) h.asymm
  · rintro (hr | ⟨rfl, hk⟩)
    · exact hlt_of_r hr k₁ k₂
    · exact act_iterate_strictMono g r₁ (critGridBase_strictMono g hk)

/-- Strict lexicographic order on `ℕ × ℚ`. -/
private def lexLT (a b : ℕ × ℚ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private theorem lexLT_irrefl (a : ℕ × ℚ) : ¬ lexLT a a := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem lexLT_trans {a b c : ℕ × ℚ} (h1 : lexLT a b) (h2 : lexLT b c) : lexLT a c := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

private theorem lexLT_asymm {a b : ℕ × ℚ} (h : lexLT a b) : ¬ lexLT b a :=
  fun h' => lexLT_irrefl a (lexLT_trans h h')

private theorem lexLT_trichotomy (a b : ℕ × ℚ) : lexLT a b ∨ a = b ∨ lexLT b a := by
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

private theorem lexLT_shift {a b : ℕ × ℚ} (h : lexLT a b) :
    lexLT (a.1 + 1, a.2) (b.1 + 1, b.2) := by
  rcases h with h1 | ⟨e1, h2⟩
  · exact Or.inl (Nat.add_lt_add_right h1 1)
  · exact Or.inr ⟨congrArg (· + 1) e1, h2⟩

/-- Between any two elements `a <ₗₑₓ b` in `ℕ × ℚ`, there is an element avoiding any finite set `B`. -/
private theorem exists_lex_between_avoid {a b : ℕ × ℚ} (hab : lexLT a b)
    {B : Set (ℕ × ℚ)} (hB : B.Finite) :
    ∃ u : ℕ × ℚ, lexLT a u ∧ lexLT u b ∧ u ∉ B := by
  rcases hab with h1 | ⟨heq, h2⟩
  · let seq : ℕ → ℕ × ℚ := fun k => (a.1, a.2 + (k : ℚ) + 1)
    have hinj : Function.Injective seq := by
      intro k₁ k₂ h
      have h2 := congrArg Prod.snd h
      dsimp [seq] at h2
      have h3 : (k₁ : ℚ) = (k₂ : ℚ) := by linarith
      exact Nat.cast_injective h3
    obtain ⟨u, ⟨k, rfl⟩, huB⟩ := ((Set.infinite_range_of_injective hinj).sdiff hB).nonempty
    refine ⟨seq k, Or.inr ⟨rfl, ?_⟩, Or.inl h1, huB⟩
    dsimp [seq]
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    linarith
  · let seq : ℕ → ℕ × ℚ := fun k => (a.1, a.2 + (b.2 - a.2) / ((k : ℚ) + 2))
    have hpos : (0 : ℚ) < b.2 - a.2 := sub_pos.mpr h2
    have hinj : Function.Injective seq := by
      intro k₁ k₂ h
      have hs := congrArg Prod.snd h
      dsimp [seq] at hs
      have hd1 : (0 : ℚ) < (k₁ : ℚ) + 2 := by positivity
      have hd2 : (0 : ℚ) < (k₂ : ℚ) + 2 := by positivity
      have heq_div : (b.2 - a.2) / ((k₁ : ℚ) + 2) = (b.2 - a.2) / ((k₂ : ℚ) + 2) := by linarith
      have hmul : (b.2 - a.2) * ((k₂ : ℚ) + 2) = (b.2 - a.2) * ((k₁ : ℚ) + 2) := by
        have := (div_eq_div_iff hd1.ne' hd2.ne').mp heq_div
        exact this
      have hk : (k₂ : ℚ) + 2 = (k₁ : ℚ) + 2 := mul_left_cancel₀ hpos.ne' hmul
      have hk' : (k₁ : ℚ) = (k₂ : ℚ) := by linarith
      exact Nat.cast_injective hk'
    obtain ⟨u, ⟨k, rfl⟩, huB⟩ := ((Set.infinite_range_of_injective hinj).sdiff hB).nonempty
    refine ⟨seq k, Or.inr ⟨rfl, ?_⟩, Or.inr ⟨heq, ?_⟩, huB⟩
    · dsimp [seq]
      have hd : (0 : ℚ) < (k : ℚ) + 2 := by positivity
      have : (0 : ℚ) < (b.2 - a.2) / ((k : ℚ) + 2) := div_pos hpos hd
      linarith
    · dsimp [seq]
      have hd : (1 : ℚ) < (k : ℚ) + 2 := by
        have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
        linarith
      have hlt : (b.2 - a.2) / ((k : ℚ) + 2) < b.2 - a.2 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith

private theorem exists_lex_max_of_list :
    ∀ (l : List (ℕ × ℚ)), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, x = m ∨ lexLT x m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by simp at hx; exact Or.inl hx⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_lex_max_of_list (b :: t) (List.cons_ne_nil _ _)
    rcases lexLT_trichotomy a m with hlt | rfl | hgt
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr hlt
      · exact hmax x hx'
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact hmax x hx'
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · rcases hmax x hx' with rfl | hxm
        · exact Or.inr hgt
        · exact Or.inr (lexLT_trans hxm hgt)

private theorem exists_lex_min_of_list :
    ∀ (l : List (ℕ × ℚ)), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, m = x ∨ lexLT m x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by simp at hx; exact Or.inl hx.symm⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_lex_min_of_list (b :: t) (List.cons_ne_nil _ _)
    rcases lexLT_trichotomy a m with hlt | rfl | hgt
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · rcases hmin x hx' with rfl | hmx
        · exact Or.inr hlt
        · exact Or.inr (lexLT_trans hlt hmx)
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact hmin x hx'
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr hgt
      · exact hmin x hx'

/-- Inductive embedding of the first `t ≤ m` vertices of a finite order-preserving
    strictly-increasing partial injection `E` on `Fin m` into `(ℕ × ℚ, lexLT)`. -/
private theorem embed_moved_chain_aux {m : ℕ} (E : Fin m → Fin m → Prop)
    (h_inc : ∀ i j, E i j → i < j)
    (h_fun : ∀ i j₁ j₂, E i j₁ → E i j₂ → j₁ = j₂)
    (h_mono : ∀ i₁ i₂ j₁ j₂, E i₁ j₁ → E i₂ j₂ → i₁ < i₂ → j₁ < j₂) :
    ∀ t (ht : t ≤ m),
      ∃ pt : Fin t → ℕ × ℚ,
        (∀ i j : Fin t, i < j → lexLT (pt i) (pt j)) ∧
        (∀ i j : Fin t, ((pt i).1 + 1, (pt i).2) = pt j ↔
          E ⟨i.val, lt_of_lt_of_le i.isLt ht⟩ ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) ∧
        (∀ (i p : Fin t) (j' : Fin m), t ≤ j'.val →
          E ⟨p.val, lt_of_lt_of_le p.isLt ht⟩ j' →
          lexLT (pt i) ((pt p).1 + 1, (pt p).2)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro ht
    obtain ⟨pt, hord, hedge, hclear⟩ := ih (Nat.le_of_succ_le ht)
    have htm : t < m := ht
    let tFin : Fin m := ⟨t, htm⟩
    have hchoose_u : ∃ u : ℕ × ℚ,
        (∀ i : Fin t, lexLT (pt i) u) ∧
        (∀ i : Fin t, ((pt i).1 + 1, (pt i).2) = u ↔
          E ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le ht)⟩ tFin) ∧
        (∀ (p : Fin t) (j' : Fin m), t + 1 ≤ j'.val →
          E ⟨p.val, lt_of_lt_of_le p.isLt (Nat.le_of_succ_le ht)⟩ j' →
          lexLT u ((pt p).1 + 1, (pt p).2)) := by
      by_cases hpre : ∃ p : Fin t, E ⟨p.val, lt_of_lt_of_le p.isLt (Nat.le_of_succ_le ht)⟩ tFin
      · obtain ⟨p, hp⟩ := hpre
        refine ⟨((pt p).1 + 1, (pt p).2),
                fun i => hclear i p tFin le_rfl hp,
                fun i => ?_,
                fun p' j' hj' hp' => ?_⟩
        · constructor
          · intro heq
            have hpteq : pt i = pt p := by
              have h1 : (pt i).1 + 1 = (pt p).1 + 1 := (Prod.mk.inj heq).1
              have h2 : (pt i).2 = (pt p).2 := (Prod.mk.inj heq).2
              exact Prod.ext (Nat.add_right_cancel h1) h2
            have hieq : i = p := by
              rcases lt_trichotomy i p with hlt | rfl | hgt
              · exact absurd hpteq (fun h => lexLT_irrefl _ (h ▸ hord i p hlt))
              · rfl
              · exact absurd hpteq.symm (fun h => lexLT_irrefl _ (h ▸ hord p i hgt))
            subst hieq
            exact hp
          · intro hi
            have hieq : i = p := by
              rcases lt_trichotomy i p with hlt | rfl | hgt
              · exact absurd (h_mono _ _ _ _ hi hp hlt) (lt_irrefl _)
              · rfl
              · exact absurd (h_mono _ _ _ _ hp hi hgt) (lt_irrefl _)
            subst hieq
            rfl
        · have hpp' : p < p' := by
            rcases lt_trichotomy p p' with hlt | rfl | hgt
            · exact hlt
            · have heq := h_fun _ _ _ hp hp'
              have : t = j'.val := congrArg Fin.val heq
              omega
            · have hlt := h_mono _ _ _ _ hp' hp hgt
              have : j'.val < t := hlt
              omega
          exact lexLT_shift (hord p p' hpp')
      · push Not at hpre
        -- `tFin` has no preimage in `Fin t`. Pick `u` strictly above all `pt i`,
        -- strictly below all future images `(pt p).1 + 1, (pt p).2`, and avoiding `B`.
        let B : Set (ℕ × ℚ) := Set.range (fun i : Fin t => ((pt i).1 + 1, (pt i).2))
        have hB : B.Finite := Set.finite_range _
        let Ulist : List (ℕ × ℚ) :=
          (Finset.univ.filter (fun p : Fin t =>
            ∃ j' : Fin m, t + 1 ≤ j'.val ∧
              E ⟨p.val, lt_of_lt_of_le p.isLt (Nat.le_of_succ_le ht)⟩ j')).toList.map
            (fun p => ((pt p).1 + 1, (pt p).2))
        by_cases hU : Ulist = []
        · -- No upper bound needed: pick `r` larger than all `(pt i).1 + 1`.
          let rMax : ℕ := Finset.univ.sup (fun i : Fin t => (pt i).1 + 2)
          refine ⟨(rMax, 0), fun i => Or.inl ?_, fun i => iff_of_false ?_ (hpre i),
                  fun p j' hj' hp' => ?_⟩
          · have hle : (pt i).1 + 2 ≤ rMax :=
              Finset.le_sup (f := fun j : Fin t => (pt j).1 + 2) (Finset.mem_univ i)
            omega
          · intro heq
            have h1 := congrArg Prod.fst heq
            have hle : (pt i).1 + 2 ≤ rMax :=
              Finset.le_sup (f := fun j : Fin t => (pt j).1 + 2) (Finset.mem_univ i)
            dsimp at h1; omega
          · exfalso
            have hmem : ((pt p).1 + 1, (pt p).2) ∈ Ulist := by
              refine List.mem_map.mpr ⟨p, ?_, rfl⟩
              rw [Finset.mem_toList, Finset.mem_filter]
              exact ⟨Finset.mem_univ p, j', hj', hp'⟩
            rw [hU] at hmem
            exact List.not_mem_nil hmem
        · -- `Ulist` is nonempty, so `t > 0` and `Llist` is nonempty too.
          obtain ⟨bMin, hbMin_mem, hbMin_le⟩ := exists_lex_min_of_list Ulist hU
          obtain ⟨p₀, hp₀_mem, rfl⟩ := List.mem_map.mp hbMin_mem
          rw [Finset.mem_toList, Finset.mem_filter] at hp₀_mem
          obtain ⟨_, j₀, hj₀_ge, hp₀_E⟩ := hp₀_mem
          let Llist : List (ℕ × ℚ) := Finset.univ.toList.map pt
          have hL : Llist ≠ [] := by
            intro hnil
            have hm : pt p₀ ∈ Llist := List.mem_map.mpr ⟨p₀, Finset.mem_toList.mpr (Finset.mem_univ p₀), rfl⟩
            rw [hnil] at hm
            exact List.not_mem_nil hm
          obtain ⟨aMax, haMax_mem, haMax_ge⟩ := exists_lex_max_of_list Llist hL
          obtain ⟨i₀, _, rfl⟩ := List.mem_map.mp haMax_mem
          have hab : lexLT (pt i₀) ((pt p₀).1 + 1, (pt p₀).2) :=
            hclear i₀ p₀ j₀ (by omega) hp₀_E
          obtain ⟨u, hau, hub, huB⟩ := exists_lex_between_avoid hab hB
          refine ⟨u, fun i => ?_, fun i => iff_of_false (fun heq => huB ⟨i, heq⟩) (hpre i),
                  fun p j' hj' hp' => ?_⟩
          · have hmem : pt i ∈ Llist :=
              List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩
            rcases haMax_ge (pt i) hmem with heq | hlt
            · exact heq ▸ hau
            · exact lexLT_trans hlt hau
          · have hmem : ((pt p).1 + 1, (pt p).2) ∈ Ulist := by
              refine List.mem_map.mpr ⟨p, ?_, rfl⟩
              rw [Finset.mem_toList, Finset.mem_filter]
              exact ⟨Finset.mem_univ p, j', hj', hp'⟩
            rcases hbMin_le _ hmem with heq | hlt
            · exact heq ▸ hub
            · exact lexLT_trans hub hlt
    obtain ⟨u, hu_gt, hu_edge, hu_clear⟩ := hchoose_u
    let pt' : Fin (t + 1) → ℕ × ℚ := Fin.snoc (α := fun _ => ℕ × ℚ) pt u
    have hpt'_last : pt' (Fin.last t) = u := Fin.snoc_last (α := fun _ => ℕ × ℚ) u pt
    have hpt'_cast (i : Fin t) : pt' i.castSucc = pt i := Fin.snoc_castSucc (α := fun _ => ℕ × ℚ) u pt i
    refine ⟨pt', ?_, ?_, ?_⟩
    · intro i j hij
      refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j hij
      · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_) i hij
        rw [hpt'_cast, hpt'_last]; exact hu_gt i'
      · refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun i' h => ?_) i hij
        rw [hpt'_cast, hpt'_cast]; exact hord i' j' (Fin.castSucc_lt_castSucc_iff.mp h)
    · intro i j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hpt'_last]
          refine iff_of_false (fun h => ?_) (fun h => (lt_irrefl _) (h_inc _ _ h))
          have := congrArg Prod.fst h; dsimp at this; omega
        · rw [hpt'_cast, hpt'_last]
          exact hu_edge i'
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hpt'_last, hpt'_cast]
          refine iff_of_false (fun h => ?_) (fun h => ?_)
          · have hlt1 : lexLT (pt j') u := hu_gt j'
            have hlt2 : lexLT u (u.1 + 1, u.2) := Or.inl (Nat.lt_succ_self _)
            rw [h] at hlt2
            exact lexLT_asymm hlt1 hlt2
          · have := h_inc _ _ h
            have : t < j'.val := this
            omega
        · rw [hpt'_cast, hpt'_cast]
          exact hedge i' j'
    · intro i p j' hj' hp'
      refine Fin.lastCases ?_ (fun p' => ?_) p hp'
      · intro _
        rw [hpt'_last]
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hpt'_last]; exact Or.inl (Nat.lt_succ_self _)
        · rw [hpt'_cast]; exact lexLT_trans (hu_gt i') (Or.inl (Nat.lt_succ_self _))
      · intro hp'
        rw [hpt'_cast]
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hpt'_last]; exact hu_clear p' j' hj' hp'
        · rw [hpt'_cast]; exact hclear i' p' j' (by omega) hp'

/-- Every finite order-preserving strictly-increasing partial injection on `Fin m` embeds
    into `(ℕ × ℕ, <ₗₑₓ)` with `(r, k) ↦ (r + 1, k)`. -/
theorem embed_moved_chain {m : ℕ} (E : Fin m → Fin m → Prop)
    (h_inc : ∀ i j, E i j → i < j)
    (h_fun : ∀ i j₁ j₂, E i j₁ → E i j₂ → j₁ = j₂)
    (h_mono : ∀ i₁ i₂ j₁ j₂, E i₁ j₁ → E i₂ j₂ → i₁ < i₂ → j₁ < j₂) :
    ∃ (r k : Fin m → ℕ),
      (∀ i j : Fin m, i < j → r i < r j ∨ (r i = r j ∧ k i < k j)) ∧
      (∀ i j : Fin m, (r i + 1 = r j ∧ k i = k j) ↔ E i j) := by
  obtain ⟨pt, hord, hedge, _⟩ := embed_moved_chain_aux E h_inc h_fun h_mono m le_rfl
  let r : Fin m → ℕ := fun i => (pt i).1
  let k : Fin m → ℕ := fun i => (Finset.univ.filter (fun j : Fin m => (pt j).2 < (pt i).2)).card
  have hk_lt_iff (i j : Fin m) : k i < k j ↔ (pt i).2 < (pt j).2 := by
    have hlt_imp : ∀ {a b : Fin m}, (pt a).2 < (pt b).2 → k a < k b := by
      intro a b hab
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun c hc => ?_, fun heq => ?_⟩
      · rw [Finset.mem_filter] at hc ⊢
        exact ⟨Finset.mem_univ c, hc.2.trans hab⟩
      · have ha : a ∈ Finset.univ.filter (fun c : Fin m => (pt c).2 < (pt b).2) := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ a, hab⟩
        rw [← heq, Finset.mem_filter] at ha
        exact lt_irrefl _ ha.2
    constructor
    · intro hlt
      rcases lt_trichotomy (pt i).2 (pt j).2 with h | heq | h
      · exact h
      · exfalso
        have : k i = k j := by simp [k, heq]
        exact hlt.ne this
      · exact absurd (hlt_imp h) hlt.asymm
    · exact hlt_imp
  have hk_eq_iff (i j : Fin m) : k i = k j ↔ (pt i).2 = (pt j).2 := by
    constructor
    · intro heq
      rcases lt_trichotomy (pt i).2 (pt j).2 with h | h | h
      · exact absurd ((hk_lt_iff i j).mpr h) (by omega)
      · exact h
      · exact absurd ((hk_lt_iff j i).mpr h) (by omega)
    · intro heq; simp [k, heq]
  refine ⟨r, k, fun i j hij => ?_, fun i j => ?_⟩
  · rcases hord i j hij with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, (hk_lt_iff i j).mpr h2⟩
  · rw [hk_eq_iff i j, ← hedge i j]
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    · intro h; exact ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩

/-- Exact combinatorial characterization of patterns observable by a single code `{w}`
    on a finite index set `I`:
    1. `P.lt` is a strict weak order;
    2. `P.move w` is invariant under `P.lt`-incomparability;
    3. Fixed points (`P.move w i i`) form a downward-closed prefix and never move to a strictly larger point;
    4. Moved points (`¬ P.move w i i`) have strictly increasing, unique-up-to-incomparability,
       and strictly order-preserving `w`-edges. -/
def SingleCodeValid {I : Type w} (w : Code) (P : Pattern I) : Prop :=
  IsStrictWeakOrder P.lt ∧
  (∀ i j k, ¬ P.lt i j → ¬ P.lt j i →
    (P.move w i k ↔ P.move w j k) ∧ (P.move w k i ↔ P.move w k j)) ∧
  (∀ i j, P.lt i j → P.move w j j → P.move w i i) ∧
  (∀ i j, P.move w i i → P.lt i j → ¬ P.move w i j) ∧
  (∀ i j, ¬ P.move w i i → P.move w i j → P.lt i j) ∧
  (∀ i j₁ j₂, P.move w i j₁ → P.move w i j₂ → ¬ P.lt j₁ j₂ ∧ ¬ P.lt j₂ j₁) ∧
  (∀ i₁ i₂ j₁ j₂, ¬ P.move w i₁ i₁ → ¬ P.move w i₂ i₂ →
    P.move w i₁ j₁ → P.move w i₂ j₂ → P.lt i₁ i₂ → P.lt j₁ j₂)

/-- **Exact characterization of singleton-code patterns on any finite index set**:
    `Observes Cmp z {w} P ↔ SingleCodeValid w P`, independently of `z` and `o`. -/
theorem fin_singleton_iff {I : Type w} [Fintype I] (z : Self ho) (w : Code) (P : Pattern I) :
    Observes Cmp z {w} P ↔ SingleCodeValid w P := by
  let g := RealizeQiSource.eval Cmp z w
  have hg_mono : StrictMono ((Alg).act g) := (Alg).act_strictMono g
  have hg_le : ∀ a : Set.Iio o, a ≤ (Alg).act g a := fun a => hg_mono.le_apply
  constructor
  · rintro ⟨x, hx⟩
    have hlt : ∀ i j, x i < x j ↔ P.lt i j := hx.1
    have hmv : ∀ i j, (Alg).act g (x i) = x j ↔ P.move w i j := hx.2 w (Set.mem_singleton w)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i h => (lt_irrefl (x i)) ((hlt i i).mpr h),
        fun i j h1 h2 => (lt_asymm ((hlt i j).mpr h1)) ((hlt j i).mpr h2),
        fun i j k h1 h2 => (hlt i k).mp (((hlt i j).mpr h1).trans ((hlt j k).mpr h2)),
        fun i j k h1 h2 => ?_⟩
      have hij : x i = x j := le_antisymm (not_lt.mp (mt (hlt j i).mp h2))
        (not_lt.mp (mt (hlt i j).mp h1))
      constructor
      · intro h; rw [← hlt, ← hij]; exact (hlt i k).mpr h
      · intro h; rw [← hlt, hij]; exact (hlt j k).mpr h
    · intro i j k h1 h2
      have hij : x i = x j := le_antisymm (not_lt.mp (mt (hlt j i).mp h2))
        (not_lt.mp (mt (hlt i j).mp h1))
      exact ⟨by rw [← hmv, ← hmv, hij], by rw [← hmv, ← hmv, hij]⟩
    · intro i j hij hj
      have hxij : x i < x j := (hlt i j).mpr hij
      have hxj : (Alg).act g (x j) = x j := (hmv j j).mpr hj
      have hlt_crit : x j < (Alg).crit g :=
        (RoadRecover.fixed_iff g (x j)).mp hxj
      exact (hmv i i).mp ((RoadRecover.fixed_iff g (x i)).mpr (hxij.trans hlt_crit))
    · intro i j hi hij hmvij
      have hxi : (Alg).act g (x i) = x i := (hmv i i).mpr hi
      have hxj : (Alg).act g (x i) = x j := (hmv i j).mpr hmvij
      exact ((hlt i j).mpr hij).ne (hxi.symm.trans hxj)
    · intro i j hni hmvij
      have hne : (Alg).act g (x i) ≠ x i := fun h => hni ((hmv i i).mp h)
      have hgt : x i < (Alg).act g (x i) := lt_of_le_of_ne (hg_le (x i)) hne.symm
      rw [(hmv i j).mpr hmvij] at hgt
      exact (hlt i j).mp hgt
    · intro i j₁ j₂ h1 h2
      have heq : x j₁ = x j₂ := ((hmv i j₁).mpr h1).symm.trans ((hmv i j₂).mpr h2)
      exact ⟨fun h => ((hlt j₁ j₂).mpr h).ne heq, fun h => ((hlt j₂ j₁).mpr h).ne heq.symm⟩
    · intro i₁ i₂ j₁ j₂ _ _ h1 h2 hlt12
      have hlt' : (Alg).act g (x i₁) < (Alg).act g (x i₂) := hg_mono ((hlt i₁ i₂).mpr hlt12)
      rw [(hmv i₁ j₁).mpr h1, (hmv i₂ j₂).mpr h2] at hlt'
      exact (hlt j₁ j₂).mp hlt'
  · rintro ⟨hswo, hcong, hfix_down, hfix_no_gt, hmov_inc, hfun, hmov_mono⟩
    classical
    -- Number of distinct `P.lt`-incomparability classes
    let ranks : Finset ℕ := Finset.univ.image (swoRank P.lt)
    -- Rank values of fixed points vs moved points
    let isFixedRank (r : ℕ) : Prop := ∃ i : I, swoRank P.lt i = r ∧ P.move w i i
    let isMovedRank (r : ℕ) : Prop := ∃ i : I, swoRank P.lt i = r ∧ ¬ P.move w i i
    have hdisj : ∀ r, ¬ (isFixedRank r ∧ isMovedRank r) := by
      rintro r ⟨⟨i, hi, hfi⟩, ⟨j, hj, hmj⟩⟩
      have hinc := (swoRank_eq_iff hswo i j).mp (hi.trans hj.symm)
      have h1 : P.move w i j := (hcong i j i hinc.1 hinc.2).2.mp hfi
      have h2 : P.move w j j := (hcong i j j hinc.1 hinc.2).1.mp h1
      exact hmj h2
    -- Collect the sorted list of fixed ranks and moved ranks
    let fixRanks : List ℕ := (ranks.filter (fun r => decide (isFixedRank r))).sort (· ≤ ·)
    let movRanks : List ℕ := (ranks.filter (fun r => decide (isMovedRank r))).sort (· ≤ ·)
    have hfix_nodup : fixRanks.Nodup := Finset.sort_nodup _ _
    have hmov_nodup : movRanks.Nodup := Finset.sort_nodup _ _
    have hfix_sorted : fixRanks.Pairwise (· < ·) := by
      have hp := Finset.pairwise_sort (ranks.filter (fun r => decide (isFixedRank r))) (· ≤ ·)
      exact (hp.and hfix_nodup).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    have hmov_sorted : movRanks.Pairwise (· < ·) := by
      have hp := Finset.pairwise_sort (ranks.filter (fun r => decide (isMovedRank r))) (· ≤ ·)
      exact (hp.and hmov_nodup).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    -- Every element of `fixRanks` is strictly smaller than every element of `movRanks`
    have hfix_lt_mov : ∀ r₁ ∈ fixRanks, ∀ r₂ ∈ movRanks, r₁ < r₂ := by
      intro r₁ hr₁ r₂ hr₂
      have h1 : isFixedRank r₁ := by
        have := (Finset.mem_sort (· ≤ ·)).mp hr₁
        rw [Finset.mem_filter] at this; exact of_decide_eq_true this.2
      have h2 : isMovedRank r₂ := by
        have := (Finset.mem_sort (· ≤ ·)).mp hr₂
        rw [Finset.mem_filter] at this; exact of_decide_eq_true this.2
      obtain ⟨i, hi, hfi⟩ := h1
      obtain ⟨j, hj, hmj⟩ := h2
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
      · have hji : P.lt j i := (swoRank_lt_iff hswo j i).mp (hj.symm ▸ hi.symm ▸ hlt)
        exact hmj (hfix_down j i hji hfi)
      · exact hdisj r₁ ⟨⟨i, hi, hfi⟩, ⟨j, hj.trans heq, hmj⟩⟩
    -- Define the moved-chain relation `E` on `Fin movRanks.length`
    let m : ℕ := movRanks.length
    let E : Fin m → Fin m → Prop := fun a b =>
      ∃ i j : I, swoRank P.lt i = movRanks[a] ∧ swoRank P.lt j = movRanks[b] ∧ P.move w i j
    have hmov_lt_iff : ∀ a b : Fin m, movRanks[a] < movRanks[b] ↔ a < b := by
      intro a b
      constructor
      · intro hlt
        rcases lt_trichotomy a b with h | rfl | h
        · exact h
        · exact absurd hlt (lt_irrefl _)
        · have hba : movRanks[b] < movRanks[a] := List.pairwise_iff_getElem.mp hmov_sorted b.val a.val b.isLt a.isLt h
          exact absurd (hlt.trans hba) (lt_irrefl _)
      · intro hab
        exact List.pairwise_iff_getElem.mp hmov_sorted a.val b.val a.isLt b.isLt hab
    have hE_inc : ∀ a b : Fin m, E a b → a < b := by
      rintro a b ⟨i, j, hi, hj, hmv⟩
      have hmi : ¬ P.move w i i := by
        have hmem : movRanks[a] ∈ movRanks := List.getElem_mem a.isLt
        have := (Finset.mem_sort (· ≤ ·)).mp hmem
        rw [Finset.mem_filter] at this
        have hmr : isMovedRank movRanks[a] := of_decide_eq_true this.2
        intro hfi; exact hdisj movRanks[a] ⟨⟨i, hi, hfi⟩, hmr⟩
      have hij : P.lt i j := hmov_inc i j hmi hmv
      have hr : swoRank P.lt i < swoRank P.lt j := (swoRank_lt_iff hswo i j).mpr hij
      rw [hi, hj] at hr
      exact (hmov_lt_iff a b).mp hr
    have hE_fun : ∀ a b₁ b₂ : Fin m, E a b₁ → E a b₂ → b₁ = b₂ := by
      rintro a b₁ b₂ ⟨i₁, j₁, hi₁, hj₁, hmv₁⟩ ⟨i₂, j₂, hi₂, hj₂, hmv₂⟩
      have hinc_i := (swoRank_eq_iff hswo i₁ i₂).mp (hi₁.trans hi₂.symm)
      have hmv₁' : P.move w i₁ j₂ := (hcong i₁ i₂ j₂ hinc_i.1 hinc_i.2).1.mpr hmv₂
      have hinc_j := hfun i₁ j₁ j₂ hmv₁ hmv₁'
      have hreq : swoRank P.lt j₁ = swoRank P.lt j₂ := (swoRank_eq_iff hswo j₁ j₂).mpr hinc_j
      rw [hj₁, hj₂] at hreq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hmov_nodup).mp hreq)
    have hE_mono : ∀ a₁ a₂ b₁ b₂ : Fin m, E a₁ b₁ → E a₂ b₂ → a₁ < a₂ → b₁ < b₂ := by
      rintro a₁ a₂ b₁ b₂ ⟨i₁, j₁, hi₁, hj₁, hmv₁⟩ ⟨i₂, j₂, hi₂, hj₂, hmv₂⟩ ha
      have hmi₁ : ¬ P.move w i₁ i₁ := by
        have hmem : movRanks[a₁] ∈ movRanks := List.getElem_mem a₁.isLt
        have := (Finset.mem_sort (· ≤ ·)).mp hmem
        rw [Finset.mem_filter] at this
        intro hfi; exact hdisj movRanks[a₁] ⟨⟨i₁, hi₁, hfi⟩, of_decide_eq_true this.2⟩
      have hmi₂ : ¬ P.move w i₂ i₂ := by
        have hmem : movRanks[a₂] ∈ movRanks := List.getElem_mem a₂.isLt
        have := (Finset.mem_sort (· ≤ ·)).mp hmem
        rw [Finset.mem_filter] at this
        intro hfi; exact hdisj movRanks[a₂] ⟨⟨i₂, hi₂, hfi⟩, of_decide_eq_true this.2⟩
      have hi12 : P.lt i₁ i₂ := by
        rw [← swoRank_lt_iff hswo, hi₁, hi₂]
        exact (hmov_lt_iff a₁ a₂).mpr ha
      have hj12 : P.lt j₁ j₂ := hmov_mono i₁ i₂ j₁ j₂ hmi₁ hmi₂ hmv₁ hmv₂ hi12
      rw [← hmov_lt_iff, ← hj₁, ← hj₂]
      exact (swoRank_lt_iff hswo j₁ j₂).mpr hj12
    -- Embed the moved classes into `(ℕ × ℕ, <ₗₑₓ)`
    obtain ⟨r_fn, k_fn, hrk_ord, hrk_edge⟩ := embed_moved_chain E hE_inc hE_fun hE_mono
    -- Build finite fixed points `0, 1, ..., fixRanks.length - 1` below `crit g`
    have hcrit_gt_omega : ω < ((Alg).crit g).val := Strong.above_omega (a := g.val) g.prop
    let natPt (n : ℕ) : Set.Iio o :=
      ⟨(n : Ordinal), lt_trans (Ordinal.natCast_lt_omega0 n)
        (lt_trans hcrit_gt_omega ((Alg).crit g).2)⟩
    have hnatPt_lt_crit (n : ℕ) : natPt n < (Alg).crit g := by
      change (n : Ordinal) < ((Alg).crit g).1
      exact lt_trans (Ordinal.natCast_lt_omega0 n) hcrit_gt_omega
    have hnatPt_strictMono : StrictMono natPt := fun a b hab => by
      change (a : Ordinal) < (b : Ordinal)
      exact Nat.cast_lt.mpr hab
    let fixIdx (r : ℕ) : ℕ := fixRanks.idxOf r
    let movIdx (r : ℕ) : ℕ := movRanks.idxOf r
    have hfix_mem : ∀ i : I, P.move w i i → swoRank P.lt i ∈ fixRanks := by
      intro i hfi
      rw [Finset.mem_sort, Finset.mem_filter]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), decide_eq_true ⟨i, rfl, hfi⟩⟩
    have hmov_mem : ∀ i : I, ¬ P.move w i i → swoRank P.lt i ∈ movRanks := by
      intro i hmi
      rw [Finset.mem_sort, Finset.mem_filter]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), decide_eq_true ⟨i, rfl, hmi⟩⟩
    have hfix_lt_iff_idx : ∀ {r₁ r₂}, r₁ ∈ fixRanks → r₂ ∈ fixRanks →
        (fixIdx r₁ < fixIdx r₂ ↔ r₁ < r₂) := by
      intro r₁ r₂ hr₁ hr₂
      have h1 : fixIdx r₁ < fixRanks.length := List.idxOf_lt_length_iff.mpr hr₁
      have h2 : fixIdx r₂ < fixRanks.length := List.idxOf_lt_length_iff.mpr hr₂
      have hg1 : fixRanks[fixIdx r₁]'h1 = r₁ := List.getElem_idxOf h1
      have hg2 : fixRanks[fixIdx r₂]'h2 = r₂ := List.getElem_idxOf h2
      constructor
      · intro hlt
        have := List.pairwise_iff_getElem.mp hfix_sorted (fixIdx r₁) (fixIdx r₂) h1 h2 hlt
        rwa [hg1, hg2] at this
      · intro hlt
        rcases lt_trichotomy (fixIdx r₁) (fixIdx r₂) with h | heq | h
        · exact h
        · exfalso; have : r₁ = r₂ := hg1.symm.trans (by simp only [heq]; exact hg2); exact hlt.ne this
        · have := List.pairwise_iff_getElem.mp hfix_sorted (fixIdx r₂) (fixIdx r₁) h2 h1 h
          rw [hg1, hg2] at this; exact absurd (hlt.trans this) (lt_irrefl _)
    have hmov_lt_iff_idx : ∀ {r₁ r₂}, r₁ ∈ movRanks → r₂ ∈ movRanks →
        (movIdx r₁ < movIdx r₂ ↔ r₁ < r₂) := by
      intro r₁ r₂ hr₁ hr₂
      have h1 : movIdx r₁ < movRanks.length := List.idxOf_lt_length_iff.mpr hr₁
      have h2 : movIdx r₂ < movRanks.length := List.idxOf_lt_length_iff.mpr hr₂
      have hg1 : movRanks[movIdx r₁]'h1 = r₁ := List.getElem_idxOf h1
      have hg2 : movRanks[movIdx r₂]'h2 = r₂ := List.getElem_idxOf h2
      constructor
      · intro hlt
        have := List.pairwise_iff_getElem.mp hmov_sorted (movIdx r₁) (movIdx r₂) h1 h2 hlt
        rwa [hg1, hg2] at this
      · intro hlt
        rcases lt_trichotomy (movIdx r₁) (movIdx r₂) with h | heq | h
        · exact h
        · exfalso; have : r₁ = r₂ := hg1.symm.trans (by simp only [heq]; exact hg2); exact hlt.ne this
        · have := List.pairwise_iff_getElem.mp hmov_sorted (movIdx r₂) (movIdx r₁) h2 h1 h
          rw [hg1, hg2] at this; exact absurd (hlt.trans this) (lt_irrefl _)
    let x : I → Set.Iio o := fun i =>
      if h : P.move w i i then
        natPt (fixIdx (swoRank P.lt i))
      else
        let idx : Fin m := ⟨movIdx (swoRank P.lt i), List.idxOf_lt_length_iff.mpr (hmov_mem i h)⟩
        critGrid g (r_fn idx) (k_fn idx)
    refine ⟨x, ?_, ?_⟩
    · -- Order preservation: `x i < x j ↔ P.lt i j`
      intro i j
      rw [← swoRank_lt_iff hswo i j]
      by_cases hi : P.move w i i <;> by_cases hj : P.move w j j
      · simp only [x, dif_pos hi, dif_pos hj]
        rw [hnatPt_strictMono.lt_iff_lt, hfix_lt_iff_idx (hfix_mem i hi) (hfix_mem j hj)]
      · simp only [x, dif_pos hi, dif_neg hj]
        have hlt_x : natPt (fixIdx (swoRank P.lt i)) <
            critGrid g (r_fn ⟨movIdx (swoRank P.lt j), List.idxOf_lt_length_iff.mpr (hmov_mem j hj)⟩)
                       (k_fn ⟨movIdx (swoRank P.lt j), List.idxOf_lt_length_iff.mpr (hmov_mem j hj)⟩) :=
          lt_of_lt_of_le (hnatPt_lt_crit _) (critGrid_ge_crit g _ _)
        have hlt_r : swoRank P.lt i < swoRank P.lt j :=
          hfix_lt_mov _ (hfix_mem i hi) _ (hmov_mem j hj)
        exact iff_of_true hlt_x hlt_r
      · simp only [x, dif_neg hi, dif_pos hj]
        have hgt_x : natPt (fixIdx (swoRank P.lt j)) <
            critGrid g (r_fn ⟨movIdx (swoRank P.lt i), List.idxOf_lt_length_iff.mpr (hmov_mem i hi)⟩)
                       (k_fn ⟨movIdx (swoRank P.lt i), List.idxOf_lt_length_iff.mpr (hmov_mem i hi)⟩) :=
          lt_of_lt_of_le (hnatPt_lt_crit _) (critGrid_ge_crit g _ _)
        have hgt_r : swoRank P.lt j < swoRank P.lt i :=
          hfix_lt_mov _ (hfix_mem j hj) _ (hmov_mem i hi)
        exact iff_of_false hgt_x.asymm hgt_r.asymm
      · simp only [x, dif_neg hi, dif_neg hj]
        let ai : Fin m := ⟨movIdx (swoRank P.lt i), List.idxOf_lt_length_iff.mpr (hmov_mem i hi)⟩
        let aj : Fin m := ⟨movIdx (swoRank P.lt j), List.idxOf_lt_length_iff.mpr (hmov_mem j hj)⟩
        change critGrid g (r_fn ai) (k_fn ai) < critGrid g (r_fn aj) (k_fn aj) ↔ _
        rw [critGrid_lt_iff g]
        have haij : ai < aj ↔ swoRank P.lt i < swoRank P.lt j :=
          hmov_lt_iff_idx (hmov_mem i hi) (hmov_mem j hj)
        rw [← haij]
        constructor
        · intro h
          rcases lt_trichotomy ai aj with hlt | heq | hgt
          · exact hlt
          · rw [heq] at h
            rcases h with h1 | ⟨_, h2⟩
            · exact absurd h1 (lt_irrefl _)
            · exact absurd h2 (lt_irrefl _)
          · exfalso
            have h' := hrk_ord aj ai hgt
            rcases h with h1 | ⟨h1, h2⟩ <;> rcases h' with h1' | ⟨h1', h2'⟩
            · exact (h1.trans h1').false
            · exact h1.ne h1'.symm
            · exact h1'.ne h1.symm
            · exact (h2.trans h2').false
        · exact hrk_ord ai aj
    · -- Move preservation: `(Alg).act g (x i) = x j ↔ P.move w i j`
      intro w' hw' i j
      rw [Set.mem_singleton_iff.mp hw']
      change (Alg).act g (x i) = x j ↔ P.move w i j
      by_cases hi : P.move w i i
      · -- `i` is a fixed point
        have hfix_xi : (Alg).act g (x i) = x i := by
          simp only [x, dif_pos hi]
          exact (RoadRecover.fixed_iff g _).mpr (hnatPt_lt_crit _)
        rw [hfix_xi]
        by_cases hj : P.move w j j
        · simp only [x, dif_pos hi, dif_pos hj]
          have h1 : fixIdx (swoRank P.lt i) = fixIdx (swoRank P.lt j) ↔
              swoRank P.lt i = swoRank P.lt j := by
            constructor
            · intro heq
              have hli := List.idxOf_lt_length_iff.mpr (hfix_mem i hi)
              have hlj := List.idxOf_lt_length_iff.mpr (hfix_mem j hj)
              rw [← List.getElem_idxOf hli, ← List.getElem_idxOf hlj]
              congr 1
            · intro heq; rw [heq]
          rw [hnatPt_strictMono.injective.eq_iff, h1, swoRank_eq_iff hswo i j]
          constructor
          · rintro ⟨h1, h2⟩
            exact (hcong i j i h1 h2).2.mp hi
          · intro hmvij
            exact hfun i i j hi hmvij
        · -- `i` fixed, `j` moved: neither `x i = x j` nor `P.move w i j` can hold
          have hlt_x : x i < x j := by
            simp only [x, dif_pos hi, dif_neg hj]
            exact lt_of_lt_of_le (hnatPt_lt_crit _) (critGrid_ge_crit g _ _)
          have hlt_ij : P.lt i j :=
            (swoRank_lt_iff hswo i j).mp (hfix_lt_mov _ (hfix_mem i hi) _ (hmov_mem j hj))
          exact iff_of_false hlt_x.ne (hfix_no_gt i j hi hlt_ij)
      · -- `i` is a moved point
        let ai : Fin m := ⟨movIdx (swoRank P.lt i), List.idxOf_lt_length_iff.mpr (hmov_mem i hi)⟩
        have hact_xi : (Alg).act g (x i) = critGrid g (r_fn ai + 1) (k_fn ai) := by
          simp only [x, dif_neg hi]
          exact critGrid_act g (r_fn ai) (k_fn ai)
        rw [hact_xi]
        by_cases hj : P.move w j j
        · -- `i` moved, `j` fixed: `critGrid g ... ≥ crit g > natPt ...` and `P.lt j i` prevents `P.move w i j`
          have hgt_x : x j < critGrid g (r_fn ai + 1) (k_fn ai) := by
            simp only [x, dif_pos hj]
            exact lt_of_lt_of_le (hnatPt_lt_crit _) (critGrid_ge_crit g _ _)
          have hlt_ji : P.lt j i :=
            (swoRank_lt_iff hswo j i).mp (hfix_lt_mov _ (hfix_mem j hj) _ (hmov_mem i hi))
          refine iff_of_false hgt_x.ne' (fun hmvij => ?_)
          have hlt_ij : P.lt i j := hmov_inc i j hi hmvij
          exact hswo.2.1 i j hlt_ij hlt_ji
        · -- Both `i` and `j` moved
          let aj : Fin m := ⟨movIdx (swoRank P.lt j), List.idxOf_lt_length_iff.mpr (hmov_mem j hj)⟩
          simp only [x, dif_neg hj]
          change critGrid g (r_fn ai + 1) (k_fn ai) = critGrid g (r_fn aj) (k_fn aj) ↔ P.move w i j
          have heq_iff : critGrid g (r_fn ai + 1) (k_fn ai) = critGrid g (r_fn aj) (k_fn aj) ↔
              (r_fn ai + 1 = r_fn aj ∧ k_fn ai = k_fn aj) := by
            constructor
            · intro h
              by_contra hne
              have hlt_or_gt : (r_fn ai + 1 < r_fn aj ∨ (r_fn ai + 1 = r_fn aj ∧ k_fn ai < k_fn aj)) ∨
                  (r_fn aj < r_fn ai + 1 ∨ (r_fn aj = r_fn ai + 1 ∧ k_fn aj < k_fn ai)) := by
                rcases lt_trichotomy (r_fn ai + 1) (r_fn aj) with h1 | h1 | h1
                · exact Or.inl (Or.inl h1)
                · rcases lt_trichotomy (k_fn ai) (k_fn aj) with h2 | h2 | h2
                  · exact Or.inl (Or.inr ⟨h1, h2⟩)
                  · exact absurd ⟨h1, h2⟩ hne
                  · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
                · exact Or.inr (Or.inl h1)
              rcases hlt_or_gt with hlt | hgt
              · exact ((critGrid_lt_iff g _ _ _ _).mpr hlt).ne h
              · exact ((critGrid_lt_iff g _ _ _ _).mpr hgt).ne' h
            · rintro ⟨h1, h2⟩; rw [h1, h2]
          rw [heq_iff, hrk_edge ai aj]
          have hgi : movRanks[ai] = swoRank P.lt i := List.getElem_idxOf ai.isLt
          have hgj : movRanks[aj] = swoRank P.lt j := List.getElem_idxOf aj.isLt
          constructor
          · rintro ⟨i', j', hi', hj', hmv'⟩
            have hinc_i := (swoRank_eq_iff hswo i i').mp (hgi.symm.trans hi'.symm)
            have hinc_j := (swoRank_eq_iff hswo j j').mp (hgj.symm.trans hj'.symm)
            exact (hcong i i' j hinc_i.1 hinc_i.2).1.mpr
              ((hcong j j' i' hinc_j.1 hinc_j.2).2.mpr hmv')
          · intro hmvij
            exact ⟨i, j, hgi.symm, hgj.symm, hmvij⟩

/-- **Unconditional invariance of all finite-point patterns for any singleton code set `{w}`**
    across any two strong movers `z, z'` at any limit ranks `o, o'`. -/
theorem fin_invariant_singleton {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w : Code) (P : Pattern I) :
    Observes (universeComp ho) z {w} P ↔ Observes (universeComp ho') z' {w} P := by
  haveI : Fintype I := Fintype.ofFinite I
  rw [fin_singleton_iff z w P, fin_singleton_iff z' w P]

end SingletonCode

/-! ## Section 3. Single-Orbit Multi-Point Transfer Below `γ 5` -/

section SingleOrbitBelowFive

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma Alg
local notation "γ'" => RealizeAbstractTables.gamma Alg'

/-- Helper: equality of two `Letters n` outputs when the second lies below `γ z n`,
    extracted from `sig z n x = sig z' n y`. -/
private theorem sigEq {z : Self ho} {z' : Self ho'} {n : ℕ}
    {x : Set.Iio o} {y : Set.Iio o'} (hxy : sig z n x = sig z' n y)
    (a b : Letters n) (hb : output z n b x < γ z n) :
    output z n a x = output z n b x ↔ output z' n a y = output z' n b y := by
  have hb' : output z' n b y < γ' z' n := (sigBelow z hxy b).mp hb
  constructor
  · intro heq
    have ha : output z n a x < γ z n := heq.trans_lt hb
    have ha' : output z' n a y < γ' z' n := (sigBelow z hxy a).mp ha
    exact le_antisymm
      (not_lt.mp (fun hlt => (lt_irrefl (output z n b x))
        (heq ▸ (sigCompare z hxy b a hb ha).mpr hlt)))
      (not_lt.mp (fun hlt => (lt_irrefl (output z n b x))
        (heq ▸ (sigCompare z hxy a b ha hb).mpr hlt)))
  · intro heq
    have ha' : output z' n a y < γ' z' n := heq.trans_lt hb'
    have ha : output z n a x < γ z n := (sigBelow z hxy a).mpr ha'
    exact le_antisymm
      (not_lt.mp (fun hlt => (lt_irrefl (output z' n b y))
        (heq ▸ (sigCompare z hxy b a hb ha).mp hlt)))
      (not_lt.mp (fun hlt => (lt_irrefl (output z' n b y))
        (heq ▸ (sigCompare z hxy a b ha hb).mp hlt)))

/-- Composing a `Code` with an `Option Code` on the right. -/
private def compOpt (w : Code) : Option Code → Option Code
  | none => some w
  | some c => some (Code.comp w c)

private lemma actualCore_act_compOpt (z : Self ho) (w : Code) (c : Option Code) (a : Set.Iio o) :
    (actualCore z).act (compOpt w c) a =
      (Alg).act (RealizeQiSource.eval Cmp z w) ((actualCore z).act c a) := by
  cases c with
  | none => rfl
  | some c =>
    change (Alg).act (RealizeQiSource.eval Cmp z (Code.comp w c)) a = _
    change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z w) (RealizeQiSource.eval Cmp z c)) a = _
    rw [(Cmp).act_comp]
    rfl

/-- **Single-orbit multi-point transfer from `Atlas z n ⊆ Atlas z' n`**:
    For ANY index type `I` (including `Fin 3`, `Fin k`, or infinite `I`), ANY code set `W`,
    and ANY pattern `P : Pattern I`, if `x : I → Set.Iio o` witnesses `Shows Cmp z W P x`
    below `γ z n` and every `x i` lies in the forward `actualCore z`-orbit of a single base
    point `x₀` (in particular, all chains, stars/forks, out-trees, and single-source DAGs),
    then `Observes Cmp' z' W P` holds. -/
theorem singleOrbit_transfer_of_atlas {I : Type w} (z : Self ho) (z' : Self ho') {n : ℕ}
    (hA : Atlas z n ⊆ Atlas z' n)
    {W : Set Code} {P : Pattern I} {x : I → Set.Iio o}
    (hx : Shows Cmp z W P x)
    (hbound : ∀ i : I, x i < γ z n)
    (horb : ∃ x₀ : Set.Iio o, ∀ i : I, ∃ c : Option Code, (actualCore z).act c x₀ = x i) :
    Observes Cmp' z' W P := by
  obtain ⟨x₀, hc_ex⟩ := horb
  choose c hc using hc_ex
  obtain ⟨y₀, hy₀⟩ := hA (Set.mem_range_self x₀)
  have hxy : sig z n x₀ = sig z' n y₀ := hy₀.symm
  let a : I → Letters n := fun i => letterOf n (c i)
  have ha_x : ∀ i : I, output z n (a i) x₀ = x i := fun i => by
    have hlt : (actualCore z).act (c i) x₀ < γ z n := (hc i).symm ▸ hbound i
    exact (match_core z n (c i) x₀ (Or.inl hlt)).symm.trans (hc i)
  have ha_x_lt : ∀ i : I, output z n (a i) x₀ < γ z n := fun i =>
    (ha_x i).symm ▸ hbound i
  have ha_y_lt : ∀ i : I, output z' n (a i) y₀ < γ' z' n := fun i =>
    (sigBelow z hxy (a i)).mp (ha_x_lt i)
  have ha_y : ∀ i : I, output z' n (a i) y₀ = (actualCore z').act (c i) y₀ := fun i =>
    (match_core z' n (c i) y₀ (Or.inr (ha_y_lt i))).symm
  let y : I → Set.Iio o' := fun i => output z' n (a i) y₀
  refine ⟨y, ?_, ?_⟩
  · intro i j
    rw [← hx.1 i j, ← ha_x i, ← ha_x j]
    exact (sigCompare z hxy (a i) (a j) (ha_x_lt i) (ha_x_lt j)).symm
  · intro w hw i j
    rw [← hx.2 w hw i j]
    let wc : Option Code := compOpt w (c i)
    let b : Letters n := letterOf n wc
    have hwx : (Alg).act (RealizeQiSource.eval Cmp z w) (x i) = (actualCore z).act wc x₀ := by
      rw [← hc i, actualCore_act_compOpt]
    have hwy : (Alg').act (RealizeQiSource.eval Cmp' z' w) (y i) = (actualCore z').act wc y₀ := by
      change (Alg').act (RealizeQiSource.eval Cmp' z' w) (output z' n (a i) y₀) = _
      rw [ha_y i, actualCore_act_compOpt]
    have hx_iff : (Alg).act (RealizeQiSource.eval Cmp z w) (x i) = x j ↔
        output z n b x₀ = output z n (a j) x₀ := by
      rw [hwx, ha_x j]
      constructor
      · intro heq
        exact (match_core z n wc x₀ (Or.inl (heq.trans_lt (hbound j)))).symm.trans heq
      · intro heq
        exact (match_core z n wc x₀ (Or.inr (heq.trans_lt (hbound j)))).trans heq
    have hy_iff : (Alg').act (RealizeQiSource.eval Cmp' z' w) (y i) = y j ↔
        output z' n b y₀ = output z' n (a j) y₀ := by
      rw [hwy]
      change (actualCore z').act wc y₀ = output z' n (a j) y₀ ↔ _
      constructor
      · intro heq
        exact (match_core z' n wc y₀ (Or.inl (heq.trans_lt (ha_y_lt j)))).symm.trans heq
      · intro heq
        exact (match_core z' n wc y₀ (Or.inr (heq.trans_lt (ha_y_lt j)))).trans heq
    rw [hx_iff, hy_iff]
    exact (sigEq hxy b (a j) (ha_x_lt j)).symm

/-- **Unconditional single-orbit multi-point invariance below `γ 5`**:
    For ANY index type `I`, ANY code set `W` (no index bound required), and ANY pattern
    `P : Pattern I` witnessed below `γ z 5` in a single `actualCore z`-orbit,
    `P` transfers unconditionally to every strong mover `z'` at any limit rank `o'`. -/
theorem singleOrbit_invariant_below_gamma_five {I : Type w} (z : Self ho) (z' : Self ho')
    {W : Set Code} {P : Pattern I} {x : I → Set.Iio o}
    (hx : Shows Cmp z W P x)
    (hbound : ∀ i : I, x i < γ z 5)
    (horb : ∃ x₀ : Set.Iio o, ∀ i : I, ∃ c : Option Code, (actualCore z).act c x₀ = x i) :
    Observes Cmp' z' W P :=
  singleOrbit_transfer_of_atlas z z'
    (atlas_eq_through_five z z' (by decide : 5 ≤ 5)).subset
    hx hbound horb

end SingleOrbitBelowFive

/-! ## Section 4. Cardinality Monotonicity and Three-Point Pairwise-Comparison Atlas -/

section ThreePointAtlas

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma Alg
local notation "γ'" => RealizeAbstractTables.gamma Alg'

/-- Pullback of a pattern along a map `f : J → I`. -/
def pullbackPattern {I J : Type*} (f : J → I) (P : Pattern I) : Pattern J where
  lt j₁ j₂ := P.lt (f j₁) (f j₂)
  move w j₁ j₂ := P.move w (f j₁) (f j₂)

/-- If `Fin m`-patterns transfer from `z` to `z'`, then `Fin k`-patterns transfer
    for every `1 ≤ k ≤ m`. In particular, 3-point recovery implies 2-point recovery. -/
theorem fin_recover_mono {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (z : Self ho) (z' : Self ho')
    (hrec : ∀ (W : Set Code), W.Finite → ∀ P : Pattern (Fin m),
      Observes Cmp z W P → Observes Cmp' z' W P) :
    ∀ (W : Set Code), W.Finite → ∀ P : Pattern (Fin k),
      Observes Cmp z W P → Observes Cmp' z' W P := by
  intro W hW P ⟨x, hx⟩
  let clamp : Fin m → Fin k := fun j =>
    if h : j.val < k then ⟨j.val, h⟩ else ⟨0, hk⟩
  let P' : Pattern (Fin m) := pullbackPattern clamp P
  have hobs' : Observes Cmp z W P' := by
    refine ⟨x ∘ clamp, fun j₁ j₂ => hx.1 (clamp j₁) (clamp j₂),
      fun w hw j₁ j₂ => hx.2 w hw (clamp j₁) (clamp j₂)⟩
  obtain ⟨y, hy⟩ := hrec W hW P' hobs'
  let embed : Fin k → Fin m := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩
  have hce : ∀ i : Fin k, clamp (embed i) = i := fun i => by
    simp [clamp, embed, i.isLt]
  refine ⟨y ∘ embed, fun i₁ i₂ => ?_, fun w hw i₁ i₂ => ?_⟩
  · have := hy.1 (embed i₁) (embed i₂)
    simpa [P', pullbackPattern, hce] using this
  · have := hy.2 w hw (embed i₁) (embed i₂)
    simpa [P', pullbackPattern, hce] using this

/-- 3-point (`Fin 3`) pattern transfer implies 2-point (`Fin 2`) pattern transfer. -/
theorem two_recover_of_three_recover (z : Self ho) (z' : Self ho')
    (h3 : ∀ (W : Set Code), W.Finite → ∀ P : Pattern (Fin 3),
      Observes Cmp z W P → Observes Cmp' z' W P) :
    ∀ (W : Set Code), W.Finite → ∀ P : Pattern (Fin 2),
      Observes Cmp z W P → Observes Cmp' z' W P :=
  fin_recover_mono (by decide : 0 < 2) (by decide : 2 ≤ 3) z z' h3

/-- The 3-point pairwise-comparison signature at stage `n` for a pair of letters `(a₀, a₁)`
    with `x < output z n a₀ x < output z n a₁ x < γ z n`:
    records `(a₀, a₁)`, the band profiles up to `γ z n` of `x`, `output z n a₀ x`, and
    `output z n a₁ x`, and the full equality fibers of `output z n a₀ x` and `output z n a₁ x`
    across `Letters n`. Unlike 2-point `EqBandAtlas`, this captures strict order comparisons
    between two distinct letter outputs `output z n a₀ x < output z n a₁ x`. -/
def PairCmpSig (n : ℕ) :=
  Letters n × Letters n ×
  (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ×
  (Letters n → Bool) × (Letters n → Bool)

noncomputable def pairCmpSig (z : Self ho) (n : ℕ)
    (a₀ a₁ : Letters n) (x : Set.Iio o) : PairCmpSig n :=
  (a₀, a₁,
   fun k => decide (x < γ z k.val),
   fun k => decide (output z n a₀ x < γ z k.val),
   fun k => decide (output z n a₁ x < γ z k.val),
   fun a => decide (output z n a x = output z n a₀ x),
   fun a => decide (output z n a x = output z n a₁ x))

/-- The stage-`n` pairwise-comparison atlas of `z`. -/
def PairCmpAtlas (z : Self ho) (n : ℕ) : Set (PairCmpSig n) :=
  { s | ∃ (a₀ a₁ : Letters n) (x : Set.Iio o),
      x < output z n a₀ x ∧ output z n a₀ x < output z n a₁ x ∧ output z n a₁ x < γ z n ∧
      s = pairCmpSig z n a₀ a₁ x }

/-- **3-point recovery forces `PairCmpAtlas` inclusion at every stage `n`**. -/
theorem pairCmpAtlas_of_three_recover (z : Self ho) (z' : Self ho')
    (h3 : ∀ (W : Set Code), W.Finite → ∀ P : Pattern (Fin 3),
      Observes Cmp z W P → Observes Cmp' z' W P)
    (n : ℕ) :
    PairCmpAtlas z n ⊆ PairCmpAtlas z' n := by
  rintro s ⟨a₀, a₁, x, hx01, hx12, hx2_lt, rfl⟩
  let W : Set Code :=
    (Set.range (fun a : Letters n => pureCode a.val)) ∪
    (Set.range (fun k : Fin (n + 1) => topCodeBare k.val))
  have hW : W.Finite := (Set.finite_range _).union (Set.finite_range _)
  let pts : Fin 3 → Set.Iio o := ![x, output z n a₀ x, output z n a₁ x]
  let P : Pattern (Fin 3) := {
    lt := fun i j => pts i < pts j
    move := fun w i j => (Alg).act (RealizeQiSource.eval Cmp z w) (pts i) = pts j
  }
  have hobs : Observes Cmp z W P := ⟨pts, fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨y, hy⟩ := h3 W hW P hobs
  have hy01 : y 0 < y 1 := (hy.1 0 1).mpr hx01
  have hy12 : y 1 < y 2 := (hy.1 1 2).mpr hx12
  have hpa_mem (a : Letters n) : pureCode a.val ∈ W := Or.inl ⟨a, rfl⟩
  have htk_mem (k : Fin (n + 1)) : topCodeBare k.val ∈ W := Or.inr ⟨k, rfl⟩
  have hy1_eq : output z' n a₀ (y 0) = y 1 := by
    have h1 : (Alg').act (RealizeQiSource.eval Cmp' z' (pureCode a₀.val)) (y 0) = y 1 :=
      (hy.2 (pureCode a₀.val) (hpa_mem a₀) 0 1).mpr (by dsimp [P, pts]; rw [eval_pureCode]; rfl)
    rw [eval_pureCode] at h1; exact h1
  have hy2_eq : output z' n a₁ (y 0) = y 2 := by
    have h2 : (Alg').act (RealizeQiSource.eval Cmp' z' (pureCode a₁.val)) (y 0) = y 2 :=
      (hy.2 (pureCode a₁.val) (hpa_mem a₁) 0 2).mpr (by dsimp [P, pts]; rw [eval_pureCode]; rfl)
    rw [eval_pureCode] at h2; exact h2
  have hband (i : Fin 3) (k : Fin (n + 1)) :
      pts i < γ z k.val ↔ y i < γ' z' k.val := by
    rw [← topCodeBare_fixed_iff z k.val (pts i), ← topCodeBare_fixed_iff z' k.val (y i)]
    exact (hy.2 (topCodeBare k.val) (htk_mem k) i i).symm
  have hy2_lt : output z' n a₁ (y 0) < γ' z' n := by
    rw [hy2_eq]
    exact (hband 2 ⟨n, Nat.lt_succ_self n⟩).mp hx2_lt
  have heq1 (a : Letters n) :
      output z n a x = output z n a₀ x ↔ output z' n a (y 0) = output z' n a₀ (y 0) := by
    have h := (hy.2 (pureCode a.val) (hpa_mem a) 0 1).symm
    dsimp [P, pts] at h
    rw [eval_pureCode, eval_pureCode] at h
    rw [hy1_eq]
    exact h
  have heq2 (a : Letters n) :
      output z n a x = output z n a₁ x ↔ output z' n a (y 0) = output z' n a₁ (y 0) := by
    have h := (hy.2 (pureCode a.val) (hpa_mem a) 0 2).symm
    dsimp [P, pts] at h
    rw [eval_pureCode, eval_pureCode] at h
    rw [hy2_eq]
    exact h
  refine ⟨a₀, a₁, y 0, hy1_eq.symm ▸ hy01, hy1_eq.symm ▸ hy2_eq.symm ▸ hy12, hy2_lt, ?_⟩
  unfold pairCmpSig
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))
  · funext k; exact decide_eq_decide.mpr (hband 0 k)
  · funext k; exact decide_eq_decide.mpr (by simpa [pts, hy1_eq] using hband 1 k)
  · funext k; exact decide_eq_decide.mpr (by simpa [pts, hy2_eq] using hband 2 k)
  · funext a; exact decide_eq_decide.mpr (heq1 a)
  · funext a; exact decide_eq_decide.mpr (heq2 a)

/-- Full `Atlas z n ⊆ Atlas z' n` implies `PairCmpAtlas z n ⊆ PairCmpAtlas z' n`. -/
theorem pairCmpAtlas_subset_of_atlas (z : Self ho) (z' : Self ho') {n : ℕ}
    (hA : Atlas z n ⊆ Atlas z' n) :
    PairCmpAtlas z n ⊆ PairCmpAtlas z' n := by
  rintro s ⟨a₀, a₁, x, hx01, hx12, hx2_lt, rfl⟩
  let W : Set Code :=
    (Set.range (fun a : Letters n => pureCode a.val)) ∪
    (Set.range (fun k : Fin (n + 1) => topCodeBare k.val))
  let pts : Fin 3 → Set.Iio o := ![x, output z n a₀ x, output z n a₁ x]
  let P : Pattern (Fin 3) := {
    lt := fun i j => pts i < pts j
    move := fun w i j => (Alg).act (RealizeQiSource.eval Cmp z w) (pts i) = pts j
  }
  have hx1_lt : output z n a₀ x < γ z n := hx12.trans hx2_lt
  have hx0_lt : x < γ z n := hx01.trans hx1_lt
  have hbound : ∀ i : Fin 3, pts i < γ z n := by
    intro i; fin_cases i
    · exact hx0_lt
    · exact hx1_lt
    · exact hx2_lt
  have horb : ∃ x₀ : Set.Iio o, ∀ i : Fin 3, ∃ c : Option Code, (actualCore z).act c x₀ = pts i := by
    refine ⟨x, fun i => ?_⟩
    fin_cases i
    · exact ⟨none, rfl⟩
    · exact ⟨some (pureCode a₀.val), by change (Alg).act (RealizeQiSource.eval Cmp z (pureCode a₀.val)) x = _; rw [eval_pureCode]; rfl⟩
    · exact ⟨some (pureCode a₁.val), by change (Alg).act (RealizeQiSource.eval Cmp z (pureCode a₁.val)) x = _; rw [eval_pureCode]; rfl⟩
  obtain ⟨y, hy⟩ := singleOrbit_transfer_of_atlas z z' hA
    (⟨fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩ : Shows Cmp z W P pts) hbound horb
  have hpa_mem (a : Letters n) : pureCode a.val ∈ W := Or.inl ⟨a, rfl⟩
  have htk_mem (k : Fin (n + 1)) : topCodeBare k.val ∈ W := Or.inr ⟨k, rfl⟩
  have hy01 : y 0 < y 1 := (hy.1 0 1).mpr hx01
  have hy12 : y 1 < y 2 := (hy.1 1 2).mpr hx12
  have hy1_eq : output z' n a₀ (y 0) = y 1 := by
    have h1 : (Alg').act (RealizeQiSource.eval Cmp' z' (pureCode a₀.val)) (y 0) = y 1 :=
      (hy.2 (pureCode a₀.val) (hpa_mem a₀) 0 1).mpr (by dsimp [P, pts]; rw [eval_pureCode]; rfl)
    rw [eval_pureCode] at h1; exact h1
  have hy2_eq : output z' n a₁ (y 0) = y 2 := by
    have h2 : (Alg').act (RealizeQiSource.eval Cmp' z' (pureCode a₁.val)) (y 0) = y 2 :=
      (hy.2 (pureCode a₁.val) (hpa_mem a₁) 0 2).mpr (by dsimp [P, pts]; rw [eval_pureCode]; rfl)
    rw [eval_pureCode] at h2; exact h2
  have hband (i : Fin 3) (k : Fin (n + 1)) :
      pts i < γ z k.val ↔ y i < γ' z' k.val := by
    rw [← topCodeBare_fixed_iff z k.val (pts i), ← topCodeBare_fixed_iff z' k.val (y i)]
    exact (hy.2 (topCodeBare k.val) (htk_mem k) i i).symm
  have hy2_lt : output z' n a₁ (y 0) < γ' z' n := by
    rw [hy2_eq]
    exact (hband 2 ⟨n, Nat.lt_succ_self n⟩).mp hx2_lt
  have heq1 (a : Letters n) :
      output z n a x = output z n a₀ x ↔ output z' n a (y 0) = output z' n a₀ (y 0) := by
    have h := (hy.2 (pureCode a.val) (hpa_mem a) 0 1).symm
    dsimp [P, pts] at h
    rw [eval_pureCode, eval_pureCode] at h
    rw [hy1_eq]
    exact h
  have heq2 (a : Letters n) :
      output z n a x = output z n a₁ x ↔ output z' n a (y 0) = output z' n a₁ (y 0) := by
    have h := (hy.2 (pureCode a.val) (hpa_mem a) 0 2).symm
    dsimp [P, pts] at h
    rw [eval_pureCode, eval_pureCode] at h
    rw [hy2_eq]
    exact h
  refine ⟨a₀, a₁, y 0, hy1_eq.symm ▸ hy01, hy1_eq.symm ▸ hy2_eq.symm ▸ hy12, hy2_lt, ?_⟩
  unfold pairCmpSig
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))
  · funext k; exact decide_eq_decide.mpr (hband 0 k)
  · funext k; exact decide_eq_decide.mpr (by simpa [pts, hy1_eq] using hband 1 k)
  · funext k; exact decide_eq_decide.mpr (by simpa [pts, hy2_eq] using hband 2 k)
  · funext a; exact decide_eq_decide.mpr (heq1 a)
  · funext a; exact decide_eq_decide.mpr (heq2 a)

/-- **Unconditional equality of `PairCmpAtlas` through stage 5** across all strong movers
    `z, z'` at any limit ranks `o, o'`. -/
theorem pairCmpAtlas_eq_through_five (z : Self ho) (z' : Self ho') {n : ℕ} (hn : n ≤ 5) :
    PairCmpAtlas z n = PairCmpAtlas z' n :=
  Set.Subset.antisymm
    (pairCmpAtlas_subset_of_atlas z z' (atlas_eq_through_five z z' hn).subset)
    (pairCmpAtlas_subset_of_atlas z' z (atlas_eq_through_five z' z hn).subset)

end ThreePointAtlas

/-! ## Section 5. Axiom Audit -/

#print axioms fin_no_edge_iff
#print axioms fin_invariant_of_no_edge
#print axioms embed_moved_chain
#print axioms fin_singleton_iff
#print axioms fin_invariant_singleton
#print axioms singleOrbit_transfer_of_atlas
#print axioms singleOrbit_invariant_below_gamma_five
#print axioms fin_recover_mono
#print axioms two_recover_of_three_recover
#print axioms pairCmpAtlas_of_three_recover
#print axioms pairCmpAtlas_subset_of_atlas
#print axioms pairCmpAtlas_eq_through_five

end LogicUnity.CrossRepo.GeminiRecoverMultiPoints
