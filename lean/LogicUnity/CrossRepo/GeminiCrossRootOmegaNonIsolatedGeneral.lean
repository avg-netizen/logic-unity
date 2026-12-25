import LogicUnity.CrossRepo.RawIsolatedProduct
import LogicUnity.Lanes.AstraA2.Witness

/-!
# CROSS-ROOT: Counterexample to `HasRankRaw (omegaPointer D) (a * ω)` for general stable non-isolated bodies

Resolves the general open question of Row 7 (`CROSS-ROOT` in `BLOCKED-OPUS56.md`):
beyond the `Isolated` bodies (`RawIsolatedProduct.omega_pointer_rank`) and the `closeRow`
non-isolated monoid (`GeminiCrossRootOmegaNonIsolated`), does `HasRankRaw (omegaPointer D) (a * ω)`
hold for every valid, stable, non-isolated body `D` with `0 < D.length` and
`HasRankRaw (base ++ D) a`?

The answer is **no**. The 2-row body
`D₃ = [([0, 1, 2, 3, 4], 2), ([2, 3, 4, 5], 1)]`
is valid, stable, non-empty, and non-isolated, with `HasRankRaw (base ++ D₃) (ω ^ ω)` (via 3
transient steps to `pat chain3`, where `chain3` is the depth-3 ordinary chain of `AstraA2.Witness`).
However, the first child `E (omegaPointer D₃) 1 = some (base ++ copies 3 D₃ 2)` reduces in 6
transient steps to `inflate (base ++ D₃) W₃`, where `W₃` is isolated and
`base ++ W₃ = copyWithChild`.
By suffix erasure (`RawFrozenSuffixCopy.erase_ranked`), isolated addition
(`RawIsolatedProduct.add_isolated`), and `AstraA2.child_lower_mul`, every rank `x` of
`omegaPointer D₃` satisfies
`ω ^ ω * ω < siblingOrdinal < ω ^ ω + siblingOrdinal * ω ≤ x`.
In particular, `¬ HasRankRaw (omegaPointer D₃) ((ω ^ ω) * ω)` holds unconditionally in ZFC.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawFrozenSuffixCopy
open RawIsolatedProduct RawRankBound
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- A 2-row valid, stable, non-isolated body whose `omegaPointer` strictly exceeds `a * ω`. -/
def D₃ : Pat :=
  [([0, 1, 2, 3, 4], 2), ([2, 3, 4, 5], 1)]

/-- The isolated 6-row suffix `W₃` appearing after 6 transient steps from `base ++ copies 3 D₃ 2`. -/
def W₃ : Pat :=
  [ ([0, 1, 2, 3, 4], 2),
    ([0, 1, 2, 3, 4, 5], 3),
    ([3, 4, 5, 6], 1),
    ([3, 4, 5, 6, 7], 2),
    ([3, 4, 5, 6, 7, 8], 3),
    ([0, 1, 2, 7, 8, 9], 3) ]

theorem D₃_pos : 0 < D₃.length := by decide

theorem D₃_valid : Valid (base ++ D₃) := valid_iff_syntax.mpr (by decide)

theorem D₃_stable : Stable (base ++ D₃) := stable_of_local (by decide)

theorem omegaPointer_D₃_valid : Valid (omegaPointer D₃) := valid_iff_syntax.mpr (by decide)

theorem omegaPointer_D₃_stable : Stable (omegaPointer D₃) := stable_of_local (by decide)

theorem D₃_not_isolated : ¬ Isolated D₃ := by
  intro h
  have hs : Shell ([2, 3, 4, 5], 1) := h ([2, 3, 4, 5], 1) (by decide)
  cases hs with
  | high hh =>
    have h2 : 3 ≤ 2 := hh 2 (by decide)
    omega

theorem D₃_moves_chain3 : moves 3 (base ++ D₃) = some (pat chain3) := by decide

theorem D₃_rank : HasRankRaw (base ++ D₃) (ω ^ ω) := by
  have h := rank_of_moves D₃_moves_chain3 (raw_theorem_O chain3)
  simpa [chain3, F.o] using h

theorem W₃_valid : Valid (base ++ W₃) := valid_iff_syntax.mpr (by decide)

theorem W₃_isolated : Isolated W₃ := by
  intro r hr
  simp only [W₃, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .root (z := [3, 4]) rfl (fun a ha => by simp at ha; omega)
  · exact .node (z := [3, 4, 5]) rfl (fun a ha => by simp at ha; omega)
  · exact .high (fun a ha => by simp at ha; omega)
  · exact .high (fun a ha => by simp at ha; omega)
  · exact .high (fun a ha => by simp at ha; omega)
  · exact .node (z := [7, 8, 9]) rfl (fun a ha => by simp at ha; omega)

theorem base_W₃_eq_copyWithChild : base ++ W₃ = copyWithChild := by decide

theorem copies2_moves :
    moves 6 (base ++ RawTransientClosure.copies 3 D₃ 2) = some (inflate (base ++ D₃) W₃) := by
  decide

theorem omegaPointer_D₃_child0 :
    E (omegaPointer D₃) 1 = some (base ++ RawTransientClosure.copies 3 D₃ 2) := by
  decide

theorem copies2_rank_lower {y : O}
    (hy : HasRankRaw (base ++ RawTransientClosure.copies 3 D₃ 2) y) :
    ω ^ ω + siblingOrdinal * ω ≤ y := by
  obtain ⟨z, hzy, hz⟩ := below_moves copies2_moves hy
  obtain ⟨r, hr⟩ := erase_ranked D₃_valid D₃_stable W₃_valid W₃_isolated ⟨z, hz⟩
  have hadd : HasRankRaw (inflate (base ++ D₃) W₃) (ω ^ ω + r) :=
    add_isolated D₃_valid D₃_stable W₃_valid W₃_isolated D₃_rank hr
  have hz_eq : z = ω ^ ω + r := hasRankRaw_unique hz hadd
  have hr_lower : siblingOrdinal * ω ≤ r :=
    child_lower_mul (base_W₃_eq_copyWithChild ▸ hr)
  calc
    ω ^ ω + siblingOrdinal * ω ≤ ω ^ ω + r := (add_le_add_iff_left (ω ^ ω)).2 hr_lower
    _ = z := hz_eq.symm
    _ ≤ y := hzy

theorem omegaPointer_D₃_rank_lower {x : O} (hx : HasRankRaw (omegaPointer D₃) x) :
    ω ^ ω + siblingOrdinal * ω ≤ x := by
  have hc : Raw.case (omegaPointer D₃) = .limit := by decide
  obtain ⟨y, hyx, hy⟩ := below_E 0 hc omegaPointer_D₃_child0 hx
  exact (copies2_rank_lower hy).trans hyx

theorem omega_pow_omega_mul_omega_lt_sibling : (ω ^ ω) * ω < siblingOrdinal := by
  have hfix : ω ^ siblingOrdinal = siblingOrdinal := sibling_least.1 0
  have hpos : 0 < siblingOrdinal := (opow_pos siblingOrdinal omega0_pos).trans_eq hfix
  have h1le : (1 : O) ≤ siblingOrdinal := Order.one_le_iff_pos.2 hpos
  have hωle : ω ≤ siblingOrdinal := by
    have h := opow_le_opow_right omega0_pos h1le
    rwa [opow_one, hfix] at h
  have hωωle : ω ^ ω ≤ siblingOrdinal :=
    (opow_le_opow_right omega0_pos hωle).trans_eq hfix
  have hlt : ω + 1 < ω ^ ω := by
    have h2lt : (2 : O) < ω := natCast_lt_omega0 2
    have hmul : ω + 1 < ω * (2 : O) := by
      rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
      exact (add_lt_add_iff_left ω).2 one_lt_omega0
    have hmul2 : ω * (2 : O) ≤ ω * ω := mul_le_mul_right h2lt.le ω
    have hsq : ω * ω = ω ^ (2 : O) := by
      rw [show (2 : O) = 1 + 1 by norm_num, opow_add, opow_one]
    have hpow : ω ^ (2 : O) ≤ ω ^ ω := opow_le_opow_right omega0_pos h2lt.le
    exact hmul.trans_le (hmul2.trans (hsq.trans_le hpow))
  calc
    (ω ^ ω) * ω = ω ^ (ω + 1) := (opow_add_one ω ω).symm
    _ < ω ^ siblingOrdinal := (isNormal_opow one_lt_omega0).strictMono (hlt.trans_le hωωle)
    _ = siblingOrdinal := hfix

theorem omegaPointer_D₃_rank_gt {x : O} (hx : HasRankRaw (omegaPointer D₃) x) :
    (ω ^ ω) * ω < x := by
  have h1 : siblingOrdinal < siblingOrdinal * ω := above_lambda
  have h2 : siblingOrdinal * ω ≤ ω ^ ω + siblingOrdinal * ω := le_add_self
  exact (omega_pow_omega_mul_omega_lt_sibling.trans h1).trans_le
    (h2.trans (omegaPointer_D₃_rank_lower hx))

/-- Unconditional ZFC refutation for `D₃`: `omegaPointer D₃` does not have rank `(ω ^ ω) * ω`. -/
theorem omegaPointer_D₃_not_mul_omega :
    ¬ HasRankRaw (omegaPointer D₃) ((ω ^ ω) * ω) := fun h =>
  lt_irrefl _ (omegaPointer_D₃_rank_gt h)

/-- Refutation of the universal `a * ω` law over valid, stable, non-empty bodies `D`. -/
theorem not_forall_omegaPointer_mul_omega :
    ¬ (∀ (D : Pat) (a : O), 0 < D.length → Valid (base ++ D) → Stable (base ++ D) →
        HasRankRaw (base ++ D) a → HasRankRaw (omegaPointer D) (a * ω)) := by
  intro hall
  exact omegaPointer_D₃_not_mul_omega (hall D₃ (ω ^ ω) D₃_pos D₃_valid D₃_stable D₃_rank)

/-- Refutation of the universal `a * ω` law over valid, stable, non-isolated bodies `D`
(even when `Valid (omegaPointer D)` and `Stable (omegaPointer D)` are also assumed). -/
theorem not_forall_nonisolated_omegaPointer_mul_omega :
    ¬ (∀ (D : Pat) (a : O), 0 < D.length → Valid (base ++ D) → Stable (base ++ D) →
        ¬ Isolated D → Valid (omegaPointer D) → Stable (omegaPointer D) →
        HasRankRaw (base ++ D) a → HasRankRaw (omegaPointer D) (a * ω)) := by
  intro hall
  exact omegaPointer_D₃_not_mul_omega
    (hall D₃ (ω ^ ω) D₃_pos D₃_valid D₃_stable D₃_not_isolated
      omegaPointer_D₃_valid omegaPointer_D₃_stable D₃_rank)

/-- Conditional on `omegaPointer D₃` being ranked, its rank strictly exceeds `(ω ^ ω) * ω`
(in fact it is at least `ω ^ ω + siblingOrdinal * ω`). -/
theorem omegaPointer_D₃_strict_of_ranked (hr : ∃ b, HasRankRaw (omegaPointer D₃) b) :
    ∃ b, HasRankRaw (omegaPointer D₃) b ∧ (ω ^ ω) * ω < b :=
  let ⟨b, hb⟩ := hr
  ⟨b, hb, omegaPointer_D₃_rank_gt hb⟩

end LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral

#print axioms LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.D₃_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.copies2_rank_lower
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.omegaPointer_D₃_rank_lower
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.omegaPointer_D₃_rank_gt
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.omegaPointer_D₃_not_mul_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.not_forall_omegaPointer_mul_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.not_forall_nonisolated_omegaPointer_mul_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.omegaPointer_D₃_strict_of_ranked
