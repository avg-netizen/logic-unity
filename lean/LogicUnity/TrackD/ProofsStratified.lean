import LogicUnity.TrackD.ProofsFrames
import Proofs.III25.DyadicProjection

/-!
# LogicUnity.TrackD.ProofsStratified

Track D, round 3 (notes D-R03): the stratified self-frame.

A set `A` of indices is a *level* when applications keep it (`y * a ∈ A` for `a ∈ A`).
A predicate `P` on indices is `A`-invariant when `P (a * b) ↔ P b` for all `a ∈ A`: the
knowledge, at index `b`, of one sentence that every `a ∈ A` fixes.

* `strat_additive` — on a seeded left self-distributive table, an `A`-invariant predicate
  is invariant under *adding* any element of `A`.
* `additive_strat` — conversely, if `a * b ∈ b + A` for `a ∈ A`, a predicate invariant
  under adding elements of `A` is `A`-invariant.
* `flat_strat_iff` — on the associative seeded table with right identity the two notions
  coincide for every `A` (there `a * b = b + a`).
* `dyadic_level_ideal`, `dyadic_level_fix` — on the Laver tables of the upstream
  development (`Proofs.III25.value (2^n)`), the multiples of `2^k` satisfy both
  hypotheses.
* `laver4_evens` — the instance `A₂`, `A = {0, 2}`, by evaluation.

So the predicates that are invariant at level `2^k` are those of the residue mod `2^k`,
for the Laver table and for addition alike.
-/

namespace LogicUnity.TrackD

variable {N : ℕ} {hpos : 0 < N}

/-- `P` is invariant under left translation by the elements of `A`. -/
def StratInvariant (T : SeededTable N hpos) (A : Fin N → Prop) (P : Fin N → Prop) : Prop :=
  ∀ a b, A a → (P (T.op a b) ↔ P b)

/-- `P` is invariant under adding the elements of `A`. -/
def AddInvariant (hpos : 0 < N) (A : Fin N → Prop) (P : Fin N → Prop) : Prop :=
  ∀ a x, A a → (P ((S hpos)^[a.val] x) ↔ P x)

section ld

variable (T : SeededTable N hpos) (hld : IsLeftDistributive T.op)
variable (A : Fin N → Prop) (hA : ∀ y a, A a → A (T.op y a))

include hld hA in
/-- If `P` is `A`-invariant, so is `P ∘ successor`. -/
theorem strat_succ {P : Fin N → Prop} (hP : StratInvariant T A P) :
    StratInvariant T A (fun b => P (S hpos b)) := by
  intro a b ha
  show P (S hpos (T.op a b)) ↔ P (S hpos b)
  rw [← seed_eq T (T.op a b), ← seed_eq T b]
  -- P (b*1) ↔ P (a*(b*1)) = P ((a*b)*(a*1)) = P (((a*b)*a)*((a*b)*1)) ↔ P ((a*b)*1)
  have h1 : P (T.op a (T.op b (one hpos))) ↔ P (T.op b (one hpos)) := hP a _ ha
  have h2 : T.op a (T.op b (one hpos)) =
      T.op (T.op (T.op a b) a) (T.op (T.op a b) (one hpos)) := by
    rw [hld a b (one hpos), hld (T.op a b) a (one hpos)]
  have h3 : P (T.op (T.op (T.op a b) a) (T.op (T.op a b) (one hpos))) ↔
      P (T.op (T.op a b) (one hpos)) := hP _ _ (hA (T.op a b) a ha)
  rw [h2] at h1
  exact h3.symm.trans h1

include hld hA in
theorem strat_iter {P : Fin N → Prop} (hP : StratInvariant T A P) :
    ∀ k : ℕ, StratInvariant T A (fun b => P ((S hpos)^[k] b))
  | 0 => hP
  | k + 1 => by
    have h := strat_succ T hld A hA (strat_iter hP k)
    intro a b ha
    have := h a b ha
    simpa only [Function.iterate_succ_apply] using this

theorem iter_val_zero (a : Fin N) : (S hpos)^[a.val] (zero hpos) = a := by
  ext
  rw [iter_val]
  simp [zero, Nat.mod_eq_of_lt a.isLt]

include hld hA in
/-- **Stratified invariance implies additive invariance** on a seeded left
self-distributive table. -/
theorem strat_additive {P : Fin N → Prop} (hP : StratInvariant T A P) : AddInvariant hpos A P := by
  intro a x ha
  obtain ⟨k, rfl⟩ := reach (hpos := hpos) (one hpos) x
  -- (S^a) (S^k 1) = S^k (S a)
  have hcomm : (S hpos)^[a.val] ((S hpos)^[k] (one hpos)) = (S hpos)^[k] (S hpos a) := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, ← S_zero,
      ← Function.iterate_succ_apply, Function.iterate_succ_apply', iter_val_zero]
  rw [hcomm]
  have h := strat_iter T hld A hA hP k a (one hpos) ha
  rw [seed_eq] at h
  exact h

end ld

/-- **Additive invariance implies stratified invariance** when the elements of `A` act
trivially modulo `A`. -/
theorem additive_strat (T : SeededTable N hpos) (A : Fin N → Prop)
    (hfix : ∀ a b, A a → ∃ a', A a' ∧ T.op a b = (S hpos)^[a'.val] b)
    {P : Fin N → Prop} (hP : AddInvariant hpos A P) : StratInvariant T A P := by
  intro a b ha
  obtain ⟨a', ha', h⟩ := hfix a b ha
  rw [h]
  exact hP a' b ha'

/-- The flat neighbour: on the associative seeded table with right identity, stratified
invariance is additive invariance, for every `A`. -/
theorem flat_strat_iff (hN : 2 ≤ N) (T : SeededTable N hpos) (ha : IsAssociative T.op)
    (hz : ∀ a, T.op a (zero hpos) = a) (A : Fin N → Prop) (P : Fin N → Prop) :
    StratInvariant T A P ↔ AddInvariant hpos A P := by
  have hadd := associative_cyclic_table_is_add hpos hN T ha hz
  have hop : ∀ a b, T.op a b = (S hpos)^[a.val] b := by
    intro a b
    ext
    rw [hadd, iter_val, Nat.add_comm]
  constructor
  · intro h a x hA
    rw [← hop]
    exact h a x hA
  · intro h a b hA
    rw [hop]
    exact h a b hA

/-! ### The two hypotheses on the dyadic Laver tables (upstream development) -/

open Proofs.III25 in
/-- Applications keep the level: if `2^k ∣ a` then `2^k ∣ y ⋆ a` in the table of size
`2^n`. -/
theorem dyadic_level_ideal {k n y a : ℕ} (hk : k ≤ n) (yp : 0 < y) (yN : y ≤ 2 ^ n)
    (ap : 0 < a) (aN : a ≤ 2 ^ n) (ha : 2 ^ k ∣ a) : 2 ^ k ∣ value (2 ^ n) y a := by
  have mp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hom := dyadic_projection (N := 2 ^ n) k (Nat.pow_dvd_pow 2 hk)
  have hv := (value_range yp yN ap aN).1
  rw [← positiveResidue_top_iff mp hv, hom y a yp yN ap aN,
    (positiveResidue_top_iff mp ap).2 ha]
  exact dyadic_top k _ (positiveResidue_pos _ _) (positiveResidue_le mp _)

open Proofs.III25 in
/-- Elements of the level act trivially below it: if `2^k ∣ a` then `a ⋆ b ≡ b`
modulo `2^k`. -/
theorem dyadic_level_fix {k n a b : ℕ} (hk : k ≤ n) (ap : 0 < a) (aN : a ≤ 2 ^ n)
    (bp : 0 < b) (bN : b ≤ 2 ^ n) (ha : 2 ^ k ∣ a) :
    PositiveResidue (2 ^ k) (value (2 ^ n) a b) = PositiveResidue (2 ^ k) b := by
  have mp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hom := dyadic_projection (N := 2 ^ n) k (Nat.pow_dvd_pow 2 hk)
  rw [hom a b ap aN bp bN, (positiveResidue_top_iff mp ap).2 ha]
  exact (value_source (2 ^ k)).top (positiveResidue_pos _ _) (positiveResidue_le mp _)

/-! ### The instance `A₂` -/

/-- The even indices of `Fin 4`. -/
def evens4 (a : Fin 4) : Prop := a.val % 2 = 0

instance : DecidablePred evens4 := fun a => by unfold evens4; infer_instance

theorem laver4_ideal : ∀ y a : Fin 4, evens4 a → evens4 (laver4.op y a) := by
  unfold laver4; decide

theorem laver4_fix : ∀ a b : Fin 4, evens4 a →
    ∃ a' : Fin 4, evens4 a' ∧ laver4.op a b = (S (by decide : 0 < 4))^[a'.val] b := by
  unfold laver4; decide

/-- On `A₂`: a predicate is invariant under application of the even indices iff it is
invariant under adding them — iff it depends on the parity of the index only. -/
theorem laver4_evens (P : Fin 4 → Prop) :
    StratInvariant laver4 evens4 P ↔ AddInvariant (by decide) evens4 P :=
  ⟨strat_additive laver4 laver4_ld evens4 laver4_ideal,
   additive_strat laver4 evens4 laver4_fix⟩

end LogicUnity.TrackD

#print axioms LogicUnity.TrackD.strat_additive
#print axioms LogicUnity.TrackD.flat_strat_iff
#print axioms LogicUnity.TrackD.dyadic_level_ideal
#print axioms LogicUnity.TrackD.dyadic_level_fix
#print axioms LogicUnity.TrackD.laver4_evens
