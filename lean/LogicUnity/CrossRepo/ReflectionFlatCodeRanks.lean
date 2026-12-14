import Mathlib.SetTheory.ZFC.Ordinal

/-! Set-theoretic ranks of the flat codes at the G31 last source cut.
The bases, ordered pairs, and finite graphs are actual `ZFSet` objects.
No assertion about satisfaction, virtual embeddings, or forcing is made here. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.FlatCode

universe u
open Ordinal Order ZFSet

theorem pair_rank_bound {x y : ZFSet.{u}} {r : Ordinal.{u}}
    (hx : x.rank ≤ r) (hy : y.rank ≤ r) : (pair x y).rank ≤ succ (succ r) := by
  rw [pair, rank_pair, rank_singleton, rank_pair]
  exact max_le (succ_le_succ (succ_le_succ hx))
    (succ_le_succ (max_le (succ_le_succ hx) (succ_le_succ hy)))

theorem pair_rank_of_le {x y : ZFSet.{u}} (h : x.rank ≤ y.rank) :
    (pair x y).rank = succ (succ y.rank) := by
  rw [pair, rank_pair, rank_singleton, rank_pair]
  rw [max_eq_right (succ_le_succ h), max_eq_right (succ_le_succ (succ_le_succ h))]

theorem pair_below {x y : ZFSet.{u}} {q : Ordinal.{u}}
    (closed : ∀ a < q, succ a < q) (hx : x.rank < q) (hy : y.rank < q) :
    (pair x y).rank < q := by
  let r := max x.rank y.rank
  have rq : r < q := max_lt hx hy
  exact (pair_rank_bound (le_max_left ..) (le_max_right ..)).trans_lt (closed _ (closed _ rq))

abbrev Point (q : Ordinal.{u}) := Set.Iio q ⊕ Fin 3

/-- Replace the actual endpoints q,q+1,q+2 by three finite sentinels. -/
noncomputable def point {q : Ordinal.{u}} : Point q → ZFSet.{u}
  | .inl a => pair ((0 : Ordinal.{u}).toZFSet) a.val.toZFSet
  | .inr i => pair ((1 : Ordinal.{u}).toZFSet) (i.val : Ordinal.{u}).toZFSet

theorem point_injective (q : Ordinal.{u}) : Function.Injective (@point q) := by
  intro x y eq
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      change pair _ i.val.toZFSet = pair _ j.val.toZFSet at eq
      exact congrArg Sum.inl (Subtype.ext (toZFSet_injective (pair_inj.mp eq).2))
    | inr j =>
      have h : (0 : Ordinal.{u}) = 1 := toZFSet_injective (pair_inj.mp eq).1
      exact (zero_ne_one h).elim
  | inr i =>
    cases y with
    | inl j =>
      have h : (1 : Ordinal.{u}) = 0 := toZFSet_injective (pair_inj.mp eq).1
      exact (one_ne_zero h).elim
    | inr j =>
      have h : (i.val : Ordinal.{u}) = j.val := toZFSet_injective (pair_inj.mp eq).2
      exact congrArg Sum.inr (Fin.ext (by exact_mod_cast h))

theorem point_below {q : Ordinal.{u}} (big : ω ≤ q)
    (closed : ∀ a < q, succ a < q) (a : Point q) : (point a).rank < q := by
  have nat (i : ℕ) : (i : Ordinal.{u}) < q := (natCast_lt_omega0 i).trans_le big
  cases a with
  | inl a =>
    apply pair_below closed
    · simpa using nat 0
    · rw [rank_toZFSet]
      exact a.prop
  | inr i =>
    apply pair_below closed
    · simpa using nat 1
    · simpa using nat i.val

/-- A finite word is a single set of (position, entry) pairs:
its arity does not become the nesting depth of a pair code. -/
noncomputable def graph {n : ℕ} (f : Fin n → ZFSet.{u}) : ZFSet.{u} :=
  range (fun i => pair ((i.val : Ordinal.{u}).toZFSet) (f i))

theorem graph_rank_bound {n : ℕ} (f : Fin n → ZFSet.{u}) {r : Ordinal.{u}}
    (hi : ∀ i : Fin n, (i.val : Ordinal.{u}) ≤ r) (hf : ∀ i, (f i).rank ≤ r) :
    (graph f).rank ≤ succ (succ (succ r)) := by
  apply rank_le_iff.mpr
  intro y hy
  obtain ⟨i,rfl⟩ := mem_range.mp hy
  exact (pair_rank_bound (by simpa using hi i) (hf i)).trans_lt (lt_succ _)

theorem graph_rank_below {n : ℕ} {q : Ordinal.{u}} (big : ω ≤ q)
    (closed : ∀ a < q, succ a < q)
    (f : Fin n → ZFSet.{u}) (hf : ∀ i, (f i).rank < q) : (graph f).rank < q := by
  let g (i : Fin n) : Ordinal.{u} := max (i.val : Ordinal.{u}) (f i).rank
  let r := (Finset.univ : Finset (Fin n)).sup g
  have qr : r < q := by
    apply (Finset.sup_lt_iff (omega0_pos.trans_le big)).mpr
    intro i _
    exact max_lt ((natCast_lt_omega0 i.val).trans_le big) (hf i)
  have ib (i : Fin n) : g i ≤ r := Finset.le_sup (f := g) (Finset.mem_univ i)
  exact (graph_rank_bound f (fun i => (le_max_left ..).trans (ib i))
    (fun i => (le_max_right ..).trans (ib i))).trans_lt (closed _ (closed _ (closed _ qr)))

/-- One flat table can contain unboundedly many entries of rank below q;
its rank is at most q, not q plus the number of entries. -/
theorem flat_table_rank {q : Ordinal.{u}} (table : ZFSet.{u})
    (h : ∀ y ∈ table, y.rank < q) : table.rank ≤ q :=
  rank_le_iff.mpr h

noncomputable def nestedPair (z : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => z
  | n + 1 => pair z (nestedPair z n)

/-- Contrast with a nested-pair encoding: each occurrence of an
endpoint at rank r can cost two more levels, with no uniform margin. -/
theorem nestedPair_rank (z : ZFSet.{u}) (n : ℕ) :
    (nestedPair z n).rank = z.rank + ((2 * n : ℕ) : Ordinal.{u}) := by
  induction n with
  | zero => simp [nestedPair]
  | succ n ih =>
    have h : z.rank ≤ (nestedPair z n).rank := ih ▸ le_self_add
    rw [nestedPair, pair_rank_of_le h, ih]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.cast_add]
    simp only [succ_eq_add_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two]

end LogicUnity.CrossRepo.ReflectionCertificates.FlatCode

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FlatCode.point_injective
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FlatCode.point_below
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FlatCode.graph_rank_below
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FlatCode.flat_table_rank
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FlatCode.nestedPair_rank
