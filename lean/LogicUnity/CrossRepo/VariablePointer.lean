import LogicUnity.CrossRepo.SmallPointer

/-! A literal copied-suffix pointer with context-dependent increments.
Cofinality of the increments, not just unboundedly many copies, is
necessary and sufficient for the first long-partner value under this
shape of additive rank rule. -/
namespace LogicUnity.CrossRepo.SmallPointer
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA6
open BlockAmplification
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- Running total under the nth copied suffix's ordinal increment. -/
noncomputable def totals (β : O) (δ : ℕ → O) : ℕ → O
  | 0 => β
  | n+1 => totals β δ n + δ n

theorem totals_mono (β : O) (δ : ℕ → O) : Monotone (totals β δ) :=
  monotone_nat_of_le_succ (fun _ => le_self_add)

theorem dyadic_sup (f : ℕ → O) (mono : Monotone f) :
    (⨆ n : ℕ, f (2^(n+1))) = ⨆ n : ℕ, f n := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => Ordinal.le_iSup f (2^(n+1))
  · apply Ordinal.iSup_le
    intro n
    have le : n ≤ 2^(n+1) := by have := Nat.lt_two_pow_self (n:=n+1); omega
    exact (mono le).trans (Ordinal.le_iSup (fun n => f (2^(n+1))) n)

/-- Only the exact copied blocks enter the premise. The nth copy can
contribute a different ordinal increment, proved from its context. -/
theorem rank_variable_suffix {U B : Pat} {h : ℕ} {β : O} {δ : ℕ → O}
    (basePrefix : base <+: U) (address : U.length+1 = h)
    (pos : 0 < B.length) (entries : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ h+B.length)
    (localPrefix : LocallyStable U) (localSuffix : LocallyStable (U++B))
    (rankPrefix : HasRankRaw U β)
    (appendRank : ∀ (n : ℕ) {ξ : O},
      let D := (suffixLayout h B pos entries).blocks h n
      Stable (U++D) → HasRankRaw (U++D) ξ →
        HasRankRaw ((U++D)++B.map (mapRow (sh h D.length))) (ξ+δ n)) :
    HasRankRaw ((U++B)++[nodeRow h ((U++B).length+1)]) (⨆ n, totals β δ n) := by
  let layout := suffixLayout h B pos entries
  have baseLen : 2 ≤ U.length := basePrefix.length_le
  have h3 : 3 ≤ h := by omega
  have ranks (n : ℕ) : HasRankRaw (U++layout.blocks h n) (totals β δ n) := by
    induction n with
    | zero => simpa [Layout.blocks,totals] using rankPrefix
    | succ n ih =>
      have step := appendRank n
        (stable_of_local (blocks_local address pos entries localPrefix localSuffix n)) ih
      rw [totals,Layout.blocks,←List.append_assoc]
      have len := layout.blocks_len (a:=h) le_rfl n
      change (layout.blocks h n).length = B.length*n at len
      change HasRankRaw ((U++layout.blocks h n)++
        B.map (mapRow (sh h (h+B.length*n-h)))) _
      change HasRankRaw ((U++layout.blocks h n)++
        B.map (mapRow (sh h (layout.blocks h n).length))) _ at step
      rw [len] at step
      simpa only [Nat.add_sub_cancel_left] using step
  have kind : Raw.case ((U++B)++[nodeRow h ((U++B).length+1)]) = .limit := by
    obtain ⟨T,rfl⟩ := basePrefix
    rw [List.append_assoc base,case_node,if_neg (by omega)]
  rw [←dyadic_sup _ (totals_mono β δ)]
  exact .lim _ _ kind (fun m => E_suffix address h3 pos entries _ (m+1))
    (fun m => ranks (2^(m+1)))

theorem totals_uniform_bound (β d : O) (δ : ℕ → O) (bound : ∀ n, δ n ≤ d) (n : ℕ) :
    totals β δ n ≤ β+d*n := by
  induction n with
  | zero => simp [totals]
  | succ n ih =>
    rw [totals,Nat.cast_succ,mul_add_one,←add_assoc]
    exact add_le_add ih (bound n)

theorem sup_totals_bounded_below_long {β d : O} {δ : ℕ → O}
    (hβ : β < longMinimum 1) (hd : d < longMinimum 1) (bound : ∀ n, δ n ≤ d) :
    (⨆ n, totals β δ n) < longMinimum 1 := by
  have lim : (⨆ n, totals β δ n) ≤ β+d*ω := by
    apply Ordinal.iSup_le
    intro n
    exact (totals_uniform_bound β d δ bound n).trans
      (add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 n).le d))
  exact lim.trans_lt (repeated_rank_below_long hβ hd)

private theorem long_isPrincipal : IsPrincipal (·+·) (longMinimum 1) := by
  have hR : presents (·≤1) true (canon (·≤1) true) := presents_canon _ _
  have fixed : (ω : O)^(longMinimum 1)=longMinimum 1 :=
    ((longPartner_iff hR 0).mp (longMinimum_least hR 0).1).1
  exact fixed ▸ isPrincipal_add_omega0_opow (longMinimum 1)

theorem totals_below_first_long {β : O} {δ : ℕ → O}
    (hβ : β < longMinimum 1) (below : ∀ n, δ n < longMinimum 1) (n : ℕ) :
    totals β δ n < longMinimum 1 := by
  induction n with
  | zero => exact hβ
  | succ n ih => exact long_isPrincipal ih (below n)

theorem sup_totals_at_first_long {β : O} {δ : ℕ → O}
    (hβ : β < longMinimum 1) (below : ∀ n, δ n < longMinimum 1) :
    (⨆ n, totals β δ n) = longMinimum 1 ↔ (⨆ n, δ n) = longMinimum 1 := by
  have leδ : (⨆ n, δ n) ≤ longMinimum 1 := Ordinal.iSup_le fun n => (below n).le
  constructor
  · intro eq
    by_contra! ne
    have lt := lt_of_le_of_ne leδ ne
    have bound := sup_totals_bounded_below_long hβ lt (fun n => Ordinal.le_iSup δ n)
    rw [eq] at bound
    exact lt_irrefl _ bound
  · intro e
    apply le_antisymm (Ordinal.iSup_le fun n => (totals_below_first_long hβ below n).le)
    rw [←e]
    apply Ordinal.iSup_le
    intro n
    have h : δ n ≤ totals β δ (n+1) := by rw [totals]; exact le_add_self
    exact h.trans (Ordinal.le_iSup (totals β δ) (n+1))

/-- For genuinely positive increments, landing at L(1) itself
already forces every finite increment to stay strictly below L(1). -/
theorem sup_totals_at_first_long_positive {β : O} {δ : ℕ → O}
    (hβ : β < longMinimum 1) (pos : ∀ n, 0 < δ n) :
    (⨆ n, totals β δ n) = longMinimum 1 ↔
      (∀ n, δ n < longMinimum 1) ∧ (⨆ n, δ n) = longMinimum 1 := by
  constructor
  · intro eq
    have below (n : ℕ) : δ n < longMinimum 1 := by
      have le : δ n ≤ totals β δ (n+1) := by rw [totals]; exact le_add_self
      have h : totals β δ (n+1) < totals β δ (n+2) :=
        lt_add_of_pos_right _ (pos (n+1))
      exact le.trans_lt (h.trans_le ((Ordinal.le_iSup (totals β δ) (n+2)).trans_eq eq))
    exact ⟨below,(sup_totals_at_first_long hβ below).1 eq⟩
  · exact fun ⟨below,e⟩ => (sup_totals_at_first_long hβ below).2 e

/-- A sequence of increasing principal increments absorbs the entire
previous total, so its running totals read the staircase itself. -/
theorem principal_staircase_totals (β : O) (δ : ℕ → O)
    (first : β < δ 0) (strict : StrictMono δ) (P : ∀ n, IsPrincipal (·+·) (δ n))
    (n : ℕ) : totals β δ (n+1) = δ n := by
  induction n with
  | zero => exact (P 0).add_eq_right first
  | succ n ih =>
    rw [totals,ih]
    exact (P (n+1)).add_eq_right (strict (Nat.lt_succ_self _))

end LogicUnity.CrossRepo.SmallPointer
