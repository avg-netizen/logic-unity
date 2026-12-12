import LogicUnity.CrossRepo.LongPartner
import LogicUnity.Lanes.AstraA6.BlockGainSteps
import LogicUnity.Lanes.AstraA6.FiniteVeblenCoordinates

/-! A terminal pointer into a repeatable raw suffix. If each relocated copy adds a
fixed ordinal, the terminal pointer has an exact rank given by multiplication by ω. -/
namespace LogicUnity.CrossRepo.SmallPointer

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA6
open BlockAmplification LogicUnity.Lanes.AstraA2.Operators
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- The positive E children of a suffix pointer repeat the suffix dyadically.
An additive rank rule for shifted copies therefore determines its exact rank. -/
theorem rank_repeated_suffix {U B : Pat} {h : ℕ} {β δ : O}
    (basePrefix : base <+: U) (address : U.length + 1 = h)
    (pos : 0 < B.length) (entries : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ h + B.length)
    (localPrefix : LocallyStable U) (localSuffix : LocallyStable (U ++ B))
    (rankPrefix : HasRankRaw U β)
    (appendRank : ∀ (D : Pat) {ξ : O}, Stable (U ++ D) → HasRankRaw (U ++ D) ξ →
      HasRankRaw ((U ++ D) ++ B.map (mapRow (sh h D.length))) (ξ + δ)) :
    HasRankRaw ((U ++ B) ++ [nodeRow h ((U ++ B).length + 1)]) (β + δ * ω) := by
  let layout := suffixLayout h B pos entries
  have hbase : 2 ≤ U.length := basePrefix.length_le
  have h3 : 3 ≤ h := by omega
  have ranks (n : ℕ) : HasRankRaw (U ++ layout.blocks h n) (β + δ * n) := by
    induction n with
    | zero => simpa [Layout.blocks] using rankPrefix
    | succ n ih =>
      have step := appendRank (layout.blocks h n)
        (stable_of_local (blocks_local address pos entries localPrefix localSuffix n)) ih
      rw [Nat.cast_succ, mul_add_one, ← add_assoc, Layout.blocks, ← List.append_assoc]
      have len := layout.blocks_len (a := h) le_rfl n
      change (layout.blocks h n).length = B.length * n at len
      change HasRankRaw ((U ++ layout.blocks h n) ++
        B.map (mapRow (sh h (h + B.length * n - h)))) _
      simpa only [Nat.add_sub_cancel_left, len] using step
  have limitCase : Raw.case ((U ++ B) ++ [nodeRow h ((U ++ B).length + 1)]) = .limit := by
    obtain ⟨tail, rfl⟩ := basePrefix
    rw [List.append_assoc base, case_node, if_neg (by omega)]
  have dyadic : (⨆ m : ℕ, δ * ((2 ^ (m + 1) : ℕ) : O)) = δ * ω := by
    rw [← iSup_mul_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n : ℕ => δ * (n : O)) (2 ^ (m + 1))
    · refine Ordinal.iSup_le fun m => ?_
      have hm : m ≤ 2 ^ (m + 1) := by
        have hpow := Nat.lt_two_pow_self (n := m + 1)
        omega
      exact (mul_le_mul_right (by exact_mod_cast hm) δ).trans (Ordinal.le_iSup _ m)
  rw [← dyadic, Ordinal.add_iSup]
  exact .lim _ _ limitCase (fun m => E_suffix address h3 pos entries _ (m + 1))
    (fun m => ranks (2 ^ (m + 1)))

/-- A fixed ordinal increment below the first long-partner base stays below
it even after a full dyadic fan. -/
theorem repeated_rank_below_long {β δ : O} (hβ : β < longMinimum 1) (hδ : δ < longMinimum 1) :
    β + δ * ω < longMinimum 1 := by
  let L := longMinimum 1
  have hR : presents (· ≤ 1) true (canon (· ≤ 1) true) := presents_canon _ _
  have fixed : (ω : O) ^ L = L := ((longPartner_iff hR 0).mp (longMinimum_least hR 0).1).1
  have below : δ * ω < L := calc
    δ * ω ≤ ω ^ δ * ω := mul_le_mul_left (right_le_opow δ one_lt_omega0) ω
    _ = ω ^ (δ + 1) := (opow_add_one ω δ).symm
    _ < L := ((isNormal_opow one_lt_omega0).strictMono ((epsilon_is_limit fixed).add_one_lt hδ)).trans_eq fixed
  exact (show IsPrincipal (· + ·) L from fixed ▸ isPrincipal_add_omega0_opow L) hβ below

/-- A return to the first of two sibling roots, over any locally stable prefix. -/
def siblingPointer (U : Pat) : Pat :=
  let a := U.length + 1
  (U ++ [nodeRow 0 a, nodeRow 0 (a + 1)]) ++ [nodeRow a (a + 2)]

theorem rank_sibling_pointer {R : Pat} {β : O}
    (loc : LocallyStable (base ++ R)) (rank : HasRankRaw (base ++ R) β) :
    HasRankRaw (siblingPointer (base ++ R)) (β + ω) := by
  let U := base ++ R
  let a := U.length + 1
  let B := [nodeRow 0 a, nodeRow 0 (a + 1)]
  have h3 : 3 ≤ a := by simp [a, U, base]
  have nr (j : ℕ) : Local base (nodeRow 0 j) := by simp [Local, nodeRow, base, fromEnd]
  have entries : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ a + B.length := by
    intro r hr
    simp [B] at hr
    rcases hr with rfl | rfl <;> intro x hx <;> simp [nodeRow] at hx <;> simp [B] <;> omega
  have stableBlock : LocallyStable (U ++ B) := by
    intro r hr hs
    rcases List.mem_append.mp hr with h | h
    · exact local_append (loc r h hs) B
    · simp [B] at h
      rcases h with rfl | rfl
      · simpa [U, List.append_assoc] using local_append (nr a) (R ++ B)
      · simpa [U, List.append_assoc] using local_append (nr (a + 1)) (R ++ B)
  have succRank (D : Pat) (j : ℕ) {ξ : O} (hr : HasRankRaw (base ++ (R ++ D)) ξ) :
      HasRankRaw ((base ++ (R ++ D)) ++ [nodeRow 0 j]) (ξ + 1) :=
    .succ (by rw [case_node]; rfl) (by simpa only [List.dropLast_concat] using hr)
  have copiedRank (D : Pat) {ξ : O} (_ : Stable (U ++ D)) (hr : HasRankRaw (U ++ D) ξ) :
      HasRankRaw ((U ++ D) ++ B.map (mapRow (sh a D.length))) (ξ + 2) := by
    have one := succRank D (a + D.length) (by simpa only [U, List.append_assoc] using hr)
    have two := succRank (D ++ [nodeRow 0 (a + D.length)]) (a + D.length + 1)
      (by simpa only [List.append_assoc] using one)
    have shift : B.map (mapRow (sh a D.length)) =
        [nodeRow 0 (a + D.length), nodeRow 0 (a + D.length + 1)] := by
      simp [B, mapRow, nodeRow, sh, show 0 < a by omega, show 1 < a by omega,
        show 2 < a by omega, show ¬ a + 1 + 1 < a by omega, Nat.add_right_comm]
    simpa [U, shift, List.append_assoc, add_assoc, one_add_one_eq_two] using two
  have H := rank_repeated_suffix (U := U) (B := B) (h := a) (δ := 2)
    (List.prefix_append base R) rfl (by simp [B]) entries loc stableBlock rank copiedRank
  have len : (U ++ B).length + 1 = a + 2 := by simp [a, B]
  rw [len, show (2 : O) * ω = ω by simpa using (Ordinal.natCast_mul_omega0 (n := 2) (by decide))] at H
  exact H

/-- This literal five-row pattern points past the second root to the first. -/
theorem five_row_test :
    siblingPointer base = base ++ [([0, 1, 2, 3, 4], 2), ([0, 1, 2, 4, 5], 2),
      ([0, 1, 2, 3, 5, 6], 3)] ∧
    (siblingPointer base).length < Named.bo.length ∧
    HasRankRaw (siblingPointer base) ω := by
  have loc : LocallyStable (base ++ []) := by simp [LocallyStable, base, suitable]
  exact ⟨rfl, by decide, by simpa using rank_sibling_pointer loc (.zero rfl)⟩

/-- Every rank of this literal example falls strictly below the first long partner. -/
theorem five_row_no_long_partner {R : Rows} (hR : presents (· ≤ 1) true R) {α : O}
    (rank : HasRankRaw (siblingPointer base) α) : ¬ ∃ a ≤ α, ∃ b, LongPartner R 0 a b := by
  have h : α = ω := hasRankRaw_unique rank five_row_test.2.2
  have below : ω < longMinimum 1 :=
    omega_lt_of_epsilon ((longPartner_iff hR 0).mp (longMinimum_least hR 0).1).1
  rintro ⟨a, le, b, partner⟩
  exact below.not_ge ((longMinimum_least hR 0).2 ⟨b, partner⟩ |>.trans (h ▸ le))

/-- Pointing to the first row of a whole foreign gadget repeats all its M moves
in each copy. The exact increment at the outer limit is `S · ω`. -/
theorem rank_foreign_pointer {R : Pat} {β : O}
    (loc : LocallyStable (base ++ R)) (bounded : BlockRowsBounded (base ++ R))
    (rank : HasRankRaw (base ++ R) β) :
    let U := base ++ R
    let a := U.length + 1
    HasRankRaw ((U ++ gadget a) ++ [nodeRow a (a + 5)]) (β + smallVeblenOrdinal * ω) := by
  let U := base ++ R
  let a := U.length + 1
  let B := gadget a
  have h3 : 3 ≤ a := by simp [a, U, base]
  have hlen : B.length = 5 := by simp [B, gadget, flatStart]
  have blockBound : BlockRowsBounded (U ++ B) := by
    apply blockRowsBounded_append_iff.mpr
    refine ⟨bounded, ?_⟩
    intro i hi
    rw [hlen] at hi
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    all_goals
      simp [B, gadget, flatStart, Foreign.foreign, BlockRowBounded, nodeRow,
        suitable, show a ≠ 0 by omega]
      dsimp [a]
      omega
  have entries : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ a + B.length := by
    intro r hr x hx
    simpa [a, Nat.add_right_comm] using blockRowsBounded_entries blockBound r (List.mem_append_right U hr) x hx
  have stableBlock : Stable (U ++ B) := by
    rw [show U ++ B = (U ++ flatStart a) ++ [Foreign.foreign a] by simp [B, gadget, List.append_assoc]]
    exact stable_append_unsuitable (Foreign.flat_stable rfl (stable_of_local loc))
      (by simp [Foreign.foreign, suitable])
  have localBlock := locally_of_stable (show Stable (base ++ (R ++ B)) by
    simpa only [U, List.append_assoc] using stableBlock) (by
      simpa only [U, List.append_assoc] using blockRowsBounded_addresses blockBound)
  have copiedRank (D : Pat) {ξ : O} (hs : Stable (U ++ D)) (hr : HasRankRaw (U ++ D) ξ) :
      HasRankRaw ((U ++ D) ++ B.map (mapRow (sh a D.length))) (ξ + candidate) := by
    have shift : B.map (mapRow (sh a D.length)) = gadget (a + D.length) := by
      simp (disch := omega) [B, gadget, flatStart, Foreign.foreign, mapRow, nodeRow, sh,
        show a ≠ 0 by omega, show 0 < a by omega, show 1 < a by omega,
        show 2 < a by omega, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      omega
    have addr : (base ++ (R ++ D)).length + 1 = a + D.length := by simp [a, U]; omega
    rw [shift, show U ++ D = base ++ (R ++ D) by simp [U, List.append_assoc]]
    exact rank_gadget addr (by simpa only [U, List.append_assoc] using hs)
      (by simpa only [U, List.append_assoc] using hr)
  have H := rank_repeated_suffix (U := U) (B := B) (h := a) (δ := candidate)
    (List.prefix_append base R) rfl (by rw [hlen]; decide) entries loc
    (by simpa only [U, List.append_assoc] using localBlock) rank copiedRank
  have addr : (U ++ B).length + 1 = a + 5 := by simp [a, hlen, Nat.add_right_comm]
  rw [addr, candidate_eq_smallVeblenOrdinal] at H
  exact H

/-- A literal example of the `S · ω` rank, without any assumptions on a prefix. -/
theorem foreign_pointer_base_rank :
    HasRankRaw ((base ++ gadget 3) ++ [nodeRow 3 8]) (smallVeblenOrdinal * ω) := by
  have loc : LocallyStable (base ++ []) := by simp [LocallyStable, base, suitable]
  have bounded : BlockRowsBounded (base ++ []) := by
    intro i hi
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [BlockRowBounded, base, suitable]
  have h := rank_foreign_pointer loc bounded (.zero rfl)
  change HasRankRaw ((base ++ gadget 3) ++ [nodeRow 3 8]) (0 + smallVeblenOrdinal * ω) at h
  simpa only [zero_add] using h

/-- The foreign-gadget pointer can exceed the entire local rank range, but it
still cannot reach the first long partner over a prefix below that threshold. -/
theorem foreign_pointer_no_long_partner {R : Pat} {rows : Rows} {β α : O}
    (hR : presents (· ≤ 1) true rows)
    (loc : LocallyStable (base ++ R)) (bounded : BlockRowsBounded (base ++ R))
    (rank : HasRankRaw (base ++ R) β) (below : β < longMinimum 1)
    (cutRank : let U := base ++ R; let a := U.length + 1
      HasRankRaw ((U ++ gadget a) ++ [nodeRow a (a + 5)]) α) :
    ¬ ∃ a ≤ α, ∃ b, LongPartner rows 0 a b := by
  have eq := hasRankRaw_unique cutRank (rank_foreign_pointer loc bounded rank)
  have bound := repeated_rank_below_long below (longMinimum_bounds 0).1
  rintro ⟨a, le, b, partner⟩
  exact bound.not_ge ((longMinimum_least hR 0).2 ⟨b, partner⟩ |>.trans (eq ▸ le))

end LogicUnity.CrossRepo.SmallPointer
