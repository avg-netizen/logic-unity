import LogicUnity.CrossRepo.RnNodeFaithfulOrder
import LogicUnity.CrossRepo.RnSharedCalibrationChain
import LogicUnity.CrossRepo.RnLimitIterationCode

/-!
# The normalized node encoder on the B(j) keys `repeated 0 j`

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-NODE-FAITHFUL-B-draft.md`
(I-1 component 5; continues A-R1096).

`repeated 0 j` (rank `ε_j`, `first_repeated_value`) is the retained-init unit iteration whose
original sibling code is `siblingCode j` (value `B(j)`, Astra's `RnLimitIterationCode.encode`).
Under A-R1096's normal form `N` the outer wrappers are stripped and every unit loses its limit
leaf to the pair target, so `N (repeated 0 j)` is a root over `j+1` *nested* bare units
(`N_repeated`). Its code is a root `r`, then pairs `s₀ <₂ t₀, s₁ <₂ t₁, …, s_j <₂ t_j`, where each
`s_m` reaches every later point (`relB1`, `relB2`).

Main results.

* **`sigma_lt_E_repeated`**: for `j ≥ 1`, `σ = sup_n B(n) < value (E (repeated 0 j))`. So
  `value (E (repeated 0 j)) ≠ B(j)` for `j ≥ 1` (`E_repeated_ne_B`); for `j = 0` it is `B(0)`
  (`E_repeated_zero_value`). The source `s₀` reaches the limit target `t_j` of a later pair,
  which saturates every sibling diagram below `s₀`.
* `E_repeated_le_chain`: `value (E (repeated 0 j)) ≤ C(j+1, 0)` (the saturated chain code).
* `E_repeated_strictMono`: the values are strictly increasing in `j`.
* **`faithfulB`** (`_le`, `_eq`): `faithful` extends to `Frag ∪ {repeated 0 j | j ≥ 1}`.
  (`repeated 0 0 = pEp` is already in `Frag` as the serial source `source [0] 0`.)
* `E_limitRow_value`: on the limit-row sources `RnLimitRowCode.source k` (rank `ε_{ω^k}`,
  `k ≥ 1`; `source 0 = pEp`) the normalized code *is* `siblingCode k`, value `B(k)`.
* **`not_faithful_limitRow`**: for `j, k ≥ 1`, `rank (repeated 0 j) < rank (source k)` but
  `value (E (source k)) < value (E (repeated 0 j))`. The exact failing pair is
  `(repeated 0 1, source 1)`: ranks `ε₁ < ε_ω`, values `> σ` against `B(1) < σ`.
-/

namespace LogicUnity.CrossRepo.RnNodeFaithfulB

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnNodeEncoder
open LogicUnity.CrossRepo.RnNodeFaithful
open LogicUnity.CrossRepo.RnNodeFaithfulFragment
open LogicUnity.CrossRepo.RnNodeFaithfulOrder
open LogicUnity.CrossRepo.RnLimitIterationSource (repeated enclose first_repeated_value
  repeated_strictMono repeated_lt_next_limitRow finite_root_lt_repeated)
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnTopTargetMinima
open Proofs.N61

/-! ### The normal form of `repeated 0 j` -/

/-- `j` nested bare units: `pairs (j+1) = unit (pairs j) nil`. -/
def pairs : ℕ → U
  | 0 => .nil
  | j + 1 => .unit (pairs j) .nil

theorem N_repUnit : ∀ j : ℕ, N (U.repUnit j .nil (RnLimitRowCode.leaves 1)) = pairs j
  | 0 => rfl
  | j + 1 => by
    show U.unit (N (U.repUnit j .nil (RnLimitRowCode.leaves 1)))
      (dropFirst (N (RnLimitRowCode.leaves 1))) = _
    rw [N_repUnit j]; rfl

/-- **Normal form of the B(j) key**: a root over `j+1` nested bare units. -/
theorem N_repeated (j : ℕ) : N (repeated 0 j) = .child .nil (pairs (j + 1)) := by
  have he : epsB (.unit (U.repUnit j .nil (RnLimitRowCode.leaves 1))
      (RnLimitRowCode.leaves 1)) = true := rfl
  show U.child (N .nil) (strip (.child .nil (.unit (U.repUnit j .nil (RnLimitRowCode.leaves 1))
    (RnLimitRowCode.leaves 1)))) = _
  rw [strip, if_pos he]
  show U.child .nil (U.unit (N (U.repUnit j .nil (RnLimitRowCode.leaves 1)))
    (dropFirst (N (RnLimitRowCode.leaves 1)))) = _
  rw [N_repUnit]; rfl

theorem lay_pairs_length : ∀ j : ℕ, (lay (pairs j)).length = 2 * j
  | 0 => rfl
  | j + 1 => by
    simp only [pairs, lay, List.length_cons, List.length_append, List.length_nil,
      lay_pairs_length j]
    ring

theorem lay_pairs_succ (j : ℕ) :
    lay (pairs (j + 1)) = ((2 * j + 1 : ℕ), K.src) :: ((0 : ℕ), K.tgt) :: lay (pairs j) := by
  simp [pairs, lay, lay_pairs_length]

theorem pairs_pt : ∀ (j p : ℕ), p < 2 * j →
    sp (lay (pairs j)) p = (if p % 2 = 0 then 2 * j - p - 1 else 0) ∧
      (kd (lay (pairs j)) p = .src ↔ p % 2 = 0)
  | 0, _, h => by omega
  | j + 1, 0, _ => by rw [lay_pairs_succ]; simp; omega
  | j + 1, 1, _ => by rw [lay_pairs_succ]; simp
  | j + 1, p + 2, h => by
    rw [lay_pairs_succ, sp_cons_succ, sp_cons_succ, kd_cons_succ, kd_cons_succ]
    obtain ⟨h1, h2⟩ := pairs_pt j p (by omega)
    rw [h1, h2]
    refine ⟨?_, by omega⟩
    split_ifs <;> omega

theorem layB (j : ℕ) :
    lay (N (repeated 0 j)) = ((2 * (j + 1) : ℕ), K.node) :: lay (pairs (j + 1)) := by
  rw [N_repeated]; simp [lay, lay_pairs_length]

theorem layB_length (j : ℕ) : (lay (N (repeated 0 j))).length = 2 * j + 3 := by
  rw [layB, List.length_cons, lay_pairs_length]; ring

theorem E_repeated_size (j : ℕ) : size (E (repeated 0 j)) = 2 * j + 3 := by
  rw [E, nodeCode, layCode_size, layB_length]

theorem repeated_ne_nil (j : ℕ) : repeated 0 j ≠ .nil := by simp [repeated, enclose]

theorem E_repeated_pattern (j : ℕ) : pattern 2 (E (repeated 0 j)) :=
  E_pattern (repeated_ne_nil j)

/-- Row one of the B(j) code: the root and every pair source reach all later points. -/
theorem relB1 (j : ℕ) {i k : ℕ} (hi : i < 2 * j + 3) (hk : k < 2 * j + 3) :
    rel (E (repeated 0 j)) 1 i k ↔ i ≤ k ∧ (i = k ∨ i = 0 ∨ i % 2 = 1) := by
  have hl := layB_length j
  rw [E, nodeCode, layCode_one (hl ▸ hi) (hl ▸ hk)]
  unfold R1
  rcases i with _ | p
  · rw [layB, sp_cons_zero]; omega
  · rw [layB, sp_cons_succ, (pairs_pt (j + 1) p (by omega)).1]
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · rw [if_pos hp]; omega
    · rw [if_neg (by omega)]; omega

/-- Row two of the B(j) code: the pairs `(2m+1, 2m+2)`. -/
theorem relB2 (j : ℕ) {i k : ℕ} (hi : i < 2 * j + 3) (hk : k < 2 * j + 3) :
    rel (E (repeated 0 j)) 2 i k ↔ i = k ∨ (i % 2 = 1 ∧ k = i + 1) := by
  have hl := layB_length j
  rw [E, nodeCode, layCode_two (hl ▸ hi) (hl ▸ hk)]
  unfold R2
  rcases i with _ | p
  · rw [layB, kd_cons_zero]; simp
  · rw [layB, kd_cons_succ, (pairs_pt (j + 1) p (by omega)).2]
    omega

/-! ### `value (E (repeated 0 j)) > σ` for `j ≥ 1` -/

theorem valueIs_canonical {rows : Rows} (hR : presents (· ≤ 2) false rows) {c : ℕ}
    (hc : pattern 2 c) : valueIs rows 2 c (canonicalValue 2 c) := by
  rw [← RnCodedMinima.codeValue_eq_canonical hR hc]
  exact RnCodedMinima.codeValue_valueIs hR hc

/-- **The B(j) keys land above the whole sibling family.** For `j ≥ 1` the source `s₀`
of the outer pair reaches the (limit) target of a later pair, so every sibling diagram is
covered below `s₀`. -/
theorem sigma_lt_E_repeated {j : ℕ} (hj : 1 ≤ j) :
    RnLimitIterationCode.iterationSup < canonicalValue 2 (E (repeated 0 j)) := by
  have hR := RnWilken313.presents_rows
  have hc := E_repeated_pattern j
  obtain ⟨f, ⟨hmono, hrows⟩, ⟨-, hmax⟩⟩ := (valueIs_canonical hR hc).1
  have hsz := E_repeated_size j
  let pt : ℕ → Fin (size (E (repeated 0 j))) := fun i => ⟨min i (2 * j + 2), by omega⟩
  have hpt : ∀ i, i ≤ 2 * j + 2 → (pt i).val = i := fun i hi => by simp [pt]; omega
  have hlt : ∀ a b, a < b → b ≤ 2 * j + 2 → f (pt a) < f (pt b) := fun a b hab hb =>
    hmono (Fin.lt_def.2 (by rw [hpt a (by omega), hpt b hb]; exact hab))
  have r1 : ∀ a b, a ≤ b → b ≤ 2 * j + 2 → (a = 0 ∨ a % 2 = 1) →
      RnWilken313.rows 1 (f (pt a)) (f (pt b)) := by
    intro a b hab hb ha
    refine hrows 1 (by decide) _ _ ?_
    rw [hpt a (by omega), hpt b hb, relB1 j (by omega) (by omega)]
    omega
  have r2 : ∀ a, a % 2 = 1 → a + 1 ≤ 2 * j + 2 →
      RnWilken313.rows 2 (f (pt a)) (f (pt (a + 1))) := by
    intro a ha hb
    refine hrows 2 le_rfl _ _ ?_
    rw [hpt a (by omega), hpt (a + 1) hb, relB2 j (by omega) (by omega)]
    omega
  have hrc := hlt 0 1 (by omega) (by omega)
  have hcb := hlt 1 2 (by omega) (by omega)
  have hbd := hlt 2 (2 * j + 2) (by omega) le_rfl
  have had := hlt (2 * j + 1) (2 * j + 2) (by omega) le_rfl
  have hpair := r2 1 rfl (by omega)
  have hlast := r2 (2 * j + 1) (by omega) le_rfl
  have hd := strict_higher_row_target_isLimit hR (by decide : 2 ≤ 2) (by decide : 2 ≤ 2)
    had hlast
  have hrd := r1 0 (2 * j + 2) (by omega) le_rfl (Or.inl rfl)
  have hcd := r1 1 (2 * j + 2) (by omega) le_rfl (Or.inr rfl)
  have hsrc : ∀ l, minimumMap RnWilken313.rows (RnLimitRowCode.diagram l)
      (RnLimitRowCode.unitSource l) ≤ f (pt 1) := fun l => by
    have hcov := RnLimitIterationCode.cov_of_pair_reaching_limit hR (by decide) (by decide)
      hrc hcb hbd hd hrd hcd hpair l
    simpa only [RnLimitIterationCode.spanLabels_source] using
      minimumMap_le hcov (RnLimitRowCode.unitSource l)
  have hsig : RnLimitIterationCode.iterationSup ≤ f (pt 1) := by
    apply Ordinal.iSup_le
    intro l
    have h := RnLimitRowCode.value_add_nat_lt_later_source hR (Nat.lt_succ_self l) 0
    simp only [Nat.cast_zero, add_zero] at h
    exact (h.trans_le (hsrc (l + 1))).le
  exact hsig.trans_lt ((hlt 1 (2 * j + 2) (by omega) le_rfl).trans_le (hmax ⟨pt _, rfl⟩))

theorem B_lt_E_repeated (l : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    RnLimitRowCode.value l < canonicalValue 2 (E (repeated 0 j)) :=
  (RnLimitIterationCode.value_lt_iterationSup RnWilken313.presents_rows l).trans
    (sigma_lt_E_repeated hj)

/-- **Answer to A-R1096's question**: the normalized node value of the B(j) key is not
`B(j)` once `j ≥ 1`. -/
theorem E_repeated_ne_B {j : ℕ} (hj : 1 ≤ j) :
    canonicalValue 2 (E (repeated 0 j)) ≠ RnLimitRowCode.value j :=
  (B_lt_E_repeated j hj).ne'

/-! ### An upper bound: the saturated chain code -/

/-- The B(j) code covers into the chain code `C(j+1, 0)`. -/
theorem E_repeated_covers_chain (j : ℕ) :
    CodeCovers (E (repeated 0 j)) (RnCrossBlockCode.chainCode (j + 1) 0) := by
  refine codeCovers_of (fun i => if i = 0 then 0 else 3 * ((i - 1) / 2) + 1 + (i - 1) % 2)
    ?_ ?_ ?_
  · intro i hi
    rw [E_repeated_size] at hi
    rw [RnCrossBlockCode.chainCode_size]
    split_ifs <;> omega
  · intro i k hik hk
    split_ifs <;> omega
  · intro r hr i hi k hk h
    rw [E_repeated_size] at hi hk
    have hgi : (if i = 0 then 0 else 3 * ((i - 1) / 2) + 1 + (i - 1) % 2) < 3 * (j + 1) := by
      split_ifs <;> omega
    have hgk : (if k = 0 then 0 else 3 * ((k - 1) / 2) + 1 + (k - 1) % 2) < 3 * (j + 1) := by
      split_ifs <;> omega
    rcases hr with rfl | rfl
    · rw [relB1 j hi hk] at h
      rw [RnCrossBlockCode.chainCode_first (by omega) (by omega)]
      unfold RnCrossBlockCode.first
      constructor
      · split_ifs <;> omega
      · exact Or.inr (by omega)
    · rw [relB2 j hi hk] at h
      rw [RnCrossBlockCode.chainCode_second (by omega) (by omega)]
      unfold RnCompositionalCode.second
      split_ifs <;> omega

theorem E_repeated_le_chain (j : ℕ) :
    canonicalValue 2 (E (repeated 0 j)) ≤ RnCrossBlockCode.value (j + 1) 0 :=
  RnNodeEncoderCompare.value_le_of_codeCovers' RnWilken313.presents_rows
    (E_repeated_pattern j) (RnCrossBlockCode.chainCode_pattern (by omega))
    (E_repeated_covers_chain j)

/-! ### Strict monotonicity in `j` -/

/-- A covering map that does not hit the top point gives a strictly smaller value. -/
theorem value_lt_of_map {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d) (g : ℕ → ℕ)
    (hg : ∀ i < size c, g i < size d) (hmono : ∀ i j, i < j → j < size c → g i < g j)
    (hrel : ∀ r, (r = 1 ∨ r = 2) → ∀ i < size c, ∀ j < size c, rel c r i j →
      rel d r (g i) (g j))
    (htop : g (size c - 1) < size d - 1) :
    canonicalValue 2 c < canonicalValue 2 d := by
  have hR := RnWilken313.presents_rows
  obtain ⟨f, hf, hfg⟩ := (valueIs_canonical hR hd).1
  let g' : Fin (size c) → Fin (size d) := fun i => ⟨g i, hg i i.2⟩
  have hg' : StrictMono g' := fun a b hab => Fin.mk_lt_mk.mpr (hmono a b hab b.2)
  have hcf : covers RnWilken313.rows 2 c (f ∘ g') := by
    refine ⟨hf.1.comp hg', fun r hr i j hij => ?_⟩
    rcases Nat.lt_or_ge 0 r with hr0 | hr0
    · exact hf.2 r hr _ _ (hrel r (by omega) i i.2 j j.2 hij)
    · have hr0 : r = 0 := by omega
      subst hr0
      refine hf.2 0 hr _ _ ?_
      have hij' : i ≤ j := by simpa [rel] using hij
      have hle : g' i ≤ g' j := hg'.monotone hij'
      rw [rel, if_pos rfl]
      exact hle
  have hc0 := hc.1
  have hd0 := hd.1
  let topc : Fin (size c) := ⟨size c - 1, by omega⟩
  let topd : Fin (size d) := ⟨size d - 1, by omega⟩
  have hgreat : IsGreatest (Set.range (f ∘ g')) (f (g' topc)) :=
    ⟨⟨topc, rfl⟩, by
      rintro _ ⟨i, rfl⟩
      exact (hf.1.comp hg').monotone (Fin.mk_le_mk.mpr (by have h := i.2; omega))⟩
  have h1 := (valueIs_canonical hR hc).2 ⟨f ∘ g', hcf, hgreat⟩
  have h2 : f (g' topc) < f topd := hf.1 (Fin.mk_lt_mk.mpr htop)
  exact h1.trans_lt (h2.trans_le (hfg.2 ⟨topd, rfl⟩))

theorem E_repeated_lt_succ (j : ℕ) :
    canonicalValue 2 (E (repeated 0 j)) < canonicalValue 2 (E (repeated 0 (j + 1))) := by
  refine value_lt_of_map (E_repeated_pattern j) (E_repeated_pattern (j + 1)) (fun i => i)
    ?_ ?_ ?_ ?_
  · intro i hi; rw [E_repeated_size] at hi ⊢; omega
  · intro i k h _; exact h
  · intro r hr i hi k hk h
    rw [E_repeated_size] at hi hk
    rcases hr with rfl | rfl
    · rw [relB1 j hi hk] at h
      rw [relB1 (j + 1) (by omega) (by omega)]; exact h
    · rw [relB2 j hi hk] at h
      rw [relB2 (j + 1) (by omega) (by omega)]; exact h
  · rw [E_repeated_size, E_repeated_size]; omega

theorem E_repeated_strictMono :
    StrictMono (fun j => canonicalValue 2 (E (repeated 0 j))) :=
  strictMono_nat_of_lt_succ E_repeated_lt_succ

/-! ### The limit-row sources: `E` sends `source k` to `siblingCode k` -/

theorem dropFirst_leaves : ∀ k : ℕ,
    dropFirst (RnLimitRowCode.leaves (k + 1)) = RnLimitRowCode.leaves k
  | 0 => rfl
  | k + 1 => by
    have ih := dropFirst_leaves k
    show dropFirst (U.child (U.child (U.rep k .nil .nil) .nil) .nil) =
      U.child (U.rep k .nil .nil) .nil
    rw [dropFirst]
    congr 1

theorem N_leaves (k : ℕ) : N (RnLimitRowCode.leaves k) = RnLimitRowCode.leaves k := by
  rw [RnLimitRowCode.leaves, N_rep]; rfl

theorem N_limitRow (k : ℕ) :
    N (RnLimitRowCode.source k) = .child .nil (.unit .nil (RnLimitRowCode.leaves k)) := by
  have he : epsB (.unit .nil (RnLimitRowCode.leaves (k + 1))) = true := rfl
  show U.child (N .nil) (strip (.child .nil (.unit .nil (RnLimitRowCode.leaves (k + 1))))) = _
  rw [strip, if_pos he]
  show U.child .nil (U.unit (N .nil) (dropFirst (N (RnLimitRowCode.leaves (k + 1))))) = _
  rw [N_leaves, dropFirst_leaves]; rfl

/-- **`E` on the limit-row sources is exactly the sibling code**: value `B(k)`. -/
theorem E_limitRow_value (k : ℕ) :
    canonicalValue 2 (E (RnLimitRowCode.source k)) = RnLimitRowCode.value k := by
  set L := lay (N (RnLimitRowCode.source k)) with hL
  have hL' : L = ((k + 2 : ℕ), K.node) :: ((k + 1 : ℕ), K.src) :: ((0 : ℕ), K.tgt) ::
      List.replicate k ((0 : ℕ), K.node) := by
    rw [hL, N_limitRow, RnLimitRowCode.leaves]; simp only [lay, lay_rep]; simp
  have hlen : L.length = k + 3 := by rw [hL']; simp
  have hsp : ∀ i, sp L (i + 3) = 0 ∧ kd L (i + 3) = .node := by
    intro i; rw [hL']; exact ⟨sp_replicate k i, kd_replicate k i⟩
  rw [E, nodeCode, RnLimitRowCode.value]
  refine value_eq_of_rel (layCode_pattern (lay_wf _) (by rw [← hL]; omega))
    (RnLimitRowCode.siblingCode_pattern k) ?_ ?_
  · rw [layCode_size, ← hL, hlen, RnLimitRowCode.siblingCode_size]; omega
  · intro r hr i hi j hj
    rw [layCode_size, ← hL, hlen] at hi hj
    rcases hr with rfl | rfl
    · rw [layCode_one (hlen ▸ hi) (hlen ▸ hj),
        RnLimitRowCode.siblingCode_first (by omega) (by omega)]
      unfold R1 RnLimitRowCode.first
      rw [← hL]
      match i, hsp with
      | 0, _ =>
        rw [hL']
        show 0 ≤ j ∧ j ≤ 0 + (k + 2) ↔ _
        omega
      | 1, _ =>
        rw [hL']
        show 1 ≤ j ∧ j ≤ 1 + (k + 1) ↔ _
        omega
      | 2, _ =>
        rw [hL']
        show 2 ≤ j ∧ j ≤ 2 + 0 ↔ _
        omega
      | i + 3, hsp => rw [(hsp i).1]; omega
    · rw [layCode_two (hlen ▸ hi) (hlen ▸ hj),
        RnLimitRowCode.siblingCode_second (by omega) (by omega)]
      unfold R2 RnLimitRowCode.second
      rw [← hL]
      match i, hsp with
      | 0, _ => rw [hL']; simp
      | 1, _ => rw [hL']; simp
      | 2, _ => rw [hL']; simp
      | i + 3, hsp => rw [(hsp i).2]; simp

/-- `j = 0`: `repeated 0 0 = pEp = source 0`, value `B(0)`. -/
theorem E_repeated_zero_value :
    canonicalValue 2 (E (repeated 0 0)) = RnLimitRowCode.value 0 :=
  E_limitRow_value 0

/-! ### Where faithfulness fails: the limit-row sources -/

/-- **The obstruction.** For `j, k ≥ 1` the B(j) key has smaller rank than the limit-row
source `source k` (`ε_j < ε_ω ≤ ε_{ω^k}`) but larger normalized node value
(`B(k) < σ < value (E (repeated 0 j))`). Smallest instance: `(repeated 0 1, source 1)`. -/
theorem not_faithful_limitRow {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    U.t (repeated 0 j) < U.t (RnLimitRowCode.source k) ∧
      canonicalValue 2 (E (RnLimitRowCode.source k)) <
        canonicalValue 2 (E (repeated 0 j)) := by
  refine ⟨(repeated_lt_next_limitRow 0 j).trans_le
    (RnLimitRowCode.source_rank_strictMono.monotone (show 0 + 1 ≤ k by omega)), ?_⟩
  rw [E_limitRow_value]
  exact B_lt_E_repeated k hj

theorem not_faithful_pair :
    U.t (repeated 0 1) = ε_ (1 : Ordinal) ∧
      U.t (RnLimitRowCode.source 1) = ε_ (ω : Ordinal) ∧
      canonicalValue 2 (E (RnLimitRowCode.source 1)) = RnLimitRowCode.value 1 ∧
      RnLimitIterationCode.iterationSup < canonicalValue 2 (E (repeated 0 1)) := by
  refine ⟨by simpa using first_repeated_value 1, RnLimitIterationSource.first_limitRow_value,
    E_limitRow_value 1, sigma_lt_E_repeated le_rfl⟩

/-! ### Faithfulness on `Frag ∪ {repeated 0 j | j ≥ 1}` -/

theorem key_rank_lt_repeated {a : Key} (ha : a.ok) {j : ℕ} (hj : 1 ≤ j) :
    a.rank < U.t (repeated 0 j) := by
  have h20 : RnCrossBlockSource.rootedKeyValue 2 0 < U.t (repeated 0 j) := by
    rw [RnCrossBlockSource.rootedKeyValue_power]; exact finite_root_lt_repeated hj 2 0
  cases a with
  | ser k n => exact ((ser_rank_lt_an le_rfl).trans (an_rank_lt_sh le_rfl)).trans h20
  | an n => exact (an_rank_lt_sh le_rfl).trans h20
  | sh k n =>
    show RnCrossBlockSource.rootedKeyValue k n < _
    rw [RnCrossBlockSource.rootedKeyValue_power]; exact finite_root_lt_repeated hj k n

theorem key_val_lt_sigma {a : Key} (ha : a.ok) :
    a.val < RnLimitIterationCode.iterationSup := by
  have hR := RnWilken313.presents_rows
  have hW : ∀ k n, 0 < k → RnSharedRootCode.value k n < RnLimitIterationCode.iterationSup :=
    fun k n hk => (RnSharedCalibration.W_lt_B_one hR hk n).trans
      (RnLimitIterationCode.value_lt_iterationSup hR 1)
  have hA : ∀ m, RnAnFamily.val m < RnSharedRootCode.value 2 0 := fun m =>
    (RnAnFamily.val_lt_sup m).trans (RnAnFamily.sup_lt_shared hR le_rfl 0)
  cases a with
  | ser k n =>
    simp only [Key.ok] at ha
    exact ((RnAnFamily.serial_lt_val_one hR (by omega) n).trans (hA 1)).trans (hW 2 0 (by omega))
  | an n => exact (hA n).trans (hW 2 0 (by omega))
  | sh k n => simp only [Key.ok] at ha; exact hW k n (by omega)

/-- The fragment extended by the B(j) keys. -/
def FragB (x : U) : Prop := Frag x ∨ ∃ j, 1 ≤ j ∧ x = repeated 0 j

theorem frag_lt_B {x : U} (hx : Frag x) {j : ℕ} (hj : 1 ≤ j) :
    U.t x < U.t (repeated 0 j) ∧
      canonicalValue 2 (E x) < canonicalValue 2 (E (repeated 0 j)) := by
  obtain ⟨a, ha, hta, hva⟩ := frag_key hx
  rw [hta, hva]
  exact ⟨key_rank_lt_repeated ha hj, (key_val_lt_sigma ha).trans (sigma_lt_E_repeated hj)⟩

/-- **Faithfulness survives the B(j) keys.** On `Frag ∪ {repeated 0 j | j ≥ 1}` rank order and
normalized-node-value order agree. -/
theorem faithfulB {x y : U} (hx : FragB x) (hy : FragB y) :
    U.t x < U.t y ↔ canonicalValue 2 (E x) < canonicalValue 2 (E y) := by
  rcases hx with hx | ⟨i, hi, rfl⟩ <;> rcases hy with hy | ⟨j, hj, rfl⟩
  · exact faithful hx hy
  · exact iff_of_true (frag_lt_B hx hj).1 (frag_lt_B hx hj).2
  · exact iff_of_false (not_lt_of_gt (frag_lt_B hy hi).1) (not_lt_of_gt (frag_lt_B hy hi).2)
  · rw [(repeated_strictMono 0).lt_iff_lt, E_repeated_strictMono.lt_iff_lt]

theorem faithfulB_le {x y : U} (hx : FragB x) (hy : FragB y) :
    U.t x ≤ U.t y ↔ canonicalValue 2 (E x) ≤ canonicalValue 2 (E y) := by
  rw [← not_lt, ← not_lt, faithfulB hy hx]

theorem faithfulB_eq {x y : U} (hx : FragB x) (hy : FragB y) :
    U.t x = U.t y ↔ canonicalValue 2 (E x) = canonicalValue 2 (E y) := by
  rw [le_antisymm_iff, le_antisymm_iff, faithfulB_le hx hy, faithfulB_le hy hx]

/-- `repeated 0 0 = pEp` already lies in `Frag` (serial source `source [0] 0`). -/
theorem repeated_zero_frag : Frag (repeated 0 0) := by
  refine Or.inl ⟨[0], 0, by simp, ?_⟩
  rw [RnCompositionalSource.source_singleton]; rfl

end LogicUnity.CrossRepo.RnNodeFaithfulB

#print axioms LogicUnity.CrossRepo.RnNodeFaithfulB.sigma_lt_E_repeated
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulB.E_repeated_le_chain
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulB.E_repeated_strictMono
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulB.E_limitRow_value
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulB.not_faithful_limitRow
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulB.not_faithful_pair
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulB.faithfulB
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulB.faithfulB_eq
