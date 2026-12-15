import LogicUnity.CrossRepo.RnNodeEncoderCompare
import LogicUnity.CrossRepo.RnSigmaOmegaBound
import LogicUnity.CrossRepo.RnKappaIndex

/-!
# Node-encoder wrapper invariance and refutation of rank faithfulness

Settles the open rank-faithfulness question for the A-R1061 node-level encoder
`RnNodeEncoder.nodeCode` (I-1 Component 5, `I1-FRONTIER.md` and `A-R1061`).

All ordinal results hold unconditionally in every pure order-two presentation
`presents (· ≤ 2) false rows` (zero `sorry`, standard axioms only).

Main results:

1. **General wrapper invariance on units (`nodeValue_wrap_unit`):**
   Adding any finite number of ordinary outer wrappers `wrap k` around a unit term
   `U.unit i l` leaves its `nodeCode` canonical value unchanged:
   `nodeValue (wrap k (U.unit i l)) = nodeValue (U.unit i l)`.
   In particular, `nodeValue (wrap k pEp) = nodeValue pEp = B 1` for all `k`
   (`nodeValue_wrap_pEp`), refuting A-R1061's diagnostic guess
   `nodeValue (wrap 1 pEp) > nodeValue pEp`.

2. **Exact calibration of single-unit leaf terms (`nodeValue_unit_leaves`):**
   For every `a b : ℕ`, `nodeValue (U.unit (leaves a) (leaves b)) = B (a + b)`
   (where `B = RnLimitRowCode.value`, with `B 0 = T₁ = ε₀·(ω+1)`).
   In particular `nodeValue pEp = B 1` and `nodeValue (RnLimitRowCode.source k) = B (k + 1)`.

3. **Triple refutation of rank faithfulness on `NoEmptyUnit` terms:**
   - **Not a function of rank / constant-rank blowup to `σ`** (`nodeValue_constRankUnit`,
     `iSup_nodeValue_constRankUnit_eq_sigma`, `nodeValue_not_function_of_rank`):
     `constRankUnit n = U.unit (leaves n) (leaves 1)` satisfies `NoEmptyUnit` and has
     constant rank `U.t (constRankUnit n) = ε₀`, while `nodeValue (constRankUnit n) = B (n + 1)`
     is strictly increasing and cofinal in `σ = RnLimitIterationCode.iterationSup`.
   - **Not rank-injective / literal code collision across `ε₀` and `J (n+1) 0`**
     (`nodeCode_constRankUnit_eq_growRankUnit`, `nodeValue_not_rank_injective`):
     `constRankUnit n` (rank `ε₀`) and `growRankUnit n = U.unit .nil (leaves (n + 1))`
     (rank `J (n+1) 0 > ε₀` for `n ≥ 1`) satisfy `NoEmptyUnit` and have literally identical
     `nodeCode`.
   - **Not rank-monotone / strict rank-order reversal** (`nodeValue_reverses_rank`):
     `x = constRankUnit 1` (rank `ε₀`, value `B 2`) and `y = U.child pEp .nil`
     (rank `ε₀ + 1`, value `≤ B 1 + 1 < B 2`) satisfy `NoEmptyUnit`, `U.t x < U.t y`,
     and `nodeValue y < nodeValue x`.
-/

namespace LogicUnity.CrossRepo.RnNodeEncoderFaithfulness

open Ordinal OriginalProblems.Patterns Proofs.N61
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnNodeEncoder
open LogicUnity.CrossRepo.RnNodeEncoderCompare
open LogicUnity.CrossRepo.RnLimitRowCode (leaves siblingCode siblingCode_size
  siblingCode_first siblingCode_second siblingCode_pattern)
open LogicUnity.CrossRepo.RnUnitWrapping (wrap NoEmptyUnit)
open LogicUnity.CrossRepo.RnKappaIndex (laws)
open scoped Ordinal

/-- The original unmarked canonical value of a unit forest's node code. -/
noncomputable def nodeValue (x : U) : Ord := canonicalValue 2 (nodeCode x)

/-! ### 1. Ordinary wrappers and layout bookkeeping -/

theorem wrap_ne_nil {x : U} (hx : x ≠ .nil) : ∀ k, wrap k x ≠ .nil
  | 0 => hx
  | _ + 1 => by simp [RnUnitWrapping.wrap]

theorem wrap_add (a b : ℕ) (x : U) : wrap a (wrap b x) = wrap (a + b) x := by
  induction a with
  | zero => simp [RnUnitWrapping.wrap]
  | succ a ih => simp [RnUnitWrapping.wrap, ih, Nat.succ_add]

theorem lay_wrap_length (k : ℕ) (x : U) : (lay (wrap k x)).length = k + (lay x).length := by
  induction k with
  | zero => simp [RnUnitWrapping.wrap]
  | succ k ih =>
    simp only [RnUnitWrapping.wrap, lay, List.nil_append, List.length_cons, ih]
    omega

theorem sp_lay_wrap_lt {k : ℕ} {x : U} {i : ℕ} (hi : i < k) :
    sp (lay (wrap k x)) i = k + (lay x).length - 1 - i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp only [RnUnitWrapping.wrap, lay, List.nil_append, sp_cons_zero, lay_wrap_length]
      omega
    | succ i =>
      simp only [RnUnitWrapping.wrap, lay, List.nil_append, sp_cons_succ]
      rw [ih (by omega)]
      omega

theorem kd_lay_wrap_lt {k : ℕ} {x : U} {i : ℕ} (hi : i < k) :
    kd (lay (wrap k x)) i = .node := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [RnUnitWrapping.wrap, lay, List.nil_append, kd_cons_succ]
      exact ih (by omega)

theorem sp_lay_wrap_ge {k : ℕ} {x : U} {i : ℕ} (hi : k ≤ i) :
    sp (lay (wrap k x)) i = sp (lay x) (i - k) := by
  induction k generalizing i with
  | zero => simp [RnUnitWrapping.wrap]
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [RnUnitWrapping.wrap, lay, List.nil_append, sp_cons_succ]
      rw [ih (by omega), Nat.succ_sub_succ]

theorem kd_lay_wrap_ge {k : ℕ} {x : U} {i : ℕ} (hi : k ≤ i) :
    kd (lay (wrap k x)) i = kd (lay x) (i - k) := by
  induction k generalizing i with
  | zero => simp [RnUnitWrapping.wrap]
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [RnUnitWrapping.wrap, lay, List.nil_append, kd_cons_succ]
      rw [ih (by omega), Nat.succ_sub_succ]

theorem lcov_wrap (k : ℕ) (x : U) : LCov (lay x) (lay (wrap k x)) (fun i => k + i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [lay_wrap_length]; omega
  · intro i j hij _; omega
  · intro i j _ _ hji
    rw [sp_lay_wrap_ge (Nat.le_add_right k i), Nat.add_sub_cancel_left]
    omega
  · intro i _
    rw [kd_lay_wrap_ge (Nat.le_add_right k i), Nat.add_sub_cancel_left]
  · intro i _ _; omega

theorem nodeValue_le_wrap {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k : ℕ) {x : U} (hx : x ≠ .nil) :
    nodeValue x ≤ nodeValue (wrap k x) :=
  value_le_of_codeCovers' hR (nodeCode_pattern hx) (nodeCode_pattern (wrap_ne_nil hx k))
    (codeCovers_of_lcov (lcov_wrap k x))

/-! ### 2. General wrapper invariance on unit terms -/

theorem nodeValue_spec {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x : U} (hx : x ≠ .nil) :
    valueIs rows 2 (nodeCode x) (nodeValue x) := by
  rw [nodeValue, ← RnCodedMinima.codeValue_eq_canonical hR (nodeCode_pattern hx)]
  exact RnCodedMinima.codeValue_valueIs hR (nodeCode_pattern hx)

theorem nodeValue_attained {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x : U} (hx : x ≠ .nil) :
    ∃ f : Fin (size (nodeCode x)) → Ord,
      covers rows 2 (nodeCode x) f ∧
      f ⟨size (nodeCode x) - 1, by
        have hpos : 0 < size (nodeCode x) := by
          rw [nodeCode, layCode_size]; exact lay_length_pos hx
        omega⟩ = nodeValue x := by
  obtain ⟨f, hf, hmax⟩ := (nodeValue_spec hR hx).1
  have hpos : 0 < size (nodeCode x) := by
    rw [nodeCode, layCode_size]; exact lay_length_pos hx
  let last : Fin (size (nodeCode x)) := ⟨size (nodeCode x) - 1, by omega⟩
  refine ⟨f, hf, le_antisymm (hmax.2 ⟨last, rfl⟩) ?_⟩
  obtain ⟨i, hi⟩ := hmax.1
  have hle : i ≤ last := show i.val ≤ size (nodeCode x) - 1 by omega
  exact hi ▸ hf.1.monotone hle

theorem nodeValue_le_of_covers {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x : U} (hx : x ≠ .nil) {f : Fin (size (nodeCode x)) → Ord}
    (hf : covers rows 2 (nodeCode x) f) :
    nodeValue x ≤ f ⟨size (nodeCode x) - 1, by
      have hpos : 0 < size (nodeCode x) := by
        rw [nodeCode, layCode_size]; exact lay_length_pos hx
      omega⟩ := by
  have hpos : 0 < size (nodeCode x) := by
    rw [nodeCode, layCode_size]; exact lay_length_pos hx
  let last : Fin (size (nodeCode x)) := ⟨size (nodeCode x) - 1, by omega⟩
  apply (nodeValue_spec hR hx).2
  refine ⟨f, hf, ⟨last, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hf.1.monotone (show i.val ≤ size (nodeCode x) - 1 by omega)

/-- **General wrapper invariance on units:** prepending any number of ordinary outer
wrappers around `U.unit i l` leaves `nodeValue` unchanged. -/
theorem nodeValue_wrap_unit {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k : ℕ) (i l : U) :
    nodeValue (wrap k (U.unit i l)) = nodeValue (U.unit i l) := by
  have hu : U.unit i l ≠ .nil := by simp
  apply le_antisymm _ (nodeValue_le_wrap hR k hu)
  obtain ⟨g, hg, hglast⟩ := nodeValue_attained hR hu
  have hL : size (nodeCode (U.unit i l)) = (lay (U.unit i l)).length := layCode_size _
  have hL2 : 2 ≤ (lay (U.unit i l)).length := by simp [lay]
  let idx0 : Fin (size (nodeCode (U.unit i l))) := ⟨0, by omega⟩
  let idx1 : Fin (size (nodeCode (U.unit i l))) := ⟨1, by omega⟩
  have hg01_lt : g idx0 < g idx1 := hg.1 (show (0 : ℕ) < 1 by decide)
  have hg01_r2 : rows 2 (g idx0) (g idx1) := by
    apply hg.2 2 le_rfl idx0 idx1
    change rel (layCode (lay (U.unit i l))) 2 0 1
    rw [layCode_two (by omega) (by omega)]
    exact Or.inr ⟨rfl, rfl⟩
  have hg0_all : ∀ j : Fin (size (nodeCode (U.unit i l))), rows 1 (g idx0) (g j) := by
    intro j
    apply hg.2 1 (by decide) idx0 j
    change rel (layCode (lay (U.unit i l))) 1 0 j.val
    rw [layCode_one (by omega) (by omega)]
    refine ⟨Nat.zero_le _, ?_⟩
    have hj : j.val < (lay (U.unit i l)).length := by omega
    simp only [lay, List.length_cons, sp_cons_zero] at hj ⊢
    omega
  obtain ⟨a, ha_mono, ha_lt, ha_r1_b⟩ :=
    RnAncestorSupply.ancestorSupply_of_second hR (by decide) (by decide) hg01_lt hg01_r2 k
  have hlaw := laws hR
  have ha_r1_0 : ∀ r : Fin k, rows 1 (a r) (g idx0) := fun r =>
    hlaw.between (ha_r1_b r) (ha_lt r).le hg01_lt.le
  have hW : size (nodeCode (wrap k (U.unit i l))) = k + size (nodeCode (U.unit i l)) := by
    rw [nodeCode, layCode_size, lay_wrap_length, hL]
  let h : Fin (size (nodeCode (wrap k (U.unit i l)))) → Ord := fun p =>
    if hp : p.val < k then a ⟨p.val, hp⟩
    else g ⟨p.val - k, by omega⟩
  have hh_cov : covers rows 2 (nodeCode (wrap k (U.unit i l))) h := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      dsimp only [h]
      split_ifs with hp hq hq
      · exact ha_mono (show p.val < q.val from hpq)
      · exact (ha_lt ⟨p.val, hp⟩).trans_le (hg.1.monotone (Nat.zero_le _))
      · omega
      · exact hg.1 (show p.val - k < q.val - k by omega)
    · intro r hr p q hpq
      have hpL : p.val < (lay (wrap k (U.unit i l))).length := by
        rw [← layCode_size]; exact p.isLt
      have hqL : q.val < (lay (wrap k (U.unit i l))).length := by
        rw [← layCode_size]; exact q.isLt
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · have hle : p ≤ q := by simpa [rel] using hpq
        have hmono : Monotone h := by
          intro x y hxy
          rcases hxy.lt_or_eq with hlt | rfl
          · dsimp only [h]
            split_ifs with hx hy hy
            · exact (ha_mono (show x.val < y.val from hlt)).le
            · exact (ha_lt ⟨x.val, hx⟩).le.trans (hg.1.monotone (Nat.zero_le _))
            · omega
            · exact (hg.1 (show x.val - k < y.val - k by omega)).le
          · exact le_rfl
        exact (hR.1 _ _).2 (hmono hle)
      · change rel (layCode (lay (wrap k (U.unit i l)))) 1 p.val q.val at hpq
        rw [layCode_one hpL hqL] at hpq
        dsimp only [h]
        split_ifs with hp hq hq
        · exact hlaw.between (ha_r1_0 ⟨p.val, hp⟩)
            (ha_mono.monotone (show p.val ≤ q.val from hpq.1)) (ha_lt ⟨q.val, hq⟩).le
        · exact hlaw.trans (ha_r1_0 ⟨p.val, hp⟩) (hg0_all ⟨q.val - k, by omega⟩)
        · have := hpq.1; omega
        · apply hg.2 1 (by decide) ⟨p.val - k, by omega⟩ ⟨q.val - k, by omega⟩
          change rel (layCode (lay (U.unit i l))) 1 (p.val - k) (q.val - k)
          rw [layCode_one (by omega) (by omega)]
          have hsp := sp_lay_wrap_ge (x := U.unit i l) (show k ≤ p.val by omega)
          have h1 := hpq.1
          have h2 := hpq.2
          rw [hsp] at h2
          exact ⟨by omega, by omega⟩
      · change rel (layCode (lay (wrap k (U.unit i l)))) 2 p.val q.val at hpq
        rw [layCode_two hpL hqL] at hpq
        rcases hpq with heq | ⟨hs, hq1⟩
        · have : p = q := Fin.ext heq
          subst this
          exact RnSerialCalibration.rows_refl hR (by decide) le_rfl _
        · have hpk : k ≤ p.val := by
            by_contra hlt
            rw [not_le] at hlt
            rw [kd_lay_wrap_lt hlt] at hs
            cases hs
          have hqk : k ≤ q.val := by omega
          dsimp only [h]
          rw [dif_neg (not_lt.2 hpk), dif_neg (not_lt.2 hqk)]
          apply hg.2 2 le_rfl ⟨p.val - k, by omega⟩ ⟨q.val - k, by omega⟩
          change rel (layCode (lay (U.unit i l))) 2 (p.val - k) (q.val - k)
          rw [layCode_two (by omega) (by omega)]
          rw [kd_lay_wrap_ge hpk] at hs
          exact Or.inr ⟨hs, by omega⟩
  have hle := nodeValue_le_of_covers hR (wrap_ne_nil hu k) hh_cov
  have hlast_eq : h ⟨size (nodeCode (wrap k (U.unit i l))) - 1, by omega⟩ =
      g ⟨size (nodeCode (U.unit i l)) - 1, by omega⟩ := by
    dsimp only [h]
    rw [dif_neg (by omega)]
    congr 1; ext; dsimp; omega
  rw [hlast_eq, hglast] at hle
  exact hle

/-! ### 3. Exact calibration of single-unit leaf terms and refutation of A-R1061's `wrap 1 pEp` test -/

theorem lay_leaves (n : ℕ) : lay (leaves n) = tail n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [leaves, U.rep] at ih ⊢
    simp only [lay, ih, tail, List.replicate_succ']
    rfl

theorem lay_unit_leaves (a b : ℕ) :
    lay (U.unit (leaves a) (leaves b)) =
      (a + b + 1, .src) :: (0, .tgt) :: tail (a + b) := by
  simp only [lay, lay_leaves, tail, ← List.replicate_add, List.length_replicate]

theorem lay_wrap_one_unit_leaves (a b : ℕ) :
    lay (wrap 1 (U.unit (leaves a) (leaves b))) =
      (a + b + 2, .node) :: (a + b + 1, .src) :: (0, .tgt) :: tail (a + b) := by
  change lay (.child .nil (U.unit (leaves a) (leaves b))) = _
  simp only [lay, List.nil_append, lay_leaves, tail, ← List.replicate_add,
    List.length_cons, List.length_replicate]

theorem sp_tail (n i : ℕ) : sp (tail n) i = 0 := by
  simp [sp, tail]

theorem kd_tail (n i : ℕ) : kd (tail n) i = .node := by
  simp [kd, tail]

/-- `siblingCode (a + b)` covers into `nodeCode (wrap 1 (U.unit (leaves a) (leaves b)))`. -/
theorem sibling_covers_wrap_one_unit_leaves (a b : ℕ) :
    CodeCovers (siblingCode (a + b)) (nodeCode (wrap 1 (U.unit (leaves a) (leaves b)))) := by
  have h : CCov (siblingCode (a + b)) (lay (wrap 1 (U.unit (leaves a) (leaves b)))) id := by
    rw [lay_wrap_one_unit_leaves]
    refine ⟨?_, fun _ _ hij _ => hij, ?_, ?_⟩
    · intro i hi
      rw [siblingCode_size] at hi
      simp only [id, List.length_cons, tail, List.length_replicate]; omega
    · intro i hi j hj hij
      rw [siblingCode_size] at hi hj
      rw [siblingCode_first hi hj] at hij
      refine ⟨hij.1, ?_⟩
      rcases hij.2 with rfl | hle
      · simp
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp only [id, sp_cons_zero]; omega
        · simp only [id, sp_cons_succ, sp_cons_zero]; omega
    · intro i hi j hj hij
      rw [siblingCode_size] at hi hj
      rw [siblingCode_second hi hj] at hij
      rcases hij with rfl | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, rfl⟩
  exact h.codeCovers

/-- `nodeCode (wrap 1 (U.unit (leaves a) (leaves b)))` covers into `siblingCode (a + b)`. -/
theorem wrap_one_unit_leaves_covers_sibling (a b : ℕ) :
    CodeCovers (nodeCode (wrap 1 (U.unit (leaves a) (leaves b)))) (siblingCode (a + b)) := by
  refine codeCovers_of id ?_ (fun _ _ hij _ => hij) ?_
  · intro i hi
    rw [nodeCode, layCode_size, lay_wrap_one_unit_leaves] at hi
    rw [siblingCode_size]
    simp only [List.length_cons, tail, List.length_replicate] at hi
    dsimp; omega
  · intro r hr i hi j hj hij
    rw [nodeCode, layCode_size] at hi hj
    have hlen : (lay (wrap 1 (U.unit (leaves a) (leaves b)))).length = 3 + (a + b) := by
      rw [lay_wrap_one_unit_leaves]; simp [tail]; omega
    have hi' : i < 3 + (a + b) := by omega
    have hj' : j < 3 + (a + b) := by omega
    rcases hr with rfl | rfl
    · rw [nodeCode, layCode_one hi hj] at hij
      dsimp only [id]
      rw [siblingCode_first hi' hj']
      refine ⟨hij.1, ?_⟩
      by_cases h1 : i ≤ 1
      · exact Or.inr h1
      · left
        have hi2 : 2 ≤ i := by omega
        have hsp0 : sp (lay (wrap 1 (U.unit (leaves a) (leaves b)))) i = 0 := by
          rw [lay_wrap_one_unit_leaves]
          rcases (show i = 2 ∨ 3 ≤ i by omega) with rfl | hi3
          · rfl
          · rcases (show ∃ m, i = m + 3 by exact ⟨i - 3, by omega⟩) with ⟨m, rfl⟩
            simp only [sp_cons_succ, sp_tail]
        have h1' := hij.1
        have h2' := hij.2; rw [hsp0] at h2'; omega
    · rw [nodeCode, layCode_two hi hj] at hij
      dsimp only [id]
      rw [siblingCode_second hi' hj']
      rcases hij with rfl | ⟨hs, rfl⟩
      · exact Or.inl rfl
      · right
        have hi1 : i = 1 := by
          rw [lay_wrap_one_unit_leaves] at hs
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi3
          · cases hs
          · rfl
          · cases hs
          · rcases (show ∃ m, i = m + 3 by exact ⟨i - 3, by omega⟩) with ⟨m, rfl⟩
            simp only [kd_cons_succ, kd_tail] at hs
            cases hs
        exact ⟨hi1, by omega⟩

/-- **Exact calibration of single-unit leaf terms:**
`nodeValue (U.unit (leaves a) (leaves b)) = B (a + b)` for all `a, b : ℕ`. -/
theorem nodeValue_unit_leaves {rows : Rows} (hR : presents (· ≤ 2) false rows) (a b : ℕ) :
    nodeValue (U.unit (leaves a) (leaves b)) = RnLimitRowCode.value (a + b) := by
  rw [← nodeValue_wrap_unit hR 1 (leaves a) (leaves b)]
  have hw : wrap 1 (U.unit (leaves a) (leaves b)) ≠ .nil := by simp [RnUnitWrapping.wrap]
  apply le_antisymm
  · exact value_le_of_codeCovers' hR (nodeCode_pattern hw) (siblingCode_pattern (a + b))
      (wrap_one_unit_leaves_covers_sibling a b)
  · exact value_le_of_codeCovers' hR (siblingCode_pattern (a + b)) (nodeCode_pattern hw)
      (sibling_covers_wrap_one_unit_leaves a b)

/-- With any number of outer wrappers: `nodeValue (wrap k (U.unit (leaves a) (leaves b))) = B (a + b)`. -/
theorem nodeValue_wrap_unit_leaves {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k a b : ℕ) :
    nodeValue (wrap k (U.unit (leaves a) (leaves b))) = RnLimitRowCode.value (a + b) := by
  rw [nodeValue_wrap_unit hR k, nodeValue_unit_leaves hR]

theorem pEp_eq_wrap : pEp = wrap 2 (U.unit .nil (leaves 1)) := rfl

/-- `nodeValue pEp = B 1`. -/
theorem nodeValue_pEp {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    nodeValue pEp = RnLimitRowCode.value 1 := by
  rw [pEp_eq_wrap]
  simpa [leaves, U.rep] using nodeValue_wrap_unit_leaves hR 2 0 1

/-- **Refutation of A-R1061's `wrap 1 pEp` test:**
every `wrap k pEp` has the exact same `nodeValue` as `pEp` (`= B 1`). -/
theorem nodeValue_wrap_pEp {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    nodeValue (wrap k pEp) = nodeValue pEp := by
  rw [pEp_eq_wrap, wrap_add, nodeValue_wrap_unit hR, nodeValue_wrap_unit hR]

theorem nodeValue_wrap_one_pEp_not_gt {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ¬ (nodeValue pEp < nodeValue (wrap 1 pEp)) := by
  rw [nodeValue_wrap_pEp hR 1]; exact lt_irrefl _

/-- Every limit-row source `RnLimitRowCode.source k` has `nodeValue = B (k + 1)`. -/
theorem nodeValue_limitRow_source {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    nodeValue (RnLimitRowCode.source k) = RnLimitRowCode.value (k + 1) := by
  change nodeValue (wrap 2 (U.unit (leaves 0) (leaves (k + 1)))) = _
  simpa using nodeValue_wrap_unit_leaves hR 2 0 (k + 1)

/-! ### 4. Triple refutation of rank faithfulness on `NoEmptyUnit` unit forests -/

theorem J0_mono {a b : Ord} (h : a ≤ b) : J 0 a ≤ J 0 b := by
  rw [J_zero, J_zero]
  exact add_le_add h (opow_le_opow_right omega0_pos h)

theorem J0_iter_mono_arg (m : ℕ) {a b : Ord} (h : a ≤ b) : (J 0)^[m] a ≤ (J 0)^[m] b := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact J0_mono ih

theorem nat_le_J0_iter : ∀ n : ℕ, (n : Ord) ≤ (J 0)^[n] 0
  | 0 => le_rfl
  | n + 1 => by
    rw [Nat.cast_succ, Function.iterate_succ_apply', J_zero]
    exact add_le_add (nat_le_J0_iter n) (Order.one_le_iff_pos.2 (Ordinal.opow_pos _ omega0_pos))

/-- `J 1 n = ε₀` for every finite `n : ℕ`. -/
theorem J_one_nat (n : ℕ) : J 1 (n : Ord) = ε₀ := by
  apply le_antisymm
  · have h1 : J 1 (n : Ord) = ⨆ m : ℕ, (J 0)^[m] (n : Ord) := by
      have := J_add_one 0 (n : Ord)
      rwa [zero_add] at this
    rw [h1]
    apply Ordinal.iSup_le
    intro m
    calc (J 0)^[m] (n : Ord) ≤ (J 0)^[m] ((J 0)^[n] 0) := J0_iter_mono_arg m (nat_le_J0_iter n)
      _ = (J 0)^[m + n] 0 := by rw [← Function.iterate_add_apply]
      _ ≤ ε₀ := (g_iter_lt_eps (m + n)).le
  · rw [← J_one_zero]
    exact J_mono_right 1 zero_le

/-- Constant-rank `NoEmptyUnit` family: `U.unit (leaves n) (leaves 1)`, rank `ε₀`. -/
def constRankUnit (n : ℕ) : U := U.unit (leaves n) (leaves 1)

/-- Growing-rank `NoEmptyUnit` family: `U.unit .nil (leaves (n + 1))`, rank `J (n + 1) 0`. -/
def growRankUnit (n : ℕ) : U := U.unit .nil (leaves (n + 1))

theorem constRankUnit_noEmptyUnit (n : ℕ) : NoEmptyUnit (constRankUnit n) :=
  ⟨by simp [leaves, U.rep], RnLimitRowCode.leaves_noEmptyUnit n,
    RnLimitRowCode.leaves_noEmptyUnit 1⟩

theorem growRankUnit_noEmptyUnit (n : ℕ) : NoEmptyUnit (growRankUnit n) :=
  ⟨by simp [leaves, U.rep], trivial, RnLimitRowCode.leaves_noEmptyUnit (n + 1)⟩

theorem t_constRankUnit (n : ℕ) : U.t (constRankUnit n) = ε₀ := by
  simp only [constRankUnit, U.t, RnLimitRowCode.leaves_value, Nat.cast_one]
  exact J_one_nat n

theorem t_growRankUnit (n : ℕ) : U.t (growRankUnit n) = J ((n + 1 : ℕ) : Ord) 0 := by
  simp [growRankUnit, U.t, RnLimitRowCode.leaves_value]

theorem t_constRankUnit_lt_growRankUnit {n : ℕ} (hn : 1 ≤ n) :
    U.t (constRankUnit n) < U.t (growRankUnit n) := by
  rw [t_constRankUnit, t_growRankUnit, ← J_one_zero]
  exact J_strict 0 (by exact_mod_cast (show 1 < n + 1 by omega))

/-- **Literal code collision:** `constRankUnit n` and `growRankUnit n` produce the exact
same `nodeCode` for every `n : ℕ`, despite having distinct ranks for `n ≥ 1`. -/
theorem nodeCode_constRankUnit_eq_growRankUnit (n : ℕ) :
    nodeCode (constRankUnit n) = nodeCode (growRankUnit n) := by
  unfold nodeCode constRankUnit growRankUnit
  have h : lay (U.unit (leaves n) (leaves 1)) = lay (U.unit (leaves 0) (leaves (n + 1))) := by
    rw [lay_unit_leaves, lay_unit_leaves, Nat.zero_add]
  simpa [leaves, U.rep] using congrArg layCode h

/-- **Refutation 1 (Failure of rank injectivity on `NoEmptyUnit` terms):**
distinct ranks `ε₀ < J 2 0` collide to the exact same `nodeCode` and `nodeValue`. -/
theorem nodeValue_not_rank_injective {rows : Rows} (_hR : presents (· ≤ 2) false rows) :
    ∃ x y : U, NoEmptyUnit x ∧ NoEmptyUnit y ∧ U.t x < U.t y ∧
      nodeCode x = nodeCode y ∧ nodeValue x = nodeValue y :=
  ⟨constRankUnit 1, growRankUnit 1, constRankUnit_noEmptyUnit 1, growRankUnit_noEmptyUnit 1,
    t_constRankUnit_lt_growRankUnit le_rfl, nodeCode_constRankUnit_eq_growRankUnit 1,
    congrArg (canonicalValue 2) (nodeCode_constRankUnit_eq_growRankUnit 1)⟩

/-- Exact node value of `constRankUnit n`: `B (n + 1)`. -/
theorem nodeValue_constRankUnit {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    nodeValue (constRankUnit n) = RnLimitRowCode.value (n + 1) :=
  nodeValue_unit_leaves hR n 1

/-- `nodeValue (constRankUnit n)` is strictly increasing in `n`, at constant rank `ε₀`. -/
theorem nodeValue_constRankUnit_strictMono {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    StrictMono (fun n => nodeValue (constRankUnit n)) := by
  intro a b hab
  dsimp only
  rw [nodeValue_constRankUnit hR a, nodeValue_constRankUnit hR b]
  exact RnLimitRowCode.value_strictMono hR (Nat.succ_lt_succ hab)

/-- **Constant-rank blowup cofinal in `σ`:** the `NoEmptyUnit` family `constRankUnit n`
has constant rank `ε₀` while its node values have supremum `σ = iterationSup`. -/
theorem iSup_nodeValue_constRankUnit_eq_sigma {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    (⨆ n : ℕ, nodeValue (constRankUnit n)) = RnLimitIterationCode.iterationSup := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    rw [nodeValue_constRankUnit hR n]
    exact Ordinal.le_iSup RnLimitRowCode.value (n + 1)
  · apply Ordinal.iSup_le
    intro n
    have hle : RnLimitRowCode.value n ≤ RnLimitRowCode.value (n + 1) :=
      (RnLimitRowCode.value_strictMono hR (Nat.lt_succ_self n)).le
    rw [← nodeValue_constRankUnit hR n] at hle
    exact hle.trans (Ordinal.le_iSup (fun m => nodeValue (constRankUnit m)) n)

/-- **Refutation 2 (Failure of rank faithfulness on `NoEmptyUnit` terms):**
`nodeValue` is not a function of rank `U.t`. -/
theorem nodeValue_not_function_of_rank {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ x y : U, NoEmptyUnit x ∧ NoEmptyUnit y ∧ U.t x = U.t y ∧ nodeValue x < nodeValue y :=
  ⟨constRankUnit 0, constRankUnit 1, constRankUnit_noEmptyUnit 0, constRankUnit_noEmptyUnit 1,
    by rw [t_constRankUnit, t_constRankUnit],
    nodeValue_constRankUnit_strictMono hR (by decide)⟩

/-- Appending an isolated leaf child raises `nodeValue` by at most `1`. -/
theorem nodeValue_child_nil_le {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {z : U} (hz : z ≠ .nil) :
    nodeValue (U.child z .nil) ≤ nodeValue z + 1 := by
  obtain ⟨g, hg, hglast⟩ := nodeValue_attained hR hz
  have hlen : (lay (U.child z .nil)).length = (lay z).length + 1 := by
    simp [lay]
  have hsz : size (nodeCode z) = (lay z).length := layCode_size _
  have hsz' : size (nodeCode (U.child z .nil)) = size (nodeCode z) + 1 := by
    rw [nodeCode, layCode_size, hlen, hsz]
  have hpos : 0 < size (nodeCode z) := by rw [hsz]; exact lay_length_pos hz
  let h : Fin (size (nodeCode (U.child z .nil))) → Ord := fun p =>
    if hp : p.val < size (nodeCode z) then g ⟨p.val, hp⟩
    else nodeValue z + 1
  have hg_le : ∀ q : Fin (size (nodeCode z)), g q ≤ nodeValue z := by
    intro q
    rw [← hglast]
    exact hg.1.monotone (show q.val ≤ size (nodeCode z) - 1 by omega)
  have hh_mono : StrictMono h := by
    intro p q hpq
    dsimp only [h]
    split_ifs with hp hq hq
    · exact hg.1 (show p.val < q.val from hpq)
    · exact (hg_le ⟨p.val, hp⟩).trans_lt (Order.lt_succ (nodeValue z))
    · omega
    · omega
  have hh_cov : covers rows 2 (nodeCode (U.child z .nil)) h := by
    refine ⟨hh_mono, ?_⟩
    intro r hr p q hpq
    have hpL : p.val < (lay (U.child z .nil)).length := by
      rw [← layCode_size]; exact p.isLt
    have hqL : q.val < (lay (U.child z .nil)).length := by
      rw [← layCode_size]; exact q.isLt
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · have hle : p ≤ q := by simpa [rel] using hpq
      exact (hR.1 _ _).2 (hh_mono.monotone hle)
    · change rel (layCode (lay (U.child z .nil))) 1 p.val q.val at hpq
      rw [layCode_one hpL hqL] at hpq
      by_cases hp : p.val < size (nodeCode z)
      · have hwf := (lay_wf z).bound p.val (by omega)
        have hsp : sp (lay (U.child z .nil)) p.val = sp (lay z) p.val := by
          simp only [lay]; exact sp_append_left (by omega)
        have hq : q.val < size (nodeCode z) := by
          have := hpq.2; rw [hsp] at this; omega
        dsimp only [h]
        rw [dif_pos hp, dif_pos hq]
        apply hg.2 1 (by decide) ⟨p.val, hp⟩ ⟨q.val, hq⟩
        change rel (layCode (lay z)) 1 p.val q.val
        rw [layCode_one (by omega) (by omega)]
        exact ⟨hpq.1, by rw [← hsp]; exact hpq.2⟩
      · have hpeq : p.val = size (nodeCode z) := by omega
        have h1 := hpq.1
        have hqeq : q.val = size (nodeCode z) := by omega
        have : p = q := Fin.ext (by omega)
        subst this
        exact (laws hR).refl _
    · change rel (layCode (lay (U.child z .nil))) 2 p.val q.val at hpq
      rw [layCode_two hpL hqL] at hpq
      rcases hpq with heq | ⟨hs, hq1⟩
      · have : p = q := Fin.ext heq
        subst this
        exact RnSerialCalibration.rows_refl hR (by decide) le_rfl _
      · have hp : p.val < size (nodeCode z) := by
          by_contra hge
          have hpeq : p.val = (lay z).length := by omega
          simp only [lay] at hs
          rw [kd_append_right (by omega), hpeq, Nat.sub_self] at hs
          cases hs
        have hkd : kd (lay (U.child z .nil)) p.val = kd (lay z) p.val := by
          simp only [lay]; exact kd_append_left (by omega)
        rw [hkd] at hs
        have hq : q.val < size (nodeCode z) := by
          have := ((lay_wf z).pr p.val (by omega) hs).2.1; omega
        dsimp only [h]
        rw [dif_pos hp, dif_pos hq]
        apply hg.2 2 le_rfl ⟨p.val, hp⟩ ⟨q.val, hq⟩
        change rel (layCode (lay z)) 2 p.val q.val
        rw [layCode_two (by omega) (by omega)]
        exact Or.inr ⟨hs, hq1⟩
  have hle := nodeValue_le_of_covers hR (by simp : U.child z .nil ≠ .nil) hh_cov
  have hlast : h ⟨size (nodeCode (U.child z .nil)) - 1, by omega⟩ = nodeValue z + 1 := by
    dsimp only [h]; rw [dif_neg (by omega)]
  rwa [hlast] at hle

/-- **Refutation 3 (Strict rank-order reversal on `NoEmptyUnit` terms):**
`x = constRankUnit 1` has rank `ε₀ < ε₀ + 1 = U.t (U.child pEp .nil)`, yet
`nodeValue (U.child pEp .nil) ≤ B 1 + 1 < B 2 = nodeValue (constRankUnit 1)`. -/
theorem nodeValue_reverses_rank {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ x y : U, NoEmptyUnit x ∧ NoEmptyUnit y ∧ U.t x < U.t y ∧ nodeValue y < nodeValue x := by
  refine ⟨constRankUnit 1, U.child pEp .nil, constRankUnit_noEmptyUnit 1, ?_, ?_, ?_⟩
  · exact ⟨RnLimitRowCode.source_noEmptyUnit 0, trivial⟩
  · rw [t_constRankUnit]
    have hy : U.t (U.child pEp .nil) = ε₀ + 1 := by
      simp [U.t, t_pEp]
    rw [hy]
    exact Order.lt_succ _
  · have hle : nodeValue (U.child pEp .nil) ≤ RnLimitRowCode.value 1 + 1 := by
      have hpne : pEp ≠ .nil := by simp [pEp]
      rw [← nodeValue_pEp hR]
      exact nodeValue_child_nil_le hR hpne
    rw [nodeValue_constRankUnit hR 1]
    have hmul : RnLimitRowCode.value 1 * ω ≤ RnLimitRowCode.value 2 :=
      RnSigmaOmegaBound.sibling_mul_omega_le_succ hR 1
    have hpos : (0 : Ord) < RnLimitRowCode.value 1 := by
      have h01 := RnLimitRowCode.value_strictMono hR (show 0 < 1 by decide)
      exact zero_le.trans_lt h01
    have hlt : RnLimitRowCode.value 1 + 1 < RnLimitRowCode.value 1 * ω := by
      have h1 : RnLimitRowCode.value 1 + 1 ≤ RnLimitRowCode.value 1 + RnLimitRowCode.value 1 :=
        add_le_add le_rfl (Order.one_le_iff_pos.2 hpos)
      have h2 : RnLimitRowCode.value 1 + RnLimitRowCode.value 1 = RnLimitRowCode.value 1 * 2 := by
        rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
      have h3 : RnLimitRowCode.value 1 * 2 < RnLimitRowCode.value 1 * ω :=
        (Ordinal.isNormal_mul_right hpos).strictMono (natCast_lt_omega0 2)
      exact (h1.trans_eq h2).trans_lt h3
    exact hle.trans_lt (hlt.trans_le hmul)

end LogicUnity.CrossRepo.RnNodeEncoderFaithfulness

#print axioms LogicUnity.CrossRepo.RnNodeEncoderFaithfulness.nodeValue_wrap_unit
#print axioms LogicUnity.CrossRepo.RnNodeEncoderFaithfulness.nodeValue_unit_leaves
#print axioms LogicUnity.CrossRepo.RnNodeEncoderFaithfulness.nodeValue_wrap_pEp
#print axioms LogicUnity.CrossRepo.RnNodeEncoderFaithfulness.nodeValue_wrap_one_pEp_not_gt
#print axioms LogicUnity.CrossRepo.RnNodeEncoderFaithfulness.nodeCode_constRankUnit_eq_growRankUnit
#print axioms LogicUnity.CrossRepo.RnNodeEncoderFaithfulness.nodeValue_not_rank_injective
#print axioms LogicUnity.CrossRepo.RnNodeEncoderFaithfulness.iSup_nodeValue_constRankUnit_eq_sigma
#print axioms LogicUnity.CrossRepo.RnNodeEncoderFaithfulness.nodeValue_not_function_of_rank
#print axioms LogicUnity.CrossRepo.RnNodeEncoderFaithfulness.nodeValue_reverses_rank
