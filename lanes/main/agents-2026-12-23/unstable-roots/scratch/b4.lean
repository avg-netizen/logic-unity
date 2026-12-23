theorem walk_reaches : ∀ {xs : List ℕ} {P : Pat}, walk rawStep P xs = some Q → Reaches P Q
  | [],P,h => by obtain rfl := Option.some.inj h; exact .refl _
  | i::xs,P,h => by obtain ⟨R,e,h⟩ := Option.bind_eq_some_iff.mp h; exact (Reaches.call ⟨i,e⟩).trans (walk_reaches h)
theorem reaches_valid (v : Valid P) (w : Reaches P Q) : Valid Q := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact v
  | head e _ ih => obtain ⟨_,e⟩ := e; exact raw_call_valid ih e

/-! ## The scan is wrong at this root -/

/-- An address in the first child, and one in the second. -/
def adA : List ℕ := [0,0,0]
def adB : List ℕ := 1::List.replicate 12 0
def adC : List ℕ := 1::List.replicate 13 0
theorem comT_succ (k : ℕ) : HasRankRaw (comT k++[sR (4*k+3)]) (((2*k : ℕ) : O)+1) :=
  .succ (case_sR (comT_base k) (by rw [comT_len])) (by rw [List.dropLast_concat]; exact comT_rank k)
theorem name_A : Names limR adA ((3 : ℕ) : O) := by
  refine ⟨comT 1++[sR 7]++[sR 8],by decide +kernel,by decide +kernel,?_⟩
  rw [List.dropLast_concat]
  have := comT_succ 1
  rwa [show ((2*1 : ℕ) : O)+1 = ((3 : ℕ) : O) by norm_num] at this
theorem name_B : Names limR adB ((3 : ℕ) : O) := by
  refine ⟨comT 1++[sR 7]++[sR 8],by decide +kernel,by decide +kernel,?_⟩
  rw [List.dropLast_concat]
  have := comT_succ 1
  rwa [show ((2*1 : ℕ) : O)+1 = ((3 : ℕ) : O) by norm_num] at this
theorem name_C : Names limR adC ((2 : ℕ) : O) := by
  refine ⟨comT 1++[sR 7],by decide +kernel,by decide +kernel,?_⟩
  rw [List.dropLast_concat]
  simpa using comT_rank 1
/-- **The old comparison fails at a valid ranked root**: `adC` names 2 and `adA` names 3, and the scan does not say that the first is earlier. -/
theorem scan_misses : BOPath.earlier limR adC adA = false ∧ BOPath.earlier limR adA adC = false := by decide +kernel
/-- **Two addresses of the same tape**, name 3 for both, and the scan says that the first is earlier. -/
theorem scan_false_less : BOPath.earlier limR adA adB = true ∧ walk rawStep limR adA = walk rawStep limR adB := by decide +kernel
/-- **Stability cannot be left out** of the comparison for names of one root. -/
theorem stable_needed : ∃ P, Valid P ∧ HasRankRaw P ω ∧ P.length = 6 ∧
    (∃ xs ys, ∃ a b : O, Names P xs a ∧ Names P ys b ∧ a < b ∧ BOPath.earlier P xs ys = false) ∧ ∃ xs ys, ∃ a : O, Names P xs a ∧ Names P ys a ∧ BOPath.earlier P xs ys = true :=
  ⟨limR,limR_valid,limR_rank,rfl,⟨adC,adA,_,_,name_C,name_A,by exact_mod_cast (by omega : 2 < 3),scan_misses.1⟩,adA,adB,_,name_A,name_B,scan_false_less.1⟩
/-- **Two tapes of this cone, the shorter with the greater rank**: 14 rows and rank 8, 15 rows and rank 7. -/
theorem rows_not_rank : ∃ U W, Reaches limR U ∧ Reaches limR W ∧ U.length = 14 ∧ W.length = 15 ∧ HasRankRaw U ((8 : ℕ) : O) ∧ HasRankRaw W ((7 : ℕ) : O) := by
  refine ⟨rawT 4,comT 3++[sR 15],walk_reaches (xs:=[1]) (by decide +kernel),walk_reaches (xs:=[1,0,0,0]) (by decide +kernel),rfl,rfl,rawT_rank 3,?_⟩
  have := comT_succ 3
  rwa [show ((2*3 : ℕ) : O)+1 = ((7 : ℕ) : O) by norm_num] at this
