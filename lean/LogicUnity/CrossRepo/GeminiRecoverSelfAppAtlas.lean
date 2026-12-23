import LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers

/-!
# RECOVER: Pointwise self-application bounds, discontinuity at κ₁, and cross-rank Atlas invariance for n ≤ 3

For any limit ordinal `o` and any strong movers `a, b, z : Self ho` in `universeAlgebra ho`:
1. `app_le_of_le`: if `∀ x, act b x ≤ act a x`, then `∀ x, act (app a b) x ≤ act a x`.
2. `self_app_le`: `∀ x, act (app z z) x ≤ act z x`.
3. `self_app_eq_iff_mem_range`: `act (app z z) x = act z x ↔ ∃ y, act z y = x`.
4. `discontinuous_at_kappa_one`: `∃ μ < κ₂, ∀ y < κ₁, act z y ≤ μ` (every strong mover
   is discontinuous at `κ₁ = z(κ₀)`), and the least such `μ` is the exact threshold below
   `γ 3` for both `z` and `z · z`.
5. Exact cross-rank, unrelated-mover invariance `Atlas z n = Atlas z' n` for `n = 0, 1, 2, 3`
   with explicit classifications (cardinalities 2, 3, 4, 7), matching `DotRecoverFullOrbitAtlas`.
-/

-- Reuse the later adjoint proof for the bounds. The finite comparisons below
-- identify the original tier tables with the corresponding canonical atlases.

namespace LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeAbstractTables AppDyadicCritical
open scoped Classical

universe u v

section UniversalBounds

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

theorem app_le_of_le (a b : Self ho)
    (hle : ∀ x : Set.Iio o, (Alg).act b x ≤ (Alg).act a x) (x : Set.Iio o) :
    (Alg).act ((Alg).app a b) x ≤ (Alg).act a x :=
  GeminiRecoverUnrelatedMovers.app_le_of_le a b hle x

theorem self_app_le (z : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app z z) x ≤ (Alg).act z x :=
  GeminiRecoverUnrelatedMovers.self_app_le z x

theorem self_app_lt_of_not_mem_range (z : Self ho) (x : Set.Iio o)
    (hx : ∀ y : Set.Iio o, (Alg).act z y ≠ x) :
    (Alg).act ((Alg).app z z) x < (Alg).act z x :=
  (GeminiRecoverUnrelatedMovers.self_app_lt_iff_not_mem_range z x).mpr (fun ⟨y, hy⟩ => hx y hy)

theorem self_app_eq_iff_mem_range (z : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app z z) x = (Alg).act z x ↔ ∃ y : Set.Iio o, (Alg).act z y = x :=
  GeminiRecoverUnrelatedMovers.self_app_eq_iff_mem_range z x

/-- Iterated self-application `z, z·z, (z·z)·(z·z), ...`. -/
noncomputable def selfIter (z : Self ho) : ℕ → Self ho
  | 0 => z
  | k + 1 => (Alg).app (selfIter z k) (selfIter z k)

/-- Iterated self-application is pointwise antitone. -/
theorem selfIter_antitone (z : Self ho) {m n : ℕ} (h : m ≤ n) (x : Set.Iio o) :
    (Alg).act (selfIter z n) x ≤ (Alg).act (selfIter z m) x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (self_app_le (selfIter z _) x).trans ih

end UniversalBounds

section CriticalAndDiscontinuity

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private noncomputable abbrev k0 (z : Self ho) : Set.Iio o := (Alg).crit z
private noncomputable abbrev k1 (z : Self ho) : Set.Iio o := (Alg).act z (k0 z)
private noncomputable abbrev k2 (z : Self ho) : Set.Iio o := (Alg).act z (k1 z)

theorem discontinuous_at_kappa_one (z : Self ho) :
    ∃ μ : Set.Iio o, μ < k2 z ∧ ∀ y : Set.Iio o, y < k1 z → (Alg).act z y ≤ μ :=
  GeminiRecoverUnrelatedMovers.discontinuous_at_kappa_one z

/-- The exact supremum `μ = sup_{y < κ₁} z(y)` below `κ₂`. -/
noncomputable def mu (z : Self ho) : Set.Iio o :=
  WellFounded.min wellFounded_lt
    {μ : Set.Iio o | μ < k2 z ∧ ∀ y : Set.Iio o, y < k1 z → (Alg).act z y ≤ μ}
    (discontinuous_at_kappa_one z)

theorem mu_lt_k2 (z : Self ho) : mu z < k2 z :=
  GeminiRecoverUnrelatedMovers.mu_lt_k2 z

theorem act_z_le_mu (z : Self ho) {y : Set.Iio o} (hy : y < k1 z) : (Alg).act z y ≤ mu z :=
  GeminiRecoverUnrelatedMovers.act_z_le_mu z hy

theorem lt_mu_exists (z : Self ho) {x : Set.Iio o} (hx : x < mu z) :
    ∃ y : Set.Iio o, y < k1 z ∧ x < (Alg).act z y :=
  GeminiRecoverUnrelatedMovers.lt_mu_exists z hx

theorem k1_lt_mu (z : Self ho) : k1 z < mu z :=
  GeminiRecoverUnrelatedMovers.k1_lt_mu z

theorem gamma_three_le_app_mu (z : Self ho) :
    gamma Alg z 3 ≤ (Alg).act (num Alg z 2) (mu z) :=
  (GeminiRecoverUnrelatedMovers.gamma_three_lt_app_mu z).le

theorem act_z_lt_gamma_three_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act z x < gamma Alg z 3 ↔ x < mu z :=
  GeminiRecoverUnrelatedMovers.act_z_lt_gamma_three_iff z x

theorem act_num_two_lt_gamma_three_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num Alg z 2) x < gamma Alg z 3 ↔ x < mu z :=
  GeminiRecoverUnrelatedMovers.act_num_two_lt_gamma_three_iff z x

theorem exists_gap_below_mu (z : Self ho) :
    ∃ x : Set.Iio o, k1 z < x ∧ x < mu z ∧ ∀ y : Set.Iio o, (Alg).act z y ≠ x :=
  GeminiRecoverUnrelatedMovers.exists_gap_below_mu z

end CriticalAndDiscontinuity

section FiniteAtlas

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

/-- Exact definitions of `Letters`, `Signature`, `output`, `sig`, `Atlas` matching
`DotRecoverFullOrbitAtlas`. -/
abbrev Letters (n : ℕ) := Fin (2^n)
abbrev Signature (n : ℕ) := (Letters n → Bool) × (Letters n → Letters n → Bool)

noncomputable def output (z : Self ho) (n : ℕ) (a : Letters n) (x : Set.Iio o) : Set.Iio o :=
  (universeAlgebra ho).act (num (universeAlgebra ho) z (a.val + 1)) x

noncomputable def sig (z : Self ho) (n : ℕ) (x : Set.Iio o) : Signature n :=
  (fun a => decide (output z n a x < gamma (universeAlgebra ho) z n),
    fun a b => decide (output z n a x < output z n b x ∧
      output z n a x < gamma (universeAlgebra ho) z n ∧
      output z n b x < gamma (universeAlgebra ho) z n))

noncomputable def Atlas (z : Self ho) (n : ℕ) : Set (Signature n) := Set.range (sig z n)

/-- Purely combinatorial signature induced by a finite tier assignment (`none` = at or above cap). -/
def mkSig {n : ℕ} (tier : Letters n → Option ℕ) : Signature n :=
  (fun a => (tier a).isSome,
   fun a b => match tier a, tier b with
     | some ka, some kb => decide (ka < kb)
     | _, _ => false)

/-! ### Level n = 0 (2 signatures) -/

def tier0 : Fin 2 → Letters 0 → Option ℕ
  | 0 => ![some 0]
  | 1 => ![none]

def canonSig0 (i : Fin 2) : Signature 0 := mkSig (tier0 i)

theorem canonSig0_injective : Function.Injective canonSig0 :=
  by
    unfold Function.Injective
    decide

theorem atlas_zero_eq (z : Self ho) : Atlas z 0 = Set.range canonSig0 :=
  by
    change GeminiRecoverUnrelatedMovers.Atlas z 0 = _
    rw [GeminiRecoverUnrelatedMovers.atlas_eq_canonical0]
    ext s
    simp only [GeminiRecoverUnrelatedMovers.canonicalAtlas0,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; decide
      · right; decide

theorem atlas_eq_zero (z : Self ho) (z' : Self ho') : Atlas z 0 = Atlas z' 0 :=
  by rw [atlas_zero_eq, atlas_zero_eq]

/-! ### Level n = 1 (3 signatures) -/

def tier1 : Fin 3 → Letters 1 → Option ℕ
  | 0 => ![some 0, some 0]
  | 1 => ![none, some 0]
  | 2 => ![none, none]

def canonSig1 (i : Fin 3) : Signature 1 := mkSig (tier1 i)

theorem canonSig1_injective : Function.Injective canonSig1 :=
  by
    unfold Function.Injective
    decide

theorem atlas_one_eq (z : Self ho) : Atlas z 1 = Set.range canonSig1 :=
  by
    change GeminiRecoverUnrelatedMovers.Atlas z 1 = _
    rw [GeminiRecoverUnrelatedMovers.atlas_eq_canonical1]
    ext s
    simp only [GeminiRecoverUnrelatedMovers.canonicalAtlas1,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; decide
      · right; left; decide
      · right; right; decide

theorem atlas_eq_one (z : Self ho) (z' : Self ho') : Atlas z 1 = Atlas z' 1 :=
  by rw [atlas_one_eq, atlas_one_eq]

/-! ### Level n = 2 (4 signatures) -/

def tier2 : Fin 4 → Letters 2 → Option ℕ
  | 0 => ![some 0, some 0, some 0, some 0]
  | 1 => ![some 1, some 0, none, some 0]
  | 2 => ![none, none, none, some 0]
  | 3 => ![none, none, none, none]

def canonSig2 (i : Fin 4) : Signature 2 := mkSig (tier2 i)

theorem canonSig2_injective : Function.Injective canonSig2 :=
  by
    unfold Function.Injective
    decide

theorem atlas_two_eq (z : Self ho) : Atlas z 2 = Set.range canonSig2 :=
  by
    change GeminiRecoverUnrelatedMovers.Atlas z 2 = _
    rw [GeminiRecoverUnrelatedMovers.atlas_eq_canonical2]
    ext s
    simp only [GeminiRecoverUnrelatedMovers.canonicalAtlas2,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; decide
      · right; left; decide
      · right; right; left; decide
      · right; right; right; decide

theorem atlas_eq_two (z : Self ho) (z' : Self ho') : Atlas z 2 = Atlas z' 2 :=
  by rw [atlas_two_eq, atlas_two_eq]

/-! ### Level n = 3 (7 signatures) -/

def tier3 : Fin 7 → Letters 3 → Option ℕ
  | 0 => ![some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0]
  | 1 => ![some 1, some 0, some 2, some 0, some 1, some 0, none, some 0]
  | 2 => ![some 1, some 1, none, some 0, none, none, none, some 0]
  | 3 => ![some 2, some 1, none, some 0, none, none, none, some 0]
  | 4 => ![none, none, none, some 0, none, none, none, some 0]
  | 5 => ![none, none, none, none, none, none, none, some 0]
  | 6 => ![none, none, none, none, none, none, none, none]

def canonSig3 (i : Fin 7) : Signature 3 := mkSig (tier3 i)

theorem canonSig3_injective : Function.Injective canonSig3 :=
  by
    unfold Function.Injective
    decide

theorem atlas_three_eq (z : Self ho) : Atlas z 3 = Set.range canonSig3 :=
  by
    change GeminiRecoverUnrelatedMovers.Atlas z 3 = _
    rw [GeminiRecoverUnrelatedMovers.atlas_eq_canonical3]
    ext s
    simp only [GeminiRecoverUnrelatedMovers.canonicalAtlas3,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨6, by decide⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; decide
      · right; left; decide
      · right; right; left; decide
      · right; right; right; left; decide
      · right; right; right; right; left; decide
      · right; right; right; right; right; left; decide
      · right; right; right; right; right; right; decide

theorem atlas_eq_three (z : Self ho) (z' : Self ho') : Atlas z 3 = Atlas z' 3 :=
  by rw [atlas_three_eq, atlas_three_eq]

/-- **Unified cross-rank invariance for all `n ≤ 3`**. -/
theorem atlas_eq_of_le_three (z : Self ho) (z' : Self ho') {n : ℕ} (hn : n ≤ 3) :
    Atlas z n = Atlas z' n :=
  GeminiRecoverUnrelatedMovers.atlas_eq_of_le_four z z' (by omega)

end FiniteAtlas

end LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas

#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.app_le_of_le
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.self_app_le
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.self_app_eq_iff_mem_range
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.selfIter_antitone
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.discontinuous_at_kappa_one
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.act_z_lt_gamma_three_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.act_num_two_lt_gamma_three_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.exists_gap_below_mu
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.atlas_zero_eq
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.atlas_one_eq
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.atlas_two_eq
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.atlas_three_eq
#print axioms LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas.atlas_eq_of_le_three
