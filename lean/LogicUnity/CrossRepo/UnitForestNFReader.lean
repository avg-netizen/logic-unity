import LogicUnity.CrossRepo.UnitForestNFTransient
import LogicUnity.CrossRepo.RnLimitIterationAlgorithm

/-!
# LogicUnity.CrossRepo.UnitForestNFReader

A semantic reader extending Astra's `RnLimitIterationAlgorithm.read`
(Gemini memo 2026-12-15, Proposition 4.4).

`readU u := readNF (evalU u)` returns `some n` exactly when `U.t u = ε_n`
(`readU_iff`), on **every** `u : U`.  It agrees with `read` wherever `read`
accepts (`readU_of_read`), and accepts forests that `read` rejects, e.g. a bare
unit with one leaf and a unit carrying a transient empty-limit-row unit
(`readU_strict`).  `read_repeated_E_none` remains true: the actual descendants
`U.E m (repeated 0 n)` are not `ε`-numbers, and `readU` rejects them too, but
`compareU` (= `cmpU`) compares them with everything (`cmpU_spec`).
-/

namespace LogicUnity.CrossRepo.UnitForestNF

open Ordinal Order
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnLimitRowCode
open LogicUnity.CrossRepo.RnLimitIterationSource
open LogicUnity.CrossRepo.RnLimitIterationAlgorithm
open NF

/-- Read a finite natural number `1 + 1 + ⋯ + 1`. -/
def readNat : NF → Option ℕ
  | .nil => some 0
  | .pow .nil r => (readNat r).map (· + 1)
  | _ => none

/-- Read `ε_n`. -/
def readNF : NF → Option ℕ
  | .eps i .nil => readNat i
  | _ => none

theorem readNat_iff : ∀ (x : NF) (n : ℕ), readNat x = some n ↔ x = natNF n
  | .nil, n => by
    cases n <;> simp [readNat, natNF]
  | .pow .nil r, n => by
    have ih := readNat_iff r
    cases n with
    | zero => simp [readNat, natNF]
    | succ n =>
      simp only [readNat, natNF, Option.map_eq_some_iff, NF.pow.injEq, true_and]
      constructor
      · rintro ⟨a, ha, h⟩
        have : a = n := by omega
        subst this; exact (ih a).1 ha
      · intro h; exact ⟨n, (ih n).2 h, rfl⟩
  | .pow (.eps _ _) _, n => by simp [readNat]; cases n <;> simp [natNF]
  | .pow (.pow _ _) _, n => by simp [readNat]; cases n <;> simp [natNF]
  | .eps _ _, n => by simp [readNat]; cases n <;> simp [natNF]

theorem readNF_iff (x : NF) (n : ℕ) : readNF x = some n ↔ x = .eps (natNF n) .nil := by
  unfold readNF
  split
  · rename_i i
    rw [readNat_iff]; simp
  · rename_i hx
    simp only [reduceCtorEq, false_iff]
    intro h; subst h; exact hx _ rfl

/-- The extended reader on unit forests. -/
def readU (u : U) : Option ℕ := readNF (evalU u)

/-- **Exact semantics on all of `U`.** -/
theorem readU_iff (u : U) (n : ℕ) : readU u = some n ↔ U.t u = ε_ (n : Ordinal.{0}) := by
  have hw : Norm (.eps (natNF n) .nil) := ⟨(natNF_spec n).1, trivial, by simp [hv]⟩
  have hv' : val (.eps (natNF n) .nil) = ε_ (n : Ordinal.{0}) := by
    simp [val, (natNF_spec n).2.1]
  rw [readU, readNF_iff]
  constructor
  · intro h; rw [← val_evalU, h, hv']
  · intro h; exact evalU_eq_of hw (by rw [hv', h])

theorem readU_rank (u : U) (n : ℕ) : readU u = some n ↔ HasRankU u (ε_ (n : Ordinal.{0})) := by
  rw [readU_iff, hasRankU_iff, eq_comm]

/-- **Backward compatibility** with Astra's reader. -/
theorem readU_of_read {u : U} {n : ℕ} (h : read u = some n) : readU u = some n := by
  rw [read_sound h, readU, evalU_repeated, readNF_iff]

theorem readU_repeated (n : ℕ) : readU (repeated 0 n) = some n :=
  readU_of_read (read_repeated n)

/-- **Strict extension**: a bare one-leaf unit (no wrappers) and a one-leaf unit over a
transient empty-limit-row unit both read as `ε₀`; `read` rejects both. -/
theorem readU_strict :
    read (.unit .nil (.child .nil .nil)) = none ∧
      readU (.unit .nil (.child .nil .nil)) = some 0 ∧
    read (.unit (.unit .nil .nil) (.child .nil .nil)) = none ∧
      readU (.unit (.unit .nil .nil) (.child .nil .nil)) = some 0 := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rw [readU_iff]
    show J (U.t (.child .nil .nil)) 0 = _
    have : U.t (.child .nil .nil) = 1 := by simp [U.t]
    rw [this, J_one_zero]; simp
  · rw [readU_iff]
    show J (U.t (.child .nil .nil)) (J 0 0) = _
    have : U.t (.child .nil .nil) = 1 := by simp [U.t]
    rw [this, J_one_eq_eps_of_least (ζ := 0)]
    · simp
    · intro η
      constructor
      · intro _; exact zero_le
      · intro _
        rw [J_zero]; simp
        exact lt_of_lt_of_le (by simpa using natCast_lt_epsilon 1 0)
          (eps_mono zero_le)

/-- The transient descendants are not `ε`-numbers: `readU` agrees with
`read_repeated_E_none` there. -/
theorem readU_E_repeated_none (n m : ℕ) : readU (U.E m (repeated 0 n)) = none := by
  cases n with
  | zero => rw [readU, evalU_E_repeated_zero]; rfl
  | succ k => rw [readU, evalU_E_repeated_succ]; rfl

/-- Total comparison, extending `compareSource` (which is `some` only on `read`-accepted
inputs). -/
theorem compareSource_some_eq_cmpU {u v : U} {o : Ordering}
    (h : compareSource u v = some o) : cmpU u v = o := by
  unfold compareSource at h
  cases hu : read u with
  | none => simp [hu] at h
  | some n =>
    cases hv : read v with
    | none => simp [hu, hv] at h
    | some k =>
      simp only [hu, hv, Option.some.injEq] at h
      subst h
      rw [cmpU_spec, read_sound hu, read_sound hv, first_repeated_value, first_repeated_value]
      rcases lt_trichotomy n k with hnk | rfl | hnk
      · rw [compare_of_lt (veblen_lt_veblen_iff_right.2 (by exact_mod_cast hnk)),
          Nat.compare_eq_lt.2 hnk]
      · simp
      · rw [compare_of_gt (veblen_lt_veblen_iff_right.2 (by exact_mod_cast hnk)),
          Nat.compare_eq_gt.2 hnk]

end LogicUnity.CrossRepo.UnitForestNF

#print axioms LogicUnity.CrossRepo.UnitForestNF.readU_iff
#print axioms LogicUnity.CrossRepo.UnitForestNF.readU_of_read
#print axioms LogicUnity.CrossRepo.UnitForestNF.readU_strict
#print axioms LogicUnity.CrossRepo.UnitForestNF.compareSource_some_eq_cmpU

/-! Executed checks (bounded, concrete; not used in any proof). -/
#eval LogicUnity.CrossRepo.UnitForestNF.evalU (LogicUnity.TrackA.U.E 1
  (LogicUnity.CrossRepo.RnLimitIterationSource.repeated 0 0))
#eval LogicUnity.CrossRepo.UnitForestNF.evalU (LogicUnity.TrackA.U.E 2
  (LogicUnity.CrossRepo.RnLimitIterationSource.repeated 0 2))
#eval LogicUnity.CrossRepo.UnitForestNF.evalU (LogicUnity.CrossRepo.RnLimitRowCode.source 1)
#eval LogicUnity.CrossRepo.UnitForestNF.cmpU
  (LogicUnity.TrackA.U.E 3 (LogicUnity.CrossRepo.RnLimitRowCode.source 1))
  (LogicUnity.CrossRepo.RnLimitRowCode.source 1)
#eval (List.range 4).map fun m => LogicUnity.CrossRepo.UnitForestNF.readU
  (LogicUnity.TrackA.U.E m (LogicUnity.CrossRepo.RnLimitRowCode.source 1))
