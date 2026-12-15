import LogicUnity.CrossRepo.RnLimitIterationCode

/-!
# Executable recognition of literal finite unit iterations

The reader traverses actual U constructors. It accepts exactly the two
ordinary wrappers around a nonempty run of units with one-leaf limit rows,
retaining the initial forest chain. It does not accept a forest of
independent wrapped unit roots or a deeper limit-row source.
-/

namespace LogicUnity.CrossRepo.RnLimitIterationAlgorithm

open OriginalProblems.Patterns Ordinal
open Proofs.N61
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnLimitRowCode
open LogicUnity.CrossRepo.RnLimitIterationSource
open LogicUnity.CrossRepo.RnLimitIterationCode

def readBody : U → Option ℕ
  | .nil => some 0
  | .unit i (.child .nil .nil) => (readBody i).map (·+1)
  | _ => none

theorem readBody_rep (n : ℕ) :
    readBody (U.repUnit n .nil (leaves 1)) = some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (readBody (U.repUnit n .nil (leaves 1))).map (·+1) = some (n+1)
    rw [ih]
    rfl

theorem readBody_sound {u : U} {n : ℕ} (h : readBody u = some n) :
    u = U.repUnit n .nil (leaves 1) := by
  induction u generalizing n with
  | nil =>
    have hn : n=0 := (Option.some.inj h).symm
    subst n
    rfl
  | child i k _ _ => simp [readBody] at h
  | unit i l ih _ =>
    cases l with
    | nil => simp [readBody] at h
    | unit _ _ => simp [readBody] at h
    | child a b =>
      cases a with
      | child _ _ => simp [readBody] at h
      | unit _ _ => simp [readBody] at h
      | nil =>
        cases b with
        | child _ _ => simp [readBody] at h
        | unit _ _ => simp [readBody] at h
        | nil =>
          change (readBody i).map (·+1) = some n at h
          cases hi : readBody i with
          | none => simp [hi] at h
          | some k =>
            have hn : k+1=n := by simpa [hi] using h
            subst n
            rw [ih hi]
            rfl

theorem readBody_iff (u : U) (n : ℕ) :
    readBody u = some n ↔ u = U.repUnit n .nil (leaves 1) :=
  ⟨readBody_sound,fun h => h ▸ readBody_rep n⟩

/-- The result is the epsilon index, one less than the nonempty unit count. -/
def read : U → Option ℕ
  | .child .nil (.child .nil (.unit i (.child .nil .nil))) => readBody i
  | _ => none

theorem read_repeated (n : ℕ) : read (repeated 0 n) = some n := by
  exact readBody_rep n

theorem read_sound {u : U} {n : ℕ} (h : read u = some n) :
    u = repeated 0 n := by
  unfold read at h
  split at h
  · rename_i i
    have hi := readBody_sound h
    subst i
    rfl
  all_goals cases h

theorem read_iff (u : U) (n : ℕ) :
    read u = some n ↔ u = repeated 0 n :=
  ⟨read_sound,fun h => h ▸ read_repeated n⟩

theorem read_E (m : ℕ) : read (U.E m (source 1)) = some (2^m-1) := by
  rw [limitRow_E,read_repeated]

theorem read_limit_none : read (source 1) = none := rfl

/-- The reader represents the next limit's E sequence, but does not absorb
its own transient empty-limit-row steps. General call closure is separate. -/
theorem read_repeated_E_none (n m : ℕ) :
    read (U.E m (repeated 0 n)) = none := by
  rw [repeated_E]
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos m).ne'
  rw [hq]
  rfl

/-- Encode an accepted actual source into an original natural-number code. -/
def encodeSource (u : U) : Option ℕ := (read u).map encode

theorem encodeSource_repeated (n : ℕ) :
    encodeSource (repeated 0 n) = some (encode n) := by
  simp [encodeSource,read_repeated]

theorem encodeSource_E (m : ℕ) :
    encodeSource (U.E m (source 1)) = some (encode (2^m-1)) := by
  simp [encodeSource,read_E]

theorem encoded_pattern {u : U} {c : ℕ} (h : encodeSource u = some c) :
    pattern 2 c := by
  unfold encodeSource at h
  cases hr : read u with
  | none => simp [hr] at h
  | some n =>
    have hc : encode n=c := by simpa [hr] using h
    rw [← hc]
    exact encode_pattern n

theorem read_rank {u : U} {n : ℕ} (h : read u = some n) :
    HasRankU u (ε_ (n : Ord)) := by
  rw [read_sound h]
  exact first_repeated_rank n

def compareSource (u v : U) : Option Ordering :=
  match read u,read v with
  | some n,some m => some (compare n m)
  | _,_ => none

theorem compareSource_lt_rank {u v : U} {n m : ℕ}
    (hu : read u=some n) (hv : read v=some m) :
    compareSource u v = some .lt ↔ U.t u<U.t v := by
  simp only [compareSource,hu,hv,Option.some.injEq]
  rw [read_sound hu,read_sound hv,(repeated_strictMono 0).lt_iff_lt]
  exact Nat.compare_eq_lt

theorem compareSource_eq_rank {u v : U} {n m : ℕ}
    (hu : read u=some n) (hv : read v=some m) :
    compareSource u v = some .eq ↔ U.t u=U.t v := by
  simp only [compareSource,hu,hv,Option.some.injEq]
  rw [read_sound hu,read_sound hv,(repeated_strictMono 0).injective.eq_iff]
  exact Nat.compare_eq_eq

theorem compareSource_gt_rank {u v : U} {n m : ℕ}
    (hu : read u=some n) (hv : read v=some m) :
    compareSource u v = some .gt ↔ U.t v<U.t u := by
  simp only [compareSource,hu,hv,Option.some.injEq]
  rw [read_sound hu,read_sound hv,(repeated_strictMono 0).lt_iff_lt]
  exact Nat.compare_eq_gt

theorem compareSource_lt_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {u v : U} {n m : ℕ} (hu : read u=some n) (hv : read v=some m) :
    compareSource u v = some .lt ↔
      canonicalValue 2 (encode n)<canonicalValue 2 (encode m) := by
  rw [compareSource_lt_rank hu hv,read_sound hu,read_sound hv]
  exact RnLimitIterationCode.rank_lt_iff_value_lt hR n m

theorem compareSource_eq_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {u v : U} {n m : ℕ} (hu : read u=some n) (hv : read v=some m) :
    compareSource u v = some .eq ↔
      canonicalValue 2 (encode n)=canonicalValue 2 (encode m) := by
  rw [compareSource_eq_rank hu hv,read_sound hu,read_sound hv]
  exact RnLimitIterationCode.rank_eq_iff_value_eq hR n m

theorem compareSource_gt_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {u v : U} {n m : ℕ} (hu : read u=some n) (hv : read v=some m) :
    compareSource u v = some .gt ↔
      canonicalValue 2 (encode m)<canonicalValue 2 (encode n) := by
  rw [compareSource_gt_rank hu hv,read_sound hu,read_sound hv]
  exact RnLimitIterationCode.rank_lt_iff_value_lt hR m n

end LogicUnity.CrossRepo.RnLimitIterationAlgorithm
