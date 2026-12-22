import LogicUnity.CrossRepo.LineagesLevelCompare

/-!
# A short input cannot consume a long terminal chain of isolated points
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}
open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace
open Proofs.Dec5.F (exists_firstStrictPair firstStrictPair_horizon)
open RnGeneralKappaRecursion
variable {r m : ℕ}
variable {L p q : Ord}
open Proofs.N56 (existsB existsB_spec forallB forallB_spec primrec_existsB primrec_forallB)
variable {c s i j : ℕ} {δ : Ord}

theorem finite_below_size (H : presents (· ≤ 3) false R) (P : pattern 3 c)
    (l : canonicalValue 3 c < ω) :
    canonicalValue 3 c < (size c : Ord) := by
  obtain ⟨f,F,B⟩ := (canonical_lt_iff_bounded_cover H P _).mp l
  let g : Fin (size c) → Ord := fun i => (i.val : Ord)
  have m : StrictMono g := fun _ _ t => Nat.cast_lt.mpr t
  apply (canonical_lt_iff_bounded_cover H P _).mpr
  refine ⟨g,⟨m,?_⟩,fun i => Nat.cast_lt.mpr i.isLt⟩
  intro k a i j r
  rcases Nat.eq_zero_or_pos k with rfl|w
  · exact (H.1 _ _).mpr (m.monotone (show i ≤ j from r))
  have u := F.2 k a i j r
  rcases (presented_row_le H a u).eq_or_lt with e|e
  · rw [F.1.injective e]
    exact row_reflexive H w a _
  have T := strict_row_source_isLimit H w a e u
  obtain ⟨n,q⟩ := Ordinal.lt_omega0.mp (B i)
  rw [q] at T
  cases n with
  | zero => exact (not_lt_zero (by simpa using T.bot_lt : (0 : Ord) < 0)).elim
  | succ n =>
    rw [Nat.cast_succ,← Order.succ_eq_add_one] at T
    exact (lt_irrefl _ (T.succ_lt (Order.lt_succ _))).elim

theorem span_shift (b : Ord) (n : ℕ) :
    span b (n+1) = restartWidth b + (n : Ord) := by
  rw [span,show n+1 = 1+n from Nat.add_comm _ _,Nat.cast_add,Nat.cast_one,← add_assoc,
    restartWidth,Order.succ_eq_add_one]

theorem short_span (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (P : pattern 3 c) (l : size c ≤ n) (U : FirstArenaFit R (span b (n+1)) c) :
    FirstArenaFit R (span b n) c := by
  have p := P.1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have J : Cycle R b := level_cycle H A 0
  have E := split_shift H J.cut (shift_cut H J.cut) P
  rw [span_shift,firstArenaFit_iff_value_le H P,E] at U
  rw [span_shift,firstArenaFit_iff_value_le H P,E]
  obtain ⟨s,v,i,w,z⟩ := U
  refine ⟨s,v,i,w,fun h => ?_⟩
  have e := finite_below_size H (suffixCode_pattern P h) ((z h).trans_lt (natCast_lt_omega0 _))
  rw [size_suffixCode] at e
  have u := e.trans_le (Nat.cast_le.mpr (show size c - s ≤ m+1 by omega))
  rw [Nat.cast_succ,← Order.succ_eq_add_one] at u
  exact Order.lt_succ_iff.mp u

theorem short_root (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (P : pattern 3 c) (l : size c ≤ n)
    (U : FirstArenaFit (tailRows R (restartLimit (level b n))) (span b (n+1)) c) :
    FirstArenaFit R (level b n) c := by
  have p := P.1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have E := (rooted_iff (level_rooted H A (m+1)) P).mp U
  have B : FirstArenaFit (tailRows R (restartLimit (level b m))) (span b (m+1)) c := by
    apply (rooted_iff (level_rooted H A m) P).mpr
    rcases E with W|⟨i,W⟩
    · exact Or.inl (short_span H A P l W)
    refine Or.inr ⟨i,?_⟩
    by_cases v : 1 < size c
    · exact short_span H A (suffixCode_pattern P v) (by rw [size_suffixCode];omega) W
    exact ⟨_,emptyCodeCover (by rw [size_suffixCode];omega),fun _ => zero_le⟩
  obtain ⟨f,F,u⟩ := B
  let r := restartLimit (level b m)
  exact ⟨fun i => r+f i,⟨(isNormal_add_right _).strictMono.comp F.1,F.2⟩,
    fun _ => (isNormal_add_right _).monotone (u _)⟩

#print axioms finite_below_size
#print axioms short_span
#print axioms short_root

end
end LogicUnity.CrossRepo.Lineages
