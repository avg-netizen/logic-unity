import LogicUnity.CrossRepo.BOPathProjectionOpening

/-!
# Adding any pure isolated suffix to an arbitrary ranked prefix

The prefix may itself be unstable.
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
open RawFrozenSuffixCopy RawStableCopy RawTransientClosure
open RawPrefixRelativeRank (Relative)
open LogicUnity.Lanes.AstraA6.BlockAmplification
open Above.Words
open RawPointerWords (encode encode_pure encode_valid_iff)
variable {F : Pat}

theorem pure_add (u : Valid U) (r : HasRankRaw U a) (h : HasRankRaw P x)
    (v : Valid P) (p : Pure P) {D : Pat} (q : P=base++D) (i : Isolated D) :
    HasRankRaw (inflate U D) (a+x) := by
  induction h generalizing D with
  | @zero P c =>
    have z : D=[] := by
      by_contra n
      have long : 2<P.length := by
        rw [q,List.length_append,show base.length=2 from rfl]
        exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr n)
      have t := terminal_other v long (by rw [c];decide)
      rw [show skeleton P=P from p,c] at t
      contradiction
    simpa [z,inflate,Lift] using r
  | @del P b c =>
    have t := terminal_other v (case_nonzero_size v (by rw [c];decide)) (by rw [c];decide)
    rw [show skeleton P=P from p,c] at t
    contradiction
  | @trans P Q b c => exact (pure_no_M v p c).elim
  | @succ P b c h ih =>
    subst P
    have n : D≠[] := by rintro rfl;contradiction
    have k := (same_case_above u v i n).trans c
    have e : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,c]
    have j : Isolated D.dropLast := fun r m=>i r (List.dropLast_prefix D |>.subset m)
    rw [←add_assoc]
    apply HasRankRaw.succ k
    rw [(drop_shift U n).1]
    exact ih (raw_call_valid v e) (pure_closed v p ⟨0,e⟩) (drop_shift U n).2 j
  | @lim P f w c h _ ih =>
    subst P
    have n : D≠[] := by rintro rfl;contradiction
    have k := (same_case_above u v i n).trans c
    have each (m : ℕ) :
        ∃ Y,E (inflate U D) (m+1)=some Y ∧ HasRankRaw Y (a+f m) := by
      have e : rawStep (base++D) m=some (w m) := by simpa only [rawStep,c] using h m
      obtain ⟨Z,t,y,j⟩ := open_shift u v i c (h m)
      exact ⟨_,y,ih m (raw_call_valid v e) (pure_closed v p ⟨m,e⟩) t j⟩
    choose Z ok using each
    rw [Ordinal.add_iSup]
    exact .lim _ Z k (fun m=>(ok m).1) (fun m=>(ok m).2)

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.pure_add
