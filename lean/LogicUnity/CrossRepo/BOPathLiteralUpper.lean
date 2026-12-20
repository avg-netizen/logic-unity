import LogicUnity.CrossRepo.BOPathLiteralQuotient

/-!
# Two-sided estimates on the literal order

At a branching root the exponent is the quotient of the rank by
omega. The order then stops at most one position beyond that power.
For epsilon ranks this is exact.
-/

namespace LogicUnity.CrossRepo.BOPath.Literal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RankLowerBounds (LitLT litLT_isWellOrder rank_lt_literal_type)
open Order (IsSuccLimit)
variable {c d : O} {f g : List ℕ → O}


theorem at_branch (p : Root P) (r : HasRankRaw P a) (l : Raw.case P=.limit) :
    HasTop P ((ω:O)^(a/ω)) := by
  cases r with
  | zero c | del c _ | succ c _ | trans c _ _ => rw [l] at c;cases c
  | lim v q c e u =>
    have k (i : ℕ) : rawStep P i=some (q i) := by simpa [rawStep,c] using e i
    apply split_at (v:=v) k
    · exact fun i=>limit_gap p.valid p.stable p.free (.lim v q c e u) (u i) c (e i)
    exact fun i=>fits (p.child (k i)) (u i)

theorem lower (r : HasRankRaw P a) [IsWellOrder _ (LitLT P)] :
    a+1≤Ordinal.type (LitLT P) :=
  Order.succ_le_iff.mpr (rank_lt_literal_type r)

theorem upper (p : Root P) (r : HasRankRaw P a) [IsWellOrder _ (LitLT P)] :
    Ordinal.type (LitLT P)<(ω:O)^(a/ω+1) := by
  obtain ⟨_,l,u⟩ := fits p r
  exact u.bounds.trans_lt ((cap_limit _).add_one_lt l)

theorem upper_branch (p : Root P) (r : HasRankRaw P a) (l : Raw.case P=.limit)
    [IsWellOrder _ (LitLT P)] :
    Ordinal.type (LitLT P)≤(ω:O)^(a/ω)+1 := (at_branch p r l).bounds

theorem branch_exact (p : Root P) (r : HasRankRaw P a) (l : Raw.case P=.limit)
    (e : (ω:O)^a=a) [IsWellOrder _ (LitLT P)] : Ordinal.type (LitLT P)=a+1 := by
  have k : a/ω≤a := (isNormal_mul_right omega0_pos).strictMono.le_apply.trans (mul_div_le a ω)
  exact le_antisymm ((upper_branch p r l).trans
    (add_le_add (((isNormal_opow one_lt_omega0).monotone k).trans_eq e) le_rfl)) (lower r)

theorem root_bounds (p : Root P) (r : HasRankRaw P a) :
    letI := litLT_isWellOrder (raw_calls_accessible r)
    a+1≤Ordinal.type (LitLT P) ∧ Ordinal.type (LitLT P)<(ω:O)^(a/ω+1) := by
  letI := litLT_isWellOrder (raw_calls_accessible r)
  exact ⟨lower r,upper p r⟩

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.at_branch
#print axioms LogicUnity.CrossRepo.BOPath.Literal.lower
#print axioms LogicUnity.CrossRepo.BOPath.Literal.upper
#print axioms LogicUnity.CrossRepo.BOPath.Literal.upper_branch
#print axioms LogicUnity.CrossRepo.BOPath.Literal.branch_exact
#print axioms LogicUnity.CrossRepo.BOPath.Literal.root_bounds
