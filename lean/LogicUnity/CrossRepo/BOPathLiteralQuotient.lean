import LogicUnity.CrossRepo.BOPathLiteralJoin

/-!
# The exponent counts whole omega blocks of rank

Each genuine branching consumes at least one block on every
outgoing edge. Finite runs of transient or successor calls cost
only finitely many extra labels.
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


noncomputable def cap (a : O) := (ω:O)^(a/ω+1)

theorem cap_limit (a : O) : IsSuccLimit (cap a) :=
  isSuccLimit_opow_left isSuccLimit_omega0 (lt_add_one _).bot_lt.ne'

theorem cap_mono : Monotone cap := by
  intro a b k
  have t := (mul_div_gc omega0_ne_zero).monotone_u k
  exact (isNormal_opow one_lt_omega0).monotone (add_le_add t le_rfl)

theorem whole (t : b+ω≤a) : b/ω+1≤a/ω := by
  rw [←mul_le_iff_le_div omega0_ne_zero,mul_add_one]
  exact (add_le_add (mul_div_le b ω) le_rfl).trans t

theorem split_at {q : ℕ → Pat} {v : ℕ → O} (e : ∀ i,rawStep P i=some (q i))
    (t : ∀ i,v i+ω≤a) (u : ∀ i,Fits (q i) (cap (v i))) :
    HasTop P ((ω:O)^(a/ω)) := by
  have p := (lt_add_one _).bot_lt.trans_le (whole (t 0))
  apply branching (isPrincipal_add_omega0_opow _) (isSuccLimit_opow_left isSuccLimit_omega0 p.ne') e
  exact fun i=>(u i).mono ((isNormal_opow one_lt_omega0).monotone (whole (t i)))

theorem fits (p : Root P) (r : HasRankRaw P a) : Fits P (cap a) := by
  induction r with
  | zero c => exact ⟨0,(cap_limit _).bot_lt,done c⟩
  | del c _ _ => exact (p.free.here c).elim
  | @succ P a c _ ih =>
    have e : rawStep P 0=some P.dropLast := by simp [rawStep,c]
    apply ((ih (p.child e)).mono (cap_mono (lt_add_one a).le)).only (cap_limit _)
    intro i
    simp [rawStep,c]
  | @trans P Q a c s _ ih =>
    have e : rawStep P 0=some Q := by simp [rawStep,c,s]
    apply (ih (p.child e)).only (cap_limit _)
    intro i
    simp [rawStep,c,s]
  | @lim P v q c e u ih =>
    have k (i : ℕ) : rawStep P i=some (q i) := by simpa [rawStep,c] using e i
    refine ⟨_,(isNormal_opow one_lt_omega0).strictMono (lt_add_one _),split_at (v:=v) k ?_ ?_⟩
    · intro i
      exact limit_gap p.valid p.stable p.free (.lim v q c e u) (u i) c (e i)
    exact fun i=>ih i (p.child (k i))

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.cap_limit
#print axioms LogicUnity.CrossRepo.BOPath.Literal.cap_mono
#print axioms LogicUnity.CrossRepo.BOPath.Literal.whole
#print axioms LogicUnity.CrossRepo.BOPath.Literal.split_at
#print axioms LogicUnity.CrossRepo.BOPath.Literal.fits
