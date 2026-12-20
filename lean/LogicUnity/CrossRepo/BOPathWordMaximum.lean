import LogicUnity.CrossRepo.BOPathWordRaise

/-!
# The largest rank of a legal word of each length

A word of n entries has rank at most the nth iterate of x ↦ ω^x
starting at zero. The word that always points to the preceding slot
attains the bound.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Words
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}
open RawPointerWords RawNodeProjection RawPointerAccessible
variable {s t u v w : Word}
variable {d p : ℕ}


noncomputable def cap (n : ℕ) : O := (fun x : O => ω^x)^[n] 0

theorem cap_zero : cap 0=0 := rfl

theorem cap_succ (n : ℕ) : cap (n+1)=ω^cap n := Function.iterate_succ_apply' _ _ _

theorem cap_lt (n : ℕ) : cap n < ε₀ := iterate_omega0_opow_lt_epsilon_zero n

theorem bound (h : Allowed w) (r : HasRankRaw (encode w) a) : a ≤ cap w.length := by
  generalize e : w.length=n
  induction n generalizing w a with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp e
    exact (hasRankRaw_unique r (show HasRankRaw (encode []) 0 from .zero rfl)).le
  | succ n ih =>
    cases w with
    | nil => simp at e
    | cons p w =>
      obtain rfl := head_zero h
      have ok := drop_allowed h
      obtain ⟨b,t⟩ := pure_ranked _ (encode_valid_iff.mpr ok) (encode_pure ok)
      have k := ih ok t (by rw [lower_len];simpa using e)
      rw [cap_succ]
      exact (reduce h r t).1.trans (opow_le_opow_right omega0_pos k)

def chain : ℕ → Word
  | 0 => []
  | n+1 => 0 :: rise 4 (chain n)

@[simp] theorem chain_len (n : ℕ) : (chain n).length=n := by
  induction n <;> simp [chain, *]

theorem chain_max (n : ℕ) : Allowed (chain n) ∧ HasRankRaw (encode (chain n)) (cap n) := by
  induction n with
  | zero => exact ⟨by simp [Allowed,chain],.zero rfl⟩
  | succ n ih =>
    have e := action leaf_solid ih.1 ih.2
    rw [one_mul] at e
    rw [chain,cap_succ]
    exact ⟨encode_valid_iff.mp e.ok,e.rank⟩

theorem maximum (n : ℕ) :
    IsGreatest {a : O | ∃ w, Allowed w ∧ w.length=n ∧ HasRankRaw (encode w) a} (cap n) := by
  refine ⟨⟨chain n,(chain_max n).1,chain_len n,(chain_max n).2⟩,?_⟩
  rintro a ⟨w,h,rfl,r⟩
  exact bound h r


end LogicUnity.CrossRepo.BOPath.Above.Words

#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.cap_succ
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.cap_lt
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.bound
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.chain_max
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.maximum
