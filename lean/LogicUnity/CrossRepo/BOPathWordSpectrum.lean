import LogicUnity.CrossRepo.BOPathWordMaximum

/-!
# Exactly the ordinals below ε₀

Every valid pure tape lies below this cut, and every ordinal below
it occurs as the rank of a literal descendant of a finite chain.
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


theorem descendants (v : Valid P) (p : Pure P) (e : Reaches P Q) : Valid Q ∧ Pure Q := by
  induction e with
  | refl => exact ⟨v,p⟩
  | tail _ h ih =>
    have t := pure_closed v p h
    obtain ⟨m,r⟩ := h
    exact ih (raw_call_valid v r) t

theorem pure_bound (v : Valid P) (p : Pure P) (r : HasRankRaw P a) :
    a ≤ cap (P.length-2) := by
  have e := encode_decode v p
  have ok := encode_valid_iff.mp (e.symm ▸ v)
  simpa [decode] using bound ok (e.symm ▸ r)

theorem pure_maximum (n : ℕ) :
    IsGreatest {a : O | ∃ P, Valid P ∧ Pure P ∧ P.length=n+2 ∧ HasRankRaw P a} (cap n) := by
  have h := (chain_max n).1
  refine ⟨⟨_,encode_valid_iff.mpr h,encode_pure h,by rw [enc_len,chain_len],
    (chain_max n).2⟩,?_⟩
  rintro a ⟨P,v,p,e,r⟩
  simpa only [e,Nat.add_sub_cancel] using pure_bound v p r

theorem pure_spectrum :
    (∃ P, Valid P ∧ Pure P ∧ HasRankRaw P a) ↔ a < ε₀ := by
  constructor
  · rintro ⟨P,v,p,r⟩
    exact (pure_bound v p r).trans_lt (cap_lt _)
  intro l
  obtain ⟨n,k⟩ := lt_epsilon_zero.mp l
  have t := chain_max n
  obtain ⟨Q,e,r⟩ := realize_of_le_rank t.2 k.le
  have z := descendants (encode_valid_iff.mpr t.1) (encode_pure t.1) e
  exact ⟨_,z.1,z.2,r⟩

theorem word_spectrum :
    (∃ w, Allowed w ∧ HasRankRaw (encode w) a) ↔ a < ε₀ := by
  constructor
  · rintro ⟨w,h,r⟩
    exact (bound h r).trans_lt (cap_lt _)
  intro l
  obtain ⟨P,v,p,r⟩ := pure_spectrum.mpr l
  have e := encode_decode v p
  exact ⟨_,encode_valid_iff.mp (e.symm ▸ v),e.symm ▸ r⟩


end LogicUnity.CrossRepo.BOPath.Above.Words

#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.descendants
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.pure_bound
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.pure_maximum
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.pure_spectrum
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.word_spectrum
