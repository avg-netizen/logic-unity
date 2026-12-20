import LogicUnity.CrossRepo.BOPathProjectionUniform

namespace LogicUnity.CrossRepo.StableCeiling

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open RawNumericLeaves RawStablePrefixAccess RawPersistentPrefix
open RawCompletionConfluence RawNormalizationReduction
open BOPath.Projection
open JointPinsFullDemandReduction (allRankSup)
open scoped Ordinal
open Relation
private abbrev O := Ordinal.{0}

variable {P Q R U V D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {w : ℕ → Pat} {f : ℕ → O}

/-!
# A fixed prefix below a first M output

Before M, a call keeps every row except possibly the last one.
A path starting above a prescribed prefix must therefore either
visit the prefix, or retain it until M. In the latter case the
output begins with the *completed* prefix.
-/

theorem proper_prefix_drop (p : U <+: P) (l : U.length < P.length) : U <+: P.dropLast := by
  have q : U.length ≤ P.dropLast.length := by rw [List.length_dropLast]; omega
  exact List.prefix_iff_eq_take.mpr
    ((List.prefix_iff_eq_take.mp p).trans (prefix_take (List.dropLast_prefix P) q).symm)

theorem before_keeps (h : BeforeM Q P) : P.dropLast <+: Q := by
  obtain ⟨⟨m,e⟩,ne⟩ := h
  cases c : Raw.case P with
  | M => contradiction
  | zero => simp [rawStep,c] at e
  | del | successor =>
    rw [← (show m = 0 ∧ P.dropLast = Q by simpa [rawStep,c] using e).2]
  | limit =>
    exact expansion_preserves (show E P (m+1) = some Q by simpa [rawStep,c] using e)

theorem before_prefix (p : U <+: P) (h : ReflTransGen BeforeM R P) :
    Reaches U R ∨ U <+: R.dropLast := by
  induction h with
  | refl =>
    rcases p.length_le.eq_or_lt with e|l
    · exact Or.inl ((p.eq_of_length e).symm ▸ Reaches.refl _)
    · exact Or.inr (proper_prefix_drop p l)
  | tail h g ih =>
    rcases p.length_le.eq_or_lt with e|l
    · rw [p.eq_of_length e]
      exact Or.inl ((Reaches.call g.1).trans (h.mono fun _ _ t => t.1))
    · exact ih ((proper_prefix_drop p l).trans (before_keeps g))

theorem high_preserves (v : Valid P) (u : Valid U) (p : U <+: P) (r : HasRankRaw U x)
    (s : ReflTransGen BeforeM R P) (c : Raw.case R = .M) (h : M R = some Q)
    (t : HasRankRaw Q y) (l : x < y) : U <+: R.dropLast ∧ canonical U <+: Q := by
  have d := valid_path v (show Reaches P R from s.mono fun _ _ g => g.1)
  rcases before_prefix p s with k|k
  · obtain ⟨a,e,g⟩ := rank_below_reaches r k
    exact (l.not_ge ((hasRankRaw_unique (.trans c h t) g).trans_le e)).elim
  refine ⟨k,?_⟩
  unfold M at h
  obtain ⟨B,cp,rfl⟩ := Option.map_eq_some_iff.mp h
  exact canonical_prefix (copied_valid d cp) u (k.trans (copied_preserves cp))

theorem high_reaches (v : Valid P) (u : Valid U) (p : U <+: P) (r : HasRankRaw U x)
    (s : FirstMExit P Q) (t : HasRankRaw Q y) (l : x < y) :
    Reaches Q (canonical U) := by
  have d := valid_path v (literal_exit s)
  have a := exit_stable v s
  obtain ⟨R,g,c,h⟩ := s
  have e := (high_preserves v u p r g c h t l).2
  rw [List.prefix_iff_eq_take.mp e]
  exact complete_prefix_reached d a ⟨_,t⟩ (canonical_valid u).base_len e.length_le

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.before_prefix
#print axioms LogicUnity.CrossRepo.StableCeiling.high_preserves
#print axioms LogicUnity.CrossRepo.StableCeiling.high_reaches

