import LogicUnity.CrossRepo.RawStablePrefixAccess
import LogicUnity.CrossRepo.RawRankBound

/-! Prefix monotonicity of the raw rank on complete valid patterns
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-STRICT-draft.md`).

A-R999's `NormalizedCoverings.prefix_mono` needs a class without transient members. Here
the transient case is allowed; the hypothesis is instead that the pattern is valid and
complete (`Stable`: every suitable row has empty completion in every extension).

* `prefix_rank_le`: if `Q` is valid, complete and has rank `β`, every prefix `P` of `Q`
  with at least the two base rows has a rank, and that rank is at most `β`.
  (Via `RawStablePrefixAccess.complete_prefix_reached`: such a prefix is reached from `Q`
  by literal raw calls; `RawRankBound.bound_on_path`: calls do not raise the rank.)
* `E_zero_rank_le`: in particular, for a valid complete ranked limit pattern `p`, the
  index-0 child `E(p,0) = p.dropLast`, which `HasRankRaw.lim` never ranks, has rank at
  most `rank p`. -/
namespace LogicUnity.CrossRepo.Gain2StrictPrefix

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawStablePrefixAccess RawRankBound RawMacroLeaves

/-- **Prefix monotonicity on complete valid patterns.** -/
theorem prefix_rank_le {Q P : Pat} (v : Valid Q) (st : Stable Q) {β : Ordinal.{0}}
    (hQ : HasRankRaw Q β) (pre : P <+: Q) (two : 2 ≤ P.length) :
    ∃ α ≤ β, HasRankRaw P α := by
  have path := complete_prefix_reached v st ⟨β, hQ⟩ two pre.length_le
  have e : Q.take P.length = P := by
    obtain ⟨t, rfl⟩ := pre
    simp
  rw [e] at path
  obtain ⟨α, hα, le⟩ := bound_on_path path ⟨β, hQ, le_rfl⟩
  exact ⟨α, le, hα⟩

/-- Ranks of two ranked prefixes of a complete valid pattern are ordered by length. -/
theorem prefix_rank_mono {Q P : Pat} (v : Valid Q) (st : Stable Q) (pre : P <+: Q)
    (two : 2 ≤ P.length) {α β : Ordinal.{0}} (hQ : HasRankRaw Q β) (hP : HasRankRaw P α) :
    α ≤ β := by
  obtain ⟨γ, le, hγ⟩ := prefix_rank_le v st hQ pre two
  exact (hasRankRaw_unique hP hγ) ▸ le

theorem E_zero {p : Pat} : E p 0 = (p.getLast?).map (fun _ => p.dropLast) := by
  unfold E
  split <;> simp_all [Eiter]

/-- **The index-0 child of a complete valid limit pattern does not raise the rank.** -/
theorem E_zero_rank_le {p q : Pat} (v : Valid p) (st : Stable p) (lim : case p = .limit)
    (e : E p 0 = some q) {β : Ordinal.{0}} (hp : HasRankRaw p β) :
    ∃ α ≤ β, HasRankRaw q α := by
  have size : 2 < p.length := case_nonzero_size v (by rw [lim]; decide)
  have hq : q = p.dropLast := by
    rw [E_zero] at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e
    rfl
  subst hq
  exact prefix_rank_le v st hp (List.dropLast_prefix p) (by rw [List.length_dropLast]; omega)

end LogicUnity.CrossRepo.Gain2StrictPrefix

#print axioms LogicUnity.CrossRepo.Gain2StrictPrefix.prefix_rank_le
#print axioms LogicUnity.CrossRepo.Gain2StrictPrefix.prefix_rank_mono
#print axioms LogicUnity.CrossRepo.Gain2StrictPrefix.E_zero_rank_le
