import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketIter
import LogicUnity.CrossRepo.DotCrossRootInternalComposeReach
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootTransfinitePacket
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion RawRankCutCertificates RawPrefixRelativeRank RawStablePrefixAccess
open DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootLowCut DotCrossRootWideSeam DotCrossRootUnstableOmegaMoves
open DotCrossRootCrossingOmega DotCrossRootInternalCompose
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- Stable transfinite segment with either the established isolated
grammar or the genuinely broader semantic internal-call tree. -/
structure PrefixBody (A : Pat) : Prop where
  valid : Valid (base++A)
  stable : Stable (base++A)
  controlled : Isolated A ∨ InternalTree (base++A)

def prePacket (A D : Pat) (t : Row×ℕ) : Pat := A++Lift A.length (D++[t])

theorem inflate_assoc {H : Pat} (h : Valid H) (A B : Pat) :
    inflate H (A++Lift A.length B)=inflate (inflate H A) B := by
  have n := h.base_len
  have len : (inflate H A).length-2=(H.length-2)+A.length := by
    simp only [inflate,Lift,List.length_append,List.length_map]
    omega
  rw [show inflate H (A++Lift A.length B)=H++Lift (H.length-2) A++Lift (H.length-2) (Lift A.length B) by simp [inflate,Lift,List.append_assoc],
    lift_comp]
  unfold inflate at len ⊢
  rw [len]

theorem prePacket_base {A D : Pat} {t : Row×ℕ} :
    base++prePacket A D t=inflate (base++A) (D++[t]) := by
  have l : (base++A).length-2=A.length := by simp [base]
  simp [prePacket,inflate,base,List.append_assoc]

theorem prePacket_valid {A D : Pat} {t : Row×ℕ} (a : PrefixBody A) (p : CrossingPacket D t) :
    Valid (base++prePacket A D t) := by
  rw [prePacket_base]
  exact inflate_valid a.valid p.validBody

theorem prePacket_stable {A D : Pat} {t : Row×ℕ} (a : PrefixBody A) (p : CrossingPacket D t) :
    Stable (base++prePacket A D t) := by
  rw [prePacket_base]
  exact stable_after_copy p.validBody p.stableBody a.valid.starts a.stable

theorem canon_inflate_stable {H A : Pat} (h : Valid H) (v : Valid (base++A)) (s : Stable (base++A)) :
    canonical (inflate H A)=inflate (canonical H) A := by
  obtain ⟨E,e,f⟩ := canonical_inflate_any h v
  rw [canon_fixed s] at e
  rw [f,←List.append_cancel_left e]

/-- Exact decomposition of a ranked controlled segment over any
stable host, reflecting rank existence of both parts. This
unifies the older isolated and arbitrary-internal-tree sum laws. -/
theorem controlled_parts {H A : Pat} (h : Valid H) (s : Stable H) (a : PrefixBody A)
    {x : O} (r : HasRankRaw (inflate H A) x) :
    ∃ b α,HasRankRaw H b ∧ HasRankRaw (base++A) α ∧ x=b+α := by
  rcases a.controlled with iso|it
  · obtain ⟨α,ra⟩ := erase_ranked h s a.valid iso ⟨_,r⟩
    have rel := attach_suffix_rank h s ra rfl a.valid iso
    obtain ⟨b,_,rb⟩ := rank_below_reaches r (relative_reaches rel)
    exact ⟨b,α,rb,ra,hasRankRaw_unique r (rel.attach rb)⟩
  · obtain ⟨α,ra⟩ := erase_internal h a.valid it ⟨_,r⟩
    have reach := prefixFor_reached h a.valid it ⟨_,r⟩
    rw [prefixFor_stable s] at reach
    obtain ⟨b,_,rb⟩ := rank_below_reaches r reach
    have rr : HasRankRaw (prefixFor H A) b := by rwa [prefixFor_stable s]
    exact ⟨b,α,rb,ra,hasRankRaw_unique r (rank_context_internal ra rfl a.valid it h rr)⟩

/-- Every ranked transfinite packet consists of the completed host's
rank, the SAME native transfinite prefix rank, and a positive finite
gain which may depend on raw shape/history. No scalar law for
that finite gain is assumed. -/
theorem prePacket_rank_parts {H A D : Pat} {t : Row×ℕ} (h : Valid H) (a : PrefixBody A) (p : CrossingPacket D t)
    {x : O} (r : HasRankRaw (inflate H (prePacket A D t)) x) :
    ∃ (b α : O) (k : ℕ),HasRankRaw (canonical H) b ∧ HasRankRaw (base++A) α ∧
       1≤k ∧ x=b+α+(k:O) := by
  rw [prePacket,inflate_assoc h] at r
  obtain ⟨y,k,ry,pk,eq⟩ := packet_rank_finite (inflate_valid h a.valid) p r
  rw [canon_inflate_stable h a.valid a.stable] at ry
  obtain ⟨b,α,rb,ra,ey⟩ := controlled_parts (canon_valid h) (canonical_stable h) a ry
  exact ⟨b,α,k,rb,ra,pk,by rw [eq,ey]⟩

#print axioms controlled_parts
#print axioms prePacket_rank_parts
end LogicUnity.CrossRepo.DotCrossRootTransfinitePacket
