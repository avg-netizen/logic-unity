import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaAny
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaReach
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion RawRankCutCertificates
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem canon_fixed {P : Pat} (s : Stable P) : canonical P=P := (stable_fixed s (canonical_path P)).symm
theorem canon_idem {P : Pat} (v : Valid P) : canonical (canonical P)=canonical P :=
  canon_fixed (canonical_stable v)
theorem canon_valid {P : Pat} (v : Valid P) : Valid (canonical P) := completes_valid (canonical_path P) v

/-- Exact finite shadow evaluation with full-completion resets.
Native successors AND limits reset/peel; successful true M cases
take their complete child. A failed cut>=2 copy becomes a literal
deletion in the shadow and is charged zero. No source stability
is assumed. The host rank that matters is its completed rank. -/
inductive FlatAny : Pat→ℕ→Prop
  | root : FlatAny base 0
  | node {P : Pat} {p k : ℕ} : FlatAny (canonical P) k →
      Valid P → Valid (P++[nodeRow p (P.length+1)]) →
      FlatAny (P++[nodeRow p (P.length+1)]) (k+1)
  | move {P Q : Pat} {r : Row×ℕ} {k : ℕ} : FlatAny Q k →
      Valid P → Valid (P++[r]) → 2≤cutLo r → Raw.case (P++[r])=.M →
      M (P++[r])=some Q → FlatAny (P++[r]) k
  | del {P : Pat} {r : Row×ℕ} {k : ℕ} : FlatAny P k →
      Valid P → Valid (P++[r]) → 2≤cutLo r →
      copied (P++[r])=none → FlatAny (P++[r]) k

theorem FlatAny.valid {P : Pat} {k : ℕ} (f : FlatAny P k) : Valid P := by
  cases f with
  | root => exact valid_iff_syntax.mpr (by decide)
  | node _ _ v => exact v
  | move _ _ v _ _ _ => exact v
  | del _ _ v _ _ => exact v

theorem Flat.toAny {P : Pat} {k : ℕ} (f : Flat P k) : FlatAny P k := by
  induction f with
  | root => exact .root
  | @node P p k fp v s ih => exact .node ((canon_fixed fp.stable).symm ▸ ih) fp.valid v
  | @move P Q r k fq vp v s lo m c ih => exact .move ih vp v lo m (M_of_stable_copy c fq.stable)

theorem shadow_del {H P : Pat} {r : Row×ℕ} (h : Valid H) (vp : Valid P)
    (v : Valid (P++[r])) (lo : 2≤cutLo r) (c : copied (P++[r])=none) :
    Raw.case (shadow H (P++[r]))=.del := by
  have vs := shadow_valid h v
  have len := shadow_len (H:=H) v
  have a := h.base_len
  have b := vp.base_len
  rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton] at len;unfold off at len;omega),
    shadow_copied h vp v lo,c]
  rfl

theorem M_gives_copy {P Q : Pat} (r : M P=some Q) : ∃ X,copied P=some X := by
  change (copied P).map canonical=some Q at r
  obtain ⟨X,e,_⟩ := Option.map_eq_some_iff.mp r
  exact ⟨X,e⟩

theorem shadow_rank_any {P : Pat} {k : ℕ} (f : FlatAny P k)
    {H : Pat} {x : O} (h : Valid H) (hr : HasRankRaw (canonical H) x) :
    HasRankRaw (shadow H P) (x+((k+3:ℕ):O)) := by
  induction f generalizing H with
  | root =>
    obtain ⟨m,c⟩ := base_shadow_M_any h
    have hv := canon_valid h
    have b := leaf_rank (leaf_valid (leaf_valid hv)) (leaf_rank (leaf_valid hv) (leaf_rank hv hr))
    rw [show x+((0+3:ℕ):O)=x+1+1+1 by rw [show (0+3:ℕ)=3 by decide,show ((3:ℕ):O)=1+1+1 by norm_num,←add_assoc,←add_assoc]]
    exact .trans m c b
  | @node P p k fp vp v ih =>
    obtain ⟨m,c⟩ := shadow_node_M_any h vp v
    have hh := canon_valid h
    have b := leaf_rank (shadow_valid hh fp.valid)
      (ih hh ((canon_idem h).symm ▸ hr))
    rw [show x+((k+1+3:ℕ):O)=x+((k+3:ℕ):O)+1 by rw [show k+1+3=k+3+1 by omega,Nat.cast_succ,add_assoc]]
    exact .trans m c b
  | @move P Q r k fq vp v lo m c ih =>
    obtain ⟨X,e⟩ := M_gives_copy c
    have cs : copied (shadow H (P++[r]))=some (shadow H X) := by rw [shadow_copied h vp v lo,e];rfl
    have ms := shadow_is_M h vp v cs
    have step := shadow_M_any h vp v lo
    rw [c] at step
    exact .trans ms step (ih (canon_valid h) ((canon_idem h).symm ▸ hr))
  | @del P r k fp vp v lo c ih =>
    apply HasRankRaw.del (shadow_del h vp v lo c)
    rw [shadow_snoc vp,List.dropLast_concat]
    exact ih h hr

/-- The raw shadow reaches the host's completed tape independently of
any rank premise. Hence the calculation also reflects rank existence. -/
theorem shadow_reaches_any {P : Pat} {k : ℕ} (f : FlatAny P k)
    {H : Pat} (h : Valid H) : Reaches (shadow H P) (canonical H) := by
  induction f generalizing H with
  | root =>
    obtain ⟨cl,c⟩ := base_shadow_M_any h
    have hv := canon_valid h
    exact (M_reaches cl c).trans ((leaf_reaches (leaf_valid (leaf_valid hv))).trans
      ((leaf_reaches (leaf_valid hv)).trans (leaf_reaches hv)))
  | @node P p k fp vp v ih =>
    obtain ⟨cl,c⟩ := shadow_node_M_any h vp v
    have hv := canon_valid h
    have t := ih hv
    rw [canon_idem h] at t
    exact (M_reaches cl c).trans ((leaf_reaches (shadow_valid hv fp.valid)).trans t)
  | @move P Q r k fq vp v lo m c ih =>
    obtain ⟨X,e⟩ := M_gives_copy c
    have cs : copied (shadow H (P++[r]))=some (shadow H X) := by rw [shadow_copied h vp v lo,e];rfl
    have ms := shadow_is_M h vp v cs
    have step := shadow_M_any h vp v lo
    rw [c] at step
    have t := ih (canon_valid h)
    rw [canon_idem h] at t
    exact (M_reaches ms step).trans t
  | @del P r k fp vp v lo c ih =>
    have cl := shadow_del h vp v lo c
    exact (Reaches.call ⟨0,by rw [rawStep,cl,shadow_snoc vp,List.dropLast_concat];rfl⟩).trans (ih h)

theorem shadow_ranked_any_iff {P : Pat} {k : ℕ} (f : FlatAny P k) {H : Pat} (h : Valid H) :
    Ranked (shadow H P) ↔ Ranked (canonical H) :=
  ⟨fun r=>(shadow_reaches_any f h).ranked r,fun ⟨_,r⟩=>⟨_,shadow_rank_any f h r⟩⟩

theorem close_rank_any {H : Pat} {k : ℕ} (h : Valid H) (f : FlatAny (canonical H) k) {x : O}
    (r : HasRankRaw (canonical H) x) : HasRankRaw (close H) (x+((k+3:ℕ):O)) :=
  .trans (close_case h) (close_M_any h) (shadow_rank_any f (canon_valid h) ((canon_idem h).symm ▸ r))

theorem close_ranked_any_iff {H : Pat} {k : ℕ} (h : Valid H) (f : FlatAny (canonical H) k) :
    Ranked (close H) ↔ Ranked (canonical H) := by
  have path := shadow_reaches_any f (canon_valid h)
  rw [canon_idem h] at path
  exact ⟨fun r=>((M_reaches (close_case h) (close_M_any h)).trans path).ranked r,
    fun ⟨_,r⟩=>⟨_,close_rank_any h f r⟩⟩

#print axioms Flat.toAny
#print axioms shadow_rank_any
#print axioms shadow_ranked_any_iff
#print axioms close_rank_any
#print axioms close_ranked_any_iff
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
