import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaNative
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- Shadow evaluation is not native evaluation: a native limit
is charged one, just as a native successor. A nonnative successful
copy is followed literally (including cuts crossing earlier replicas).
The first version requires every copied intermediate tape to be stable. -/
inductive Flat : Pat → ℕ → Prop
  | root : Flat base 0
  | node {P : Pat} {p k : ℕ} : Flat P k →
      Valid (P++[nodeRow p (P.length+1)]) → Stable (P++[nodeRow p (P.length+1)]) →
      Flat (P++[nodeRow p (P.length+1)]) (k+1)
  | move {P Q : Pat} {r : Row×ℕ} {k : ℕ} : Flat Q k →
      Valid P → Valid (P++[r]) → Stable (P++[r]) →
      2≤cutLo r → Raw.case (P++[r])=.M → copied (P++[r])=some Q →
      Flat (P++[r]) k

theorem Flat.valid {P : Pat} {k : ℕ} (f : Flat P k) : Valid P := by
  cases f with
  | root => exact valid_iff_syntax.mpr (by decide)
  | node _ v _ => exact v
  | move _ _ v _ _ _ _ => exact v

theorem Flat.stable {P : Pat} {k : ℕ} (f : Flat P k) : Stable P := by
  cases f with
  | root => exact stable_of_local (by decide)
  | node _ _ s => exact s
  | move _ _ _ s _ _ _ => exact s

theorem Flat.leaf {P : Pat} {k : ℕ} (f : Flat P k) : Flat (leaf P) (k+1) :=
  .node f (leaf_valid f.valid) (leaf_stable f.valid f.stable)

theorem flat_shadow {P : Pat} {k : ℕ} (f : Flat P k)
    {H : Pat} {n : ℕ} (g : Flat H n) : Flat (shadow H P) (n+k+3) := by
  induction f with
  | root =>
    have c := base_shadow_copy g.valid
    have m := (base_shadow_M g.valid g.stable).1
    have v := shadow_valid g.valid (valid_iff_syntax.mpr (by decide) : Valid base)
    have s := shadow_stable g.valid g.stable (valid_iff_syntax.mpr (by decide) : Valid base) (stable_of_local (by decide))
    rw [shadow_base_eq] at c m v s ⊢
    have t := g.leaf.leaf.leaf
    apply Flat.move t (g.leaf.leaf.valid) v s _ m c
    change 2≤off H+1
    have :=g.valid.base_len
    unfold off;omega
  | @node P p k fp v s ih =>
    have c := shadow_node_copy g.valid fp.valid v
    have m := (shadow_node_M g.valid g.stable fp.valid fp.stable v).1
    have vs := shadow_valid g.valid v
    have ss := shadow_stable g.valid g.stable v s
    rw [shadow_snoc fp.valid] at c m vs ss ⊢
    have jk : n+(k+1)+3=(n+k+3)+1 := by omega
    rw [jk]
    apply Flat.move ih.leaf (shadow_valid g.valid fp.valid) vs ss _ m c
    rw [tr_cutLo (rowAt_last v)]
    have := g.valid.base_len
    unfold off;omega
  | @move P Q r k fq vp v s lo m c ih =>
    have cs : copied (shadow H (P++[r]))=some (shadow H Q) := by rw [shadow_copied g.valid vp v lo,c];rfl
    have ms := shadow_is_M g.valid vp v cs
    have vs := shadow_valid g.valid v
    have ss := shadow_stable g.valid g.stable v s
    rw [shadow_snoc vp] at cs ms vs ss ⊢
    apply Flat.move ih (shadow_valid g.valid vp) vs ss _ ms cs
    rw [tr_cutLo (rowAt_last v)]
    omega

/-- A complete execution of the shadow of a flat-certified tape
adds its finite flat count plus exactly three to any ranked stable
host. No finite-rank assumption on the host. -/
theorem shadow_rank {P : Pat} {k : ℕ} (f : Flat P k)
    {H : Pat} {x : O} (h : Valid H) (sh : Stable H) (hr : HasRankRaw H x) :
    HasRankRaw (shadow H P) (x+((k+3:ℕ):O)) := by
  induction f with
  | root =>
    obtain ⟨m,c⟩ := base_shadow_M h sh
    have b := leaf_rank (leaf_valid (leaf_valid h)) (leaf_rank (leaf_valid h) (leaf_rank h hr))
    have e : x+((0+3:ℕ):O)=x+1+1+1 := by
      rw [show (0+3:ℕ)=3 by decide,show ((3:ℕ):O)=1+1+1 by norm_num,←add_assoc,←add_assoc]
    rw [e]
    exact .trans m c b
  | @node P p k fp v s ih =>
    obtain ⟨m,c⟩ := shadow_node_M h sh fp.valid fp.stable v
    have b := leaf_rank (shadow_valid h fp.valid) ih
    have e : x+((k+1+3:ℕ):O)=x+((k+3:ℕ):O)+1 := by
      rw [show k+1+3=k+3+1 by omega,Nat.cast_succ,add_assoc]
    rw [e]
    exact .trans m c b
  | @move P Q r k fq vp v s lo m c ih =>
    have cs : copied (shadow H (P++[r]))=some (shadow H Q) := by rw [shadow_copied h vp v lo,c];rfl
    exact .trans (shadow_is_M h vp v cs) (M_of_stable_copy cs (shadow_stable h sh fq.valid fq.stable)) ih

#print axioms flat_shadow
#print axioms shadow_rank
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
