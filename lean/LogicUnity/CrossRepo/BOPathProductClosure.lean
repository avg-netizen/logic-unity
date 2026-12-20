import LogicUnity.CrossRepo.BOPathProductCopy

/-!
# The copy of a linked segment remains linked

Refinement of the isolated-row argument in RawFrozenSuffixExpand.
Cutting after the first owner excludes the leaf itself.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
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

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


private theorem copied_high {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (ht : High t.1)
    {x y : Row} (rel : List.Forall₂ (fun a b=>apEntry t.1 t.2 a=some b) x y) (hx : High x) :
    High y := by
  induction rel with
  | nil => simp [High]
  | @cons x y xs ys xy rel ih =>
    have hi := sends_high u ht (hx _ (List.mem_cons_self ..)) xy
    have hh := ih (fun z mz=>hx _ (List.mem_cons_of_mem _ mz))
    intro z mz
    rcases List.mem_cons.mp mz with rfl|mz
    · exact hi
    · exact hh _ mz

private theorem remap_low_front {t : Row×ℕ} {i step : ℕ} (u : RowAt i t) (ht : High t.1)
    {x : Row} {r : Row×ℕ} (e : remap t ([0,1,2]++x,step)=some r) :
    ∃ y, List.Forall₂ (fun a b=>apEntry t.1 t.2 a=some b) x y ∧ r=([0,1,2]++y,step) := by
  unfold remap at e
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
  unfold ap at hz
  split at hz
  · contradiction
  have h0 := keep_low u ht (by decide : 0<3)
  have h1 := keep_low u ht (by decide : 1<3)
  have h2 := keep_low u ht (by decide : 2<3)
  change optMap _ (0::1::2::x)=some z at hz
  cases h : optMap (apEntry t.1 t.2) x with
  | none => simp [optMap,h0,h1,h2,h] at hz
  | some y =>
    have out : [0,1,2]++y=z := by simpa [optMap,h0,h1,h2,h] using hz
    exact ⟨y,optMap_rel _ h,by rw [out]⟩

theorem remap_form (u : RowAt i t) (ht : High t.1)
    (hs : Form s) (e : remap t s=some r) : Form r := by
  cases hs with
  | upper hh =>
    unfold remap at e
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
    exact .upper ⟨copied_high u ht (ap_rel hz) hh.1, (ap_rel hz).length_eq ▸ hh.2⟩
  | link len hh =>
    obtain ⟨y,rel,rfl⟩ := remap_low_front u ht e
    exact .link (rel.length_eq.symm.trans len) (copied_high u ht rel hh)

private theorem linked_of_map {t : Row×ℕ} {i : ℕ} (u : RowAt i t) (ht : High t.1)
    {X Y : Pat} (rel : List.Forall₂ (fun r s=>remap t r=some s) X Y)
    (src : Linked X) : Linked Y := by
  induction rel with
  | nil => intro r m; contradiction
  | cons run _ ih =>
    intro r hit
    rcases List.mem_cons.mp hit with rfl|here
    · exact remap_form u ht (src _ (List.mem_cons_self ..)) run
    · exact ih (fun p mp=>src p (List.mem_cons_of_mem _ mp)) r here

theorem copy_linked (v : Valid (stem++V++[t])) (hi : High t.1) (lo : 4≤cutLo t)
    (s : Linked V) (e : body V t=some W) : Linked W := by
  have incl : ∀ r∈spanRows (stem++V) t,r∈V := by
    unfold spanRows
    rw [List.drop_append,List.drop_of_length_le (by rw [stem_len];omega),List.nil_append]
    exact fun r hit=>List.mem_of_mem_drop (List.mem_of_mem_take hit)
  exact linked_of_map (rowAt_last v) hi (optMap_rel (remap t) e) (fun r m=>s _ (incl r m))


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.remap_form
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.copy_linked
