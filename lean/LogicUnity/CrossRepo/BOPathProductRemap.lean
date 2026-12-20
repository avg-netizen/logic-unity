import LogicUnity.CrossRepo.BOPathProductStable

/-!
# Copying above a protected owner

Only the affine branch of the partial map needs the exact address
shift. Its inputs and outputs are above the old anchor.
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
variable {pivot : ℕ}
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

theorem entry_shift {t : Row×ℕ} {i : ℕ} (u : RowAt i t) (lo : 4 ≤ cutLo t) (d x : ℕ) :
    apEntry (t.1.map (jump pivot d)) t.2 (jump pivot d x)=(apEntry t.1 t.2 x).map (jump pivot d) := by
  let f := jump pivot d
  have up (x : ℕ) (hi : 4 ≤ x) : f x=x+d := raised _ _ hi
  have sz := u.step_fits
  have inc : StrictMono f := mono pivot d
  have bd := cuts u
  have mem : f x ∈ t.1.map f ↔ x∈t.1 := by simp [inc.injective.eq_iff]
  have head : (t.1.map f).headD 0=f (t.1.headD 0) := by
    rw [head_getD,head_getD,mapped _ _ (by omega)]
  unfold cutLo at lo
  unfold cutLo cutHi at bd
  change apEntry (t.1.map f) t.2 (f x)=(apEntry t.1 t.2 x).map f
  unfold apEntry
  rw [ending _ _ (by omega) (by omega),head,ending _ _ (by omega) sz,
    ending _ _ (by omega) (by omega)]
  simp only [inc.lt_iff_lt,mem,index_map _ inc.injective]
  split_ifs <;> try rfl
  · have l : t.1.idxOf x<t.1.length-(t.2+2) := by
      have e := List.idxOf_lt_length_of_mem (show x∈t.1 by assumption)
      have q : x<fromEnd t.1 (t.2+2) := by assumption
      rw [fromEnd,List.getD_eq_getElem _ _ (by omega)] at q
      by_contra! le
      rcases le.eq_or_lt with eq|lt
      · simp only [eq,List.getElem_idxOf] at q;omega
      have w := List.pairwise_iff_getElem.mp u.increasing _ _ (by omega) e lt
      rw [List.getElem_idxOf] at w
      omega
    rw [mapped _ _ (by omega)];rfl
  · rw [u.own,up i (by omega),up x (by omega),up _ lo,Option.map_some,up _ (by omega)]
    congr 1;omega

theorem map_options {α β α' β' : Type} (f : α→α') (g : β→β')
    (q : α→Option β) (p : α'→Option β')
    (xs : List α) (e : ∀ x∈xs,p (f x)=(q x).map g) :
    optMap p (xs.map f)=(optMap q xs).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := e x (List.mem_cons_self ..)
    have tail := ih (fun y my=>e y (List.mem_cons_of_mem _ my))
    simp only [List.map_cons,optMap,h,tail]
    cases q x <;> cases optMap q xs <;> rfl

theorem row_transport {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (lo : 4 ≤ cutLo t) (d : ℕ) (s : Row) :
    ap (s.map (jump pivot d)) (t.1.map (jump pivot d)) t.2=(ap s t.1 t.2).map (List.map (jump pivot d)) := by
  let f := jump pivot d
  have a : 4 ≤ fromEnd t.1 (t.2+2) := lo
  have b : 4 ≤ fromEnd (t.1.map f) (t.2+2) := by
    rw [fromEnd_map f t.1 (by omega) u.step_fits]
    change 4 ≤ jump pivot d _
    rw [raised _ _ (by omega)]
    omega
  have sz (l : Row) (pass : t.2+2 ≤ l.length) (lo : 4 ≤ fromEnd l (t.2+2)) :
      ¬(l.length<t.2+2 ∨ fromEnd l (t.2+2)=0) := by omega
  unfold ap
  rw [if_neg (sz _ (by simpa using u.step_fits) b),if_neg (sz _ u.step_fits a)]
  exact map_options f f _ _ s (fun x _=>entry_shift u lo d x)

theorem remap_shift {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (lo : 4 ≤ cutLo t) (d : ℕ)
    (s : Row×ℕ) :
    remap (mapRow (jump pivot d) t) (mapRow (jump pivot d) s)=(remap t s).map (mapRow (jump pivot d)) := by
  unfold remap
  rw [show (mapRow (jump pivot d) s).1=s.1.map (jump pivot d) from rfl,
    show (mapRow (jump pivot d) t).1=t.1.map (jump pivot d) from rfl,
    show (mapRow (jump pivot d) t).2=t.2 from rfl,row_transport u lo d]
  cases ap s.1 t.1 t.2 <;> rfl

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.entry_shift
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.row_transport
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.remap_shift

