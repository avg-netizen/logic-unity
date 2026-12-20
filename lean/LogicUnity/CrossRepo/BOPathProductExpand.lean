import LogicUnity.CrossRepo.BOPathProductMoves

/-!
# Every positive copy at a later link

The growing auxiliary row of RawFrozenSuffixExpand can be used
at any later address. All copies stay in the linked fragment.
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

private theorem valid_snoc {P : Pat} {t : Row×ℕ} (v : Valid P) (r : RowAt (P.length+1) t) :
    Valid (P++[t]) := by
  refine ⟨v.starts.trans (List.prefix_append ..),?_⟩
  intro i b
  by_cases low : i<P.length
  · simpa only [List.getElem_append_left low] using v.rows i low
  have eq : i=P.length := by simp only [List.length_append,List.length_singleton] at b;omega
  subst i
  simpa using r

private def growRow (a j : ℕ) : Row×ℕ := ([a,j,j+1],1)

private theorem grow_row_at {a j : ℕ} (lt : a<j) :
    RowAt j (growRow a j) := by
  refine ⟨?_,(show 3 ≤ 3 by decide),rfl,rfl,(show StepAllowed 3 1 by simp [StepAllowed])⟩
  simp [growRow,Increasing,List.pairwise_cons]
  omega

private theorem grow_row_high {a j : ℕ} (ha : 4 ≤ a) (lt : a<j) : High (growRow a j).1 := by
  intro x m
  simp only [growRow,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> omega

private theorem grow_row_shift {a j d : ℕ} (ha : 4 ≤ a) (lt : a<j) :
    mapRow (jump pivot d) (growRow a j)=growRow (a+d) (j+d) := by
  simp [growRow,mapRow,raised _ _ ha,raised _ _ (by omega : 4 ≤ j),
    raised _ _ (by omega : 4 ≤ j+1),Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem extend_at_cut {U D : Pat} {a : ℕ} (u : Valid (stem++U)) (v : Valid (stem++D))
    (ha : 4 ≤ a) (fit : a<(stem++D).length+1) :
    let d := U.length
    let t := growRow a ((stem++D).length+1)
    Estep a (stem++D)=(body D t).map (stem++D++·) ∧
      Estep (a+d) (lay pivot U D)=(body D t).map (fun W=>lay pivot U (D++W)) := by
  intro d t
  have rr := grow_row_at fit
  have vr := valid_snoc v (show RowAt ((stem++D).length+1) t from rr)
  have lo : 4 ≤ cutLo t := ha
  refine ⟨copy_stem vr lo,?_⟩
  have eq : (lay pivot U D).length+1=(stem++D).length+1+d := by
    simp only [lay,relabel,List.length_append,List.length_map,stem_len,d]
    omega
  unfold Estep
  change copied (lay pivot U D++[growRow (a+d) ((lay pivot U D).length+1)])=_
  rw [eq,←grow_row_shift (pivot:=pivot) (d:=d) ha fit]
  exact copy_lay u vr lo

/-- A common literal suffix computed by each E copy.
The constraints are inherited at every successful round, even
if the copied portion is not itself affine. -/
theorem iterate_at_cut {U D : Pat} {a : ℕ} (u : Valid (stem++U)) (v : Valid (stem++D))
    (iso : Linked D) (ha : 4 ≤ a) (fit : a<(stem++D).length+1) (m : ℕ) :
    ∃ out : Option Pat,
      Eiter a m (stem++D)=out.map (stem++·) ∧
      Eiter (a+(U.length)) m (lay pivot U D)=out.map (lay pivot U) ∧
      ∀ Y,out=some Y→Linked Y := by
  induction m generalizing D with
  | zero => exact ⟨some D,rfl,rfl,fun Y e=>Option.some.inj e ▸ iso⟩
  | succ m ih =>
    let t := growRow a ((stem++D).length+1)
    have e := extend_at_cut (pivot:=pivot) u v ha fit
    change Estep a (stem++D)=(body D t).map (stem++D++·) ∧
      Estep (a+(U.length)) (lay pivot U D)=(body D t).map (fun W=>lay pivot U (D++W)) at e
    simp only [Eiter,e.1,e.2]
    cases h : body D t with
    | none => exact ⟨none,rfl,rfl,by simp⟩
    | some W =>
      have vt := valid_snoc v (grow_row_at fit)
      have caseCopy : copied (stem++D++[t])=some (stem++(D++W)) := by
        rw [copy_stem vt (show 4 ≤ cutLo t from ha),h,Option.map_some,List.append_assoc]
      have valid := copied_valid vt caseCopy
      have hW := copy_linked vt (grow_row_high ha fit) (show 4 ≤ cutLo t from ha) iso h
      have k : a<(stem++(D++W)).length+1 := by simp only [List.length_append] at fit ⊢;omega
      simpa only [Option.map_some,Option.bind_some,List.append_assoc] using
        ih valid (Linked.cat.mpr ⟨iso,hW⟩) k

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.extend_at_cut
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.iterate_at_cut

