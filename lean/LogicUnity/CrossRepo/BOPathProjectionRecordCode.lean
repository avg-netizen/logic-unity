import LogicUnity.CrossRepo.BOPathProjectionRecord

/-!
# A primitive recursive running threshold with explicit growth between selections
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
open Literal
open Primrec
open Notation (pathOf number path_number number_path)
open RankLowerBounds (LitLT litLT_isWellOrder)
variable {l : Row → Bool}
variable {f : Nodes l → O} {μ : Row → Pat → O}
variable {g : Row → Pat → ℕ} {b₀ : ℕ}

theorem keep_pr : Primrec₂ keep :=
  Primrec.and.comp (Primrec.and.comp (option_isSome.comp fst)
    (mark_pr.comp (option_getD.comp fst (const []))))
    (nat_lt.comp snd (list_length.comp (option_getD.comp fst (const [])))).decide

theorem raise_pr (u : Primrec₂ g) : Primrec (raiseAt g) := by
  have v := fst.comp (snd (α:=Row) (β:=Option Pat × ℕ))
  have w := snd.comp (snd (α:=Row) (β:=Option Pat × ℕ))
  have k := option_getD.comp v (const [])
  exact Primrec.ite (Primrec.eq.comp (keep_pr.comp v w) (const true))
    (nat_max.comp (list_length.comp k) (u.comp fst k)) w

theorem advance_pr (u : Primrec₂ g) : Primrec₂ (advance g) :=
  (list_append.comp (fst.comp fst) (Primitive.one snd)).pair
    ((Primitive.onward_pr.comp (fst.comp (snd.comp fst)) snd).pair ((raise_pr u).comp fst))

theorem records_pr (u : Primrec₂ g) (b₀ : ℕ) : Primrec₂ (records g b₀) := by
  have h : Primrec₂ (position g b₀) :=
    list_foldl snd ((const ([] : Row)).pair ((option_some.comp fst).pair (const b₀)))
      (Primrec.comp (advance_pr u) snd).to₂
  exact keep_pr.comp Primitive.walks (snd.comp (snd.comp h))

theorem snoc_le (g : Row → Pat → ℕ) (b₀ : ℕ) (P : Pat) (xs : Row) (i : ℕ) :
    threshold g b₀ P xs ≤ threshold g b₀ P (xs++[i]) := by
  change threshold g b₀ P xs ≤ (position g b₀ P (xs++[i])).2.2
  rw [pos_snoc,pos_eq g b₀ P xs]
  simp only [advance,raiseAt]
  split
  · rename_i t
    exact (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp t).2).le.trans (le_max_left ..)
  exact le_rfl

theorem prefix_le (g : Row → Pat → ℕ) (b₀ : ℕ) (P : Pat) (xs ys : Row) :
    threshold g b₀ P xs ≤ threshold g b₀ P (xs++ys) := by
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys i ih =>
    rw [←List.append_assoc]
    exact ih.trans (snoc_le ..)

theorem record_growth (u : records g b₀ P xs=true) (v : records g b₀ P (xs++i::ys)=true)
    (w : walk rawStep P xs=some Q) (t : walk rawStep P (xs++i::ys)=some R) :
    max Q.length (g xs Q)<R.length := by
  obtain ⟨D,e,_,k⟩ := records_iff.mp v
  have a := Option.some.inj (e.symm.trans t)
  subst D
  have l := prefix_le g b₀ P (xs++[i]) ys
  rw [new_threshold w i,if_pos u,List.append_assoc,List.singleton_append] at l
  exact l.trans_lt k

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.keep_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.raise_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.advance_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.records_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.prefix_le
#print axioms LogicUnity.CrossRepo.BOPath.Projection.record_growth
