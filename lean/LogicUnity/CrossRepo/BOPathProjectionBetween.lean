import LogicUnity.CrossRepo.BOPathProjectionMark

/-!
# Restricting the address order to any selected set of nodes

A secondary ordinal that decreases on every omitted edge controls
both accessibility and the overhead of this restriction.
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

abbrev Nodes (l : Row → Bool) := {xs : Row // l xs=true}
variable {f : Nodes l → O} {μ : Row → Pat → O}

def Descending (f : Nodes l → O) : Prop :=
  ∀ u v, Branch l u v → f u < f v

noncomputable def remaining (f : Nodes l → O) (xs : Row) : O :=
  ⨆ t : {ys : Row // l (xs++ys)=true}, f ⟨xs++t.val,t.property⟩+1

structure Between (P : Pat) (l : Row → Bool) (x : O) (μ : Row → Pat → O) : Prop where
  small : ∀ ⦃xs Q⦄, walk rawStep P xs=some Q → μ xs Q < x
  falls : ∀ ⦃xs Q i R⦄, walk rawStep P xs=some Q → rawStep Q i=some R → l xs=false →
    μ (xs++[i]) R < μ xs Q

theorem remaining_le (h : ∀ u, f u < a) : remaining f xs≤a := by
  unfold remaining
  exact Ordinal.iSup_le fun _=>Order.add_one_le_of_lt (h _)

theorem remaining_mono (f : Nodes l → O) (xs : Row) (i : ℕ) :
    remaining f (xs++[i]) ≤ remaining f xs := by
  unfold remaining
  apply Ordinal.iSup_le
  rintro ⟨ys,h⟩
  have k : l (xs++i::ys)=true := by simpa using h
  refine le_trans ?_ (Ordinal.le_iSup _ (⟨i::ys,k⟩ : {t // l (xs++t)=true}))
  simp only [List.append_assoc,List.singleton_append]
  exact le_rfl

theorem remaining_lt (d : Descending f) (h : l xs=true) (i : ℕ) :
    remaining f (xs++[i]) < remaining f xs := by
  refine lt_of_le_of_lt (b:=f ⟨xs,h⟩) ?_ ?_
  · unfold remaining
    apply Ordinal.iSup_le
    rintro ⟨ys,k⟩
    apply Order.add_one_le_of_lt
    apply d
    change KB ((xs++[i])++ys) xs
    rw [List.append_assoc]
    exact extends_kb _ _ _
  · unfold remaining
    refine lt_of_lt_of_le ?_ (Ordinal.le_iSup _ (⟨[],by simpa⟩ : {t // l (xs++t)=true}))
    simp only [List.append_nil]
    exact lt_add_one _

theorem Between.step (z : Between P l x μ) (d : Descending f)
    (w : walk rawStep P xs=some Q) (e : rawStep Q i=some R) :
    x*remaining f (xs++[i])+μ (xs++[i]) R < x*remaining f xs+μ xs Q := by
  have g : walk rawStep P (xs++[i])=some R := by rw [walk_append,w];simp [walk,e]
  cases h : l xs with
  | false =>
    exact ((isNormal_add_right _).strictMono (z.falls w e h)).trans_le
      (add_le_add (mul_le_mul_right (remaining_mono f xs i) _) le_rfl)
  | true =>
    apply lt_of_lt_of_le ((isNormal_add_right _).strictMono (z.small g))
    rw [←mul_add_one]
    exact (mul_le_mul_right (Order.add_one_le_of_lt (remaining_lt d h i)) _).trans le_self_add

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.remaining_le
#print axioms LogicUnity.CrossRepo.BOPath.Projection.remaining_mono
#print axioms LogicUnity.CrossRepo.BOPath.Projection.remaining_lt
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Between.step
