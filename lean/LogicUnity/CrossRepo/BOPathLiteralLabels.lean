import LogicUnity.CrossRepo.BOPathLive
import LogicUnity.CrossRepo.RankLowerBounds

/-!
# Bounding the literal call order by labels on live paths

The empty path is the largest element. Label it by a and all other
live paths by smaller ordinals, preserving the full order on paths.
The bound on the literal order type is then a+1.
-/

namespace LogicUnity.CrossRepo.BOPath.Literal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RankLowerBounds (LitLT litLT_isWellOrder rank_lt_literal_type)
open Order (IsSuccLimit)
variable {c d : O} {f g : List ℕ → O}


abbrev Uses (P : Pat) (xs : List ℕ) := Live rawStep P xs

structure Labels (P : Pat) (a : O) (f : List ℕ → O) : Prop where
  top : f []=a
  mono : ∀ ⦃xs ys⦄, Uses P xs → Uses P ys → KB xs ys → f xs < f ys

def HasTop (P : Pat) (a : O) := ∃ f, Labels P a f
def Fits (P : Pat) (b : O) := ∃ a<b, HasTop P a

theorem Labels.le (t : Labels P a f) (h : Uses P xs) : f xs≤a := by
  cases xs with
  | nil => exact t.top.le
  | cons i xs => exact (t.mono h (show Uses P [] from rfl) (.beforeRoot i xs)).le.trans_eq t.top

theorem Labels.bounds (t : Labels P a f) [IsWellOrder _ (LitLT P)] :
    Ordinal.type (LitLT P)≤a+1 := by
  let u (x : {s // Uses P s}) : Set.Iio (a+1) := ⟨_,(t.le x.2).trans_lt (lt_add_one _)⟩
  let e : LitLT P ↪r ((· < ·) : Set.Iio (a+1) → _ → Prop) :=
    RelEmbedding.ofMonotone u (by intro i j k;exact t.mono i.2 j.2 k)
  exact (e.trans Ordinal.ToType.mk.toRelIsoLT.toRelEmbedding).ordinal_type_le.trans_eq
    (Ordinal.type_toType _)

theorem HasTop.bounds (t : HasTop P a) [IsWellOrder _ (LitLT P)] :
    Ordinal.type (LitLT P)≤a+1 :=
  t.choose_spec.bounds

theorem Fits.mono (t : Fits P a) (l : a≤b) : Fits P b := by
  obtain ⟨x,k,u⟩ := t
  exact ⟨x,k.trans_le l,u⟩

theorem done (z : Raw.case P=.zero) : HasTop P 0 := by
  refine ⟨fun _=>0,rfl,?_⟩
  intro xs ys h _ r
  cases r <;> simp [Uses,Live,walk,rawStep,z] at h

theorem unique_step (e : ∀ i, rawStep P i=if i=0 then some Q else none)
    (v : HasTop Q a) : HasTop P (a+1) := by
  obtain ⟨f,t⟩ := v
  let w : List ℕ → O := fun xs=>match xs with
    | [] => a+1
    | _::us => f us
  have k {i : ℕ} {xs : List ℕ} (h : Uses P (i::xs)) : i=0 ∧ Uses Q xs := by
    by_cases l : i=0
    · exact ⟨l,(live_cons ((e i).trans (if_pos l))).mp h⟩
    simp [Uses,Live,walk,e,l] at h
  refine ⟨w,rfl,?_⟩
  intro xs ys h j r
  cases r with
  | beforeRoot => exact (t.le (k h).2).trans_lt (lt_add_one _)
  | earlier b => exact (b.ne ((k h).1.trans (k j).1.symm)).elim
  | same b => exact t.mono (k h).2 (k j).2 b

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.Labels.le
#print axioms LogicUnity.CrossRepo.BOPath.Literal.Labels.bounds
#print axioms LogicUnity.CrossRepo.BOPath.Literal.HasTop.bounds
#print axioms LogicUnity.CrossRepo.BOPath.Literal.Fits.mono
#print axioms LogicUnity.CrossRepo.BOPath.Literal.done
#print axioms LogicUnity.CrossRepo.BOPath.Literal.unique_step
