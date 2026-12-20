import LogicUnity.CrossRepo.BOPathProjectionShortVisits

/-!
# Keep a pointer failure only above a running length threshold

After a retained failure the next threshold is any prescribed
function of the entire current address and tape, raised at least
to the length of that tape.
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

abbrev State := Row × Option Pat × ℕ

def keep (q : Option Pat) (n : ℕ) :=
  q.isSome && mark (q.getD []) && decide (n < (q.getD []).length)

def raiseAt (g : Row → Pat → ℕ) (s : State) :=
  if keep s.2.1 s.2.2 then max (s.2.1.getD []).length (g s.1 (s.2.1.getD [])) else s.2.2

def advance (g : Row → Pat → ℕ) (s : State) (i : ℕ) : State :=
  (s.1++[i],Primitive.onward s.2.1 i,raiseAt g s)

def position (g : Row → Pat → ℕ) (b₀ : ℕ) (P : Pat) (xs : Row) :=
  xs.foldl (advance g) ([],some P,b₀)

def threshold (g : Row → Pat → ℕ) (b₀ : ℕ) (P : Pat) (xs : Row) :=
  (position g b₀ P xs).2.2

def records (g : Row → Pat → ℕ) (b₀ : ℕ) (P : Pat) (xs : Row) :=
  keep (walk rawStep P xs) (threshold g b₀ P xs)

theorem pos_snoc (g : Row → Pat → ℕ) (b₀ : ℕ) (P : Pat) (xs : Row) (i : ℕ) :
    position g b₀ P (xs++[i])=advance g (position g b₀ P xs) i := by
  simp [position,List.foldl_append]

theorem pos_eq (g : Row → Pat → ℕ) (b₀ : ℕ) (P : Pat) (xs : Row) :
    position g b₀ P xs=(xs,walk rawStep P xs,threshold g b₀ P xs) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs i ih =>
    rw [pos_snoc,walk_append]
    apply Prod.ext
    · rw [ih]
      rfl
    apply Prod.ext
    · rw [ih]
      simp [advance,Primitive.onward,walk]
    · rw [threshold,pos_snoc]

theorem records_iff :
    records g b₀ P xs=true ↔ ∃ Q, walk rawStep P xs=some Q ∧ Failed Q ∧
      threshold g b₀ P xs<Q.length := by
  unfold records
  cases w : walk rawStep P xs <;> simp [keep,mark_iff]

theorem new_threshold (w : walk rawStep P xs=some Q) (i : ℕ) :
    threshold g b₀ P (xs++[i]) =
      if records g b₀ P xs then max Q.length (g xs Q) else threshold g b₀ P xs := by
  unfold threshold at *
  rw [pos_snoc,pos_eq g b₀ P xs]
  simp only [advance,raiseAt,records,w,Option.getD_some,threshold]


end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.pos_snoc
#print axioms LogicUnity.CrossRepo.BOPath.Projection.pos_eq
#print axioms LogicUnity.CrossRepo.BOPath.Projection.records_iff
#print axioms LogicUnity.CrossRepo.BOPath.Projection.new_threshold
