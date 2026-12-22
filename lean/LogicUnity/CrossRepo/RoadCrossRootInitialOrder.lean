import LogicUnity.CrossRepo.RoadCrossRootSmallCode

/-!
# Comparison with an initial row retained

Two linked blocks below a common block are linearly ordered by
in-place descent. Even when multiplying the smaller rank by omega
reaches the larger rank, the initial row over the smaller one is
available below the larger block if it is available below the common one.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}

theorem linear_reaches (acc : Acc (StepR rawStep) P) :
    ∀ ⦃A C⦄, Root P → Reaches P A → Reaches P C → Reaches A C ∨ Reaches C A := by
  induction acc with
  | intro N _ ih =>
    intro A C h a c
    rcases reach_cases c with rfl|⟨Z,⟨j,ej⟩,rZ⟩
    · exact .inr a
    rcases reach_cases a with rfl|⟨Y,⟨i,ei⟩,rY⟩
    · exact .inl c
    rcases le_total i j with l|l
    · exact ih Z ⟨j,ej⟩ (h.child ej) ((step_join h ei ej l).trans rY) rZ
    exact ih Y ⟨i,ei⟩ (h.child ei) rY ((step_join h ej ei l).trans rZ)

theorem InPlace.reaches (d : InPlace U X) (h : Block U a) :
    Reaches (stem++U) (stem++X) := by
  obtain ⟨r,_⟩ := d.under (pivot:=0) unit h (by rw [lay_nil];exact h.root)
  rwa [lay_nil,lay_nil] at r

theorem InPlace.forget (d : InPlace U (initial X)) : InPlace U X :=
  d.trans (.pre (List.prefix_append ..) (.refl _))

theorem InPlace.linear (h : Block U a) (p : Block X x) (q : Block Y y)
    (d : InPlace U X) (e : InPlace U Y) : InPlace X Y ∨ InPlace Y X := by
  rcases linear_reaches (raw_calls_accessible h.rank) h.root (d.reaches h) (e.reaches h)
      with l|l
  · exact .inl (inplace_complete _ (raw_calls_accessible p.rank) p (.refl _) q.linked l)
  exact .inr (inplace_complete _ (raw_calls_accessible q.rank) q (.refl _) p.linked l)

theorem initial_below (h : Block U a) (p : Block X x) (q : Block Y y)
    (d : InPlace U X) (e : InPlace U (initial Y)) (l : y<x) : InPlace X (initial Y) := by
  rcases InPlace.linear h p q.first d e with t|t
  · exact t
  rcases reach_cases (t.reaches q.first) with w|⟨c,⟨i,s⟩,r⟩
  · rw [←List.append_cancel_left w];exact .refl _
  obtain ⟨z,k,u⟩ := reach_rank (initial_exit q.first s p.linked r) q.rank
  rw [hasRankRaw_unique u p.rank] at k
  exact False.elim (l.not_ge k)

theorem initial_unique (h : Block U a) (p : Block X x) (q : Block Y x)
    (d : InPlace U (initial X)) (e : InPlace U (initial Y)) : X = Y := by
  have force (X Y : Pat) (p : Block X x) (q : Block Y x) (t : InPlace (initial X) (initial Y)) :
      X = Y := by
    rcases reach_cases (t.reaches p.first) with w|⟨c,⟨i,s⟩,r⟩
    · have := congrArg List.dropLast (List.append_cancel_left w)
      simpa [initial] using this
    obtain ⟨z,k,u⟩ := reach_rank (initial_exit p.first s q.first.linked r) p.rank
    rw [hasRankRaw_unique u q.first.rank] at k
    exact False.elim ((lt_mul_of_one_lt_right p.positive one_lt_omega0).not_ge k)
  rcases InPlace.linear h p.first q.first d e with t|t
  · exact force _ _ p q t
  exact (force _ _ q p t).symm

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.linear_reaches
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.InPlace.reaches
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.InPlace.forget
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.InPlace.linear
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.initial_below
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.initial_unique
