import LogicUnity.CrossRepo.RankWidthArrowFive

/-!
# The width-five lower bound needs ranks only along one linear sequence

No global existence or display assumption occurs in the dichotomy.
-/

namespace LogicUnity.CrossRepo.RankWidth
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

open Order (IsNormal)
open RankLinked

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RawStablePrefixAccess
variable {f : ℕ → O}
open RawCompletionPrefix RawPersistentPrefix
open RawNormalizationReduction RawCompletionConfluence RawStableSweep
variable {A B C : Pat}
variable {w : O}
variable {S : ℕ → ℕ → Pat} {g : O}
variable {L B₁ : ℕ → ℕ → Pat}

theorem iter_value (k : ℕ) : Product.iter ε₀ (k+1)=value k := by
  induction k with
  | zero => exact opow_one _
  | succ k ih => rw [iter_next,ih];rfl

def RankedTower := ∀ k, RawMacroLeaves.Ranked (towerTape k)

theorem tower_next {k : ℕ} : towerTape k <+: towerTape (k+1) := by
  have pre (U : Pat) {A B : Pat} (e : A <+: B) : U++A <+: U++B := by
    obtain ⟨V,rfl⟩ := e
    exact ⟨V,List.append_assoc ..⟩
  have t (k : ℕ) (p j : ℕ) : tower k p j <+: tower (k+1) p j := by
    induction k generalizing p j with
    | zero => exact List.prefix_append ..
    | succ k ih =>
      exact pre (start p j) (ih j (j+(start p j).length))
  exact pre stem (pre [nodeRow 0 4] (t k 4 5))

theorem tower_mono (h : k≤n) : towerTape k <+: towerTape n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans tower_next

theorem tower_down (h : k≤n) (r : RawMacroLeaves.Ranked (towerTape n)) :
    RawMacroLeaves.Ranked (towerTape k) := by
  obtain ⟨a,w⟩ := r
  have v := tower_small n
  have p : AtRank (towerTape n) a := ⟨v.valid,v.stable,w⟩
  obtain ⟨_,q,_⟩ := p.lower (tower_mono h) (by rw [tower_size];omega)
  exact ⟨_,q.rank⟩

theorem tower_bound (r : RankedTower) : (ε_ (1:O)) ≤ narrowSup 5 := by
  have a (k : ℕ) : value k ≤ narrowSup 5 := by
    have s := tower_small k
    obtain ⟨y,h⟩ := r k
    have b : y ≤ narrowSup 5 := le_csSup ⟨_,narrow_upper 5⟩ ⟨_,s.valid,s.stable,s.width,h⟩
    exact (le_add_self.trans (tower_lower k h)).trans b
  rw [show (1:O)=0+1 by simp,←end_epsilon,←end_eq]
  apply Ordinal.iSup_le
  rintro (_|k)
  · exact (one_lt_omega0.trans (omega0_lt_epsilon 0)).le.trans (a 0)
  rw [iter_value]
  exact a k

theorem five_bound (r : RankedFive) : (ε_ (1:O)) ≤ narrowSup 5 :=
  tower_bound (fun k=>r (tower_small k))

theorem available_bound (r : BOPath.Interval.Bare.Available) : (ε_ (1:O)) ≤ narrowSup 5 :=
  five_bound (five_of_linked ((available_linked r).at 6))

theorem five_dichotomy :
    (ε_ (1:O)) ≤ narrowSup 5 ∨
      ∃ k, ∀ n≥k, Small (towerTape n) ∧ ¬RawMacroLeaves.Ranked (towerTape n) := by
  by_cases r : RankedTower
  · exact Or.inl (tower_bound r)
  unfold RankedTower at r
  obtain ⟨k,t⟩ := not_forall.mp r
  exact Or.inr ⟨k,fun _ h=>⟨tower_small _,fun q=>t (tower_down h q)⟩⟩

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.iter_value
#print axioms LogicUnity.CrossRepo.RankWidth.tower_next
#print axioms LogicUnity.CrossRepo.RankWidth.tower_mono
#print axioms LogicUnity.CrossRepo.RankWidth.tower_down
#print axioms LogicUnity.CrossRepo.RankWidth.tower_bound
#print axioms LogicUnity.CrossRepo.RankWidth.five_bound
#print axioms LogicUnity.CrossRepo.RankWidth.available_bound
#print axioms LogicUnity.CrossRepo.RankWidth.five_dichotomy
