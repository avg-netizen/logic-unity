import LogicUnity.CrossRepo.RankWidthArrowMove

/-!
# A single five-entry instruction works at every level

An extra successor row creates the root of a new instruction.
It does not disturb the previous action.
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

theorem project_cap (s : Template S) :
    Projects (cap S) (writeAt S (Product.advance tip)) := by
  intro p U y e l q
  rw [cap_eq,←List.append_assoc U,←List.append_assoc] at q
  have t := (q.prefix (by simp;omega)).choose_spec.1.stable
  have m : Mark U (S p (slot U)) := s.head e l
  have mark : Marked (stem++(U++S p (slot U))) (slot U) := ⟨_,_,rfl,rfl,m⟩
  obtain ⟨z,v,r⟩ := mark.output t q
  rw [result_eq m] at v
  rw [write_placement]
  exact ⟨z,v,r⟩

theorem Arrow.pin (u : Arrow n S g) (s : Template S) (pos : 1<g) :
    Arrow n (cap S) (g^(ε₀:O)) :=
  Arrow.pull s.cap (project_cap s) (u.write s pos epsilon_tape)

def nextRoot (_p j : ℕ) := [nodeRow 0 j]

theorem next_template : Template nextRoot := by
  refine ⟨fun _ _ _ _=>⟨_,rfl⟩,?_⟩
  intro p j a b c e k d
  simp [nextRoot,liftAt,mapRow,nodeRow,sh,show 0<c by omega,show 1<c by omega,
    show 2<c by omega,show ¬j<c by omega,show ¬j+1<c by omega,show j+1+d=j+d+1 by omega]

theorem Arrow.weaken (u : Arrow n S g) (s : Template S) (l : Template L) :
    Arrow n (chain S L) g := by
  apply Arrow.pull (s.chain l) _ u
  intro p U y e k x
  rw [chain,←List.append_assoc U,←List.append_assoc] at x
  exact x.prefix (by simp;omega)

theorem cap_next (S : ℕ → ℕ → Pat) : cap (chain S nextRoot) = chain S start := by
  funext p j
  simp [cap,chain,nextRoot,start,Nat.add_assoc]

theorem start_arrow (n : ℕ) : Arrow n start ε₀ := by
  cases n with
  | zero => exact start_scales
  | succ n =>
    intro S g s h u
    rw [←cap_next]
    exact (u.weaken s next_template).pin (s.chain next_template) h

def tower : ℕ → ℕ → ℕ → Pat
  | 0 => start
  | k+1 => chain start (tower k)

noncomputable def value : ℕ → O
  | 0 => ε₀
  | k+1 => (ε₀:O)^(value k)

theorem tower_template (k : ℕ) : Template (tower k) := by
  induction k with
  | zero => exact start_template
  | succ k ih => exact start_template.chain ih

theorem tower_arrow (k n : ℕ) : Arrow n (tower k) (value k) := by
  induction k generalizing n with
  | zero => exact start_arrow n
  | succ k ih =>
    exact ih (n+1) start_template (one_lt_omega0.trans (omega0_lt_epsilon 0)) (start_arrow n)

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.project_cap
#print axioms LogicUnity.CrossRepo.RankWidth.Arrow.pin
#print axioms LogicUnity.CrossRepo.RankWidth.next_template
#print axioms LogicUnity.CrossRepo.RankWidth.Arrow.weaken
#print axioms LogicUnity.CrossRepo.RankWidth.cap_next
#print axioms LogicUnity.CrossRepo.RankWidth.start_arrow
#print axioms LogicUnity.CrossRepo.RankWidth.tower_template
#print axioms LogicUnity.CrossRepo.RankWidth.tower_arrow
