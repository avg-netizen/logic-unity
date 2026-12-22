import LogicUnity.CrossRepo.RankWidthMultiply

/-!
# A single five-entry row multiplies the uniform weight by epsilon zero

The row keeps addresses two and three fixed and shifts the
marked successor after a displacement. The prefix
extractions therefore apply inside every repeated copy.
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

def pinRow (Q D : Pat) := pin (slot Q) (slot (Q++D))

theorem pin_lift (Q R D : Pat) (e : slot R = slot Q+d) :
    mapRow (sh (slot Q) d) (pinRow Q D) = pinRow R (liftAt (slot Q) d D) := by
  have p : 4≤slot Q := by rw [slot_eq];omega
  simp [pinRow,pin,mapRow,sh,show 2<slot Q by omega,show 3<slot Q by omega,
    slot_add,e,lift_len]
  split_ifs <;> omega

theorem Mark.transport (h : Mark Q D) (e : slot R = slot Q+d) :
    Mark R (liftAt (slot Q) d D) := by
  obtain ⟨Y,rfl⟩ := h
  have l : 4≤slot Q := by rw [slot_eq];omega
  refine ⟨liftAt (slot Q) d Y,?_⟩
  rw [e]
  simp [liftAt,mapRow,nodeRow,sh,show 0<slot Q by omega,
    show 1<slot Q by omega,show 2<slot Q by omega]
  omega

theorem Weight.transport (h : Weight Q D w) (e : slot R = slot Q+d) :
    Weight R (liftAt (slot Q) d D) w := by
  refine ⟨h.mark.transport e,?_⟩
  intro A k a y u p q
  rw [e,twice_shift] at q
  rw [e,Nat.add_assoc] at u
  exact h.pays u p q

theorem Weight.amplify (h : Weight Q D w) (p : AtRank (stem++Q) a)
    (t : AtRank (stem++(Q++D)++[pinRow Q D]) y) :
    a+w*ε₀ ≤ y := by
  have s := (t.prefix (by simp;omega)).choose_spec.1.stable
  have m : Marked (stem++(Q++D)) (slot Q) := ⟨_,_,rfl,rfl,h.mark⟩
  obtain ⟨x,u,l⟩ := m.output s t
  rw [result_eq h.mark] at u
  exact (multiplies epsilon_tape h p u).trans l

theorem Weight.pin (h : Weight Q D w) :
    Weight Q (D++[pinRow Q D]) (w*ε₀) := by
  constructor
  · obtain ⟨_,rfl⟩ := h.mark
    exact ⟨_,rfl⟩
  intro R d a y u p q
  rw [lift_append,show liftAt (slot Q) d [pinRow Q D]=
    [pinRow R (liftAt (slot Q) d D)] by
      simp only [liftAt,List.map_singleton];exact congrArg (fun x=>[x]) (pin_lift Q R D u),
    ←List.append_assoc R,←List.append_assoc] at q
  exact (h.transport u).amplify p q

theorem initial_weight (Q : Pat) : Weight Q [nodeRow 0 (slot Q)] 1 := by
  have m : Mark Q [nodeRow 0 (slot Q)] := ⟨[],rfl⟩
  refine ⟨m,?_⟩
  intro R d a y e p q
  exact Order.add_one_le_of_lt ((m.transport e).strict p q)

def pinned (Q : Pat) : ℕ → Pat
  | 0 => [nodeRow 0 (slot Q)]
  | k+1 => pinned Q k ++ [pinRow Q (pinned Q k)]

theorem pinned_weight (Q : Pat) (k : ℕ) :
    Weight Q (pinned Q k) ((ε₀:O)^(k:O)) := by
  induction k with
  | zero => rw [Nat.cast_zero,opow_zero];exact initial_weight Q
  | succ k ih => rw [Nat.cast_succ,opow_add_one];exact ih.pin

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.pin_lift
#print axioms LogicUnity.CrossRepo.RankWidth.Mark.transport
#print axioms LogicUnity.CrossRepo.RankWidth.Weight.transport
#print axioms LogicUnity.CrossRepo.RankWidth.Weight.amplify
#print axioms LogicUnity.CrossRepo.RankWidth.Weight.pin
#print axioms LogicUnity.CrossRepo.RankWidth.initial_weight
#print axioms LogicUnity.CrossRepo.RankWidth.pinned_weight
