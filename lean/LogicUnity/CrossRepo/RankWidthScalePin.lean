import LogicUnity.CrossRepo.RankWidthScaleMove

/-!
# Compressing the exponential action

One pin pointing to the head of an instruction has the lower-bound action
of writing the linked epsilon tape there.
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

def cap (S : ℕ → ℕ → Pat) (p j : ℕ) :=
  S p j ++ [pin j (j+(S p j).length)]

theorem shift_pin (c p i d : ℕ) (h : 4≤c) (l : c ≤ i) :
    mapRow (sh c d) (pin p i) = pin (sh c d p) (i+d) := by
  simp [mapRow,pin,sh,show 2<c by omega,show 3<c by omega,show ¬ i < c by omega,
    show ¬ i+1 < c by omega]
  omega

theorem Template.cap (s : Template S) : Template (RankWidth.cap S) := by
  constructor
  · intro p j h l
    obtain ⟨_,u⟩ := s.head h l
    unfold RankWidth.cap
    rw [u]
    exact ⟨_,rfl⟩
  intro p j h l c e a d
  have eq := s.shift h l e a d
  unfold RankWidth.cap
  rw [lift_append,←eq,lift_len]
  congr 1
  simp only [liftAt,List.map_singleton,shift_pin _ _ _ _ e (by omega : c≤j+(S p j).length),
    sh,if_neg (by omega : ¬j<c)]
  congr 2
  omega

theorem cap_eq (S : ℕ → ℕ → Pat) (p : ℕ) (U : Pat) :
    cap S p (slot U) = S p (slot U) ++ [pinRow U (S p (slot U))] := by
  rw [cap,pinRow,slot_add]

theorem Scales.pin (u : Scales S g) (s : Template S) (pos : 1<g) :
    Scales (cap S) (g^(ε₀:O)) := by
  apply s.cap.scales
  intro Q D w a y h x q
  rw [cap_eq,←List.append_assoc (Q++D),←List.append_assoc] at q
  have t := (q.prefix (by simp;omega)).choose_spec.1.stable
  have m := s.mark h.mark
  have mark : Marked (stem++(Q++D++S (slot Q) (slot (Q++D)))) (slot (Q++D)) :=
    ⟨_,_,rfl,rfl,m⟩
  obtain ⟨z,v,l⟩ := mark.output t q
  rw [result_eq m] at v
  exact (raises s pos u epsilon_tape h x v).trans l

def start (p j : ℕ) := [nodeRow 0 j, pin p (j+1)]

theorem start_template : Template start := by
  refine ⟨fun _ _ _ _=>⟨_,rfl⟩,?_⟩
  intro p j h l c e a d
  simp only [start,liftAt,List.map_cons,List.map_nil,shift_pin _ _ _ _ e (by omega : c≤j+1)]
  simp [mapRow,nodeRow,sh,show 0<c by omega,show 1<c by omega,show 2<c by omega,
    show ¬j<c by omega,show ¬j+1<c by omega,show j+1+d=j+d+1 by omega]

theorem Weight.extend (h : Weight Q D w) (B : Pat) : Weight Q (D++B) w := by
  constructor
  · obtain ⟨_,rfl⟩ := h.mark
    exact ⟨_,rfl⟩
  intro R d a y e x z
  rw [lift_append,←List.append_assoc R,←List.append_assoc] at z
  obtain ⟨_,u,b⟩ := z.prefix (by simp;omega)
  exact (h.pays e x u).trans b

theorem start_scales : Scales start ε₀ := by
  intro Q D w h
  let B := [nodeRow 0 (slot (Q++D))]
  have t := (h.extend B).pin
  rw [pinRow,←List.append_assoc Q,slot_add (Q++D),List.append_assoc D] at t
  exact t

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.shift_pin
#print axioms LogicUnity.CrossRepo.RankWidth.Template.cap
#print axioms LogicUnity.CrossRepo.RankWidth.cap_eq
#print axioms LogicUnity.CrossRepo.RankWidth.Scales.pin
#print axioms LogicUnity.CrossRepo.RankWidth.start_template
#print axioms LogicUnity.CrossRepo.RankWidth.Weight.extend
#print axioms LogicUnity.CrossRepo.RankWidth.start_scales
