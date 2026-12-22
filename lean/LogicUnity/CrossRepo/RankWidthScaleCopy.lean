import LogicUnity.CrossRepo.RankWidthScale

/-!
# Dyadic iteration of a scale

Copies move the instruction address and keep the earlier pointer fixed.
The first link raises the multiplier to the power omega.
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

theorem Template.copies (s : Template S) (u : Scales S g)
    (h : Weight Q D w) (k : ℕ) :
    Weight Q (D ++ RawTransientClosure.copies (slot (Q++D))
      (S (slot Q) (slot (Q++D))) k) (w*g^(k:O)) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies]
  | succ k ih =>
    let c := slot (Q++D)
    let m := (S (slot Q) c).length * k
    have g₁ := h.mark.gap
    have e := s.shift (slot_lo _) g₁ (slot_lo _) le_rfl m
    rw [sh,if_pos g₁] at e
    have t := u ih
    rw [←List.append_assoc Q,slot_add (Q++D),copies_len,←e] at t
    rw [Nat.cast_succ,opow_add_one,←mul_assoc]
    exact (List.append_assoc D _ _ ▸ t : Weight Q _ _)

theorem Raises.replicas (r : Raises S g V b) (s : Template S)
    (h : Weight Q D w) (x : AtRank (stem++Q) a) (k : ℕ)
    (z : AtRank (stem++series (Q++D) (S (slot Q) (slot (Q++D))) V k) y) :
    a+w*(g^b)^(k:O)≤y := by
  have t := (s.write V).copies (r.writes s) h k
  apply t.here x
  rw [←List.append_assoc Q,write_eq]
  exact z

theorem Raises.first_link (r : Raises S g V b) (s : Template S)
    (pos : 1<g) (nz : 0<b) : Raises S g (V++[nodeRow 3 (slot V)]) (b*ω) := by
  intro Q D w a y h x q
  let U := Q++D
  let B := S (slot Q) (slot U)
  have tag := (node_tags (pivot:=slot U-3) (U:=U++B) (D:=V)
    (p:=3) (i:=slot V) le_rfl (by rw [slot_eq];omega)).2
  obtain ⟨f,g,rfl,e,t⟩ := rank_lim tag q.rank
  have child (m : ℕ) : AtRank (stem++series U B V (2^(m+1))) (f m) := by
    have v : rawStep (raise U B (V++[nodeRow 3 (slot V)])) m=some (g m) := by
      simp only [raise,rawStep,tag]
      exact e m
    have eq := Option.some.inj (v.symm.trans (first_step (s.mark h.mark) q.valid m))
    rw [←eq]
    exact q.child v (t m)
  rw [opow_mul,←Above.dyadic (one_lt_opow.mpr ⟨pos,nz.ne'⟩) w,Ordinal.add_iSup]
  exact Ordinal.iSup_le fun m => (r.replicas s h x _ (child m)).trans (Ordinal.le_iSup f m)

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.Template.copies
#print axioms LogicUnity.CrossRepo.RankWidth.Raises.replicas
#print axioms LogicUnity.CrossRepo.RankWidth.Raises.first_link
