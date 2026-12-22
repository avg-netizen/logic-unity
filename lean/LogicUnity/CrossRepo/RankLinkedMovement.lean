import LogicUnity.CrossRepo.RankLinkedIteration

/-!
# The diagonal move law with deletions

The ordinal and literal operators are those of OpusRankWidthMove.
Only the successor needs a new placement calculation. Its last link is
the diagonal of the preceding moved operator.
-/

namespace LogicUnity.CrossRepo.RankLinked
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

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RoadRankA TailOp
open OpusRankWidthMove (itr itr_zero itr_pos itr_large mvRows mvOp mvRows_len mv_lift op_eq mv_node)
variable {Φ : TailOp} {γ : O}

theorem op_layer (S : Works Φ) (f : (O → O) → O → O) (T : ℕ → Pat) (U : Pat) :
    U ++ (mvOp Φ W f).op T (slot U) =
      layer (slot U+(T (slot U)).length-3) (U++Φ.op T (slot U)) W := by
  have e : (U++Φ.op T (slot U)).length = slot U+(T (slot U)).length+Φ.len-4 := by
    rw [List.length_append, TailOp.op, List.length_append, S.size, slot_eq]
    omega
  rw [op_eq, layer, e, mvRows, List.append_assoc]

theorem mv_segment (S : Works Φ) (J : Kernel T G) (f : (O → O) → O → O) :
    Segment ((mvOp Φ W f).op T) := by
  have L := (S.jumps J).toSegment
  refine ⟨?_,?_⟩
  · intro j h
    obtain ⟨R,e⟩ := L.head j h
    exact ⟨R++mvRows Φ W (j+(T j).length), by rw [op_eq, e]; rfl⟩
  · intro j h c hc cj d
    have len : (T (j+d)).length = (T j).length := by
      rw [← J.shift j h c hc cj d, lift_len]
    rw [op_eq, op_eq, lift_append, L.shift j h c hc cj d, mv_lift S.pos hc (by omega), len]
    congr 2; omega

theorem works_of_runs (S : Works Φ) (W : Pat) (ρ : O)
    (K : ∀ {T : ℕ → Pat} {G : O → O}, Kernel T G →
      Runs ((mvOp Φ W (itr Φ ρ)).op T) (itr Φ ρ G)) :
    Works (mvOp Φ W (itr Φ ρ)) where
  pos := by have := S.pos; simp only [mvOp]; omega
  size j q := by simp only [mvOp, List.length_append, S.size, mvRows_len]
  again j q d h l := by
    change liftAt q d (Φ.rows j q ++ mvRows Φ W q) = Φ.rows j (q+d) ++ mvRows Φ W (q+d)
    rw [lift_append, S.again j q d h l, mv_lift S.pos (by omega) le_rfl]
  jumps J := ⟨mv_segment S J _, itr_normal S J ρ, itr_eps S J ρ, K J⟩
  fixes J y := itr_base S J ρ y



def Movement (Φ : TailOp) (e : Placement) : Prop :=
  ∃ (T : ℕ → Pat) (G : O → O) (U : Pat) (z : O),
    Kernel T G ∧ Tape U z ∧ (ω:O)^z = z ∧ 0<U.length ∧
    e = ⟨slot U+(T (slot U)).length-3,U++Φ.op T (slot U),fun α=>nextOf (itr Φ α G) z⟩

theorem movement_iff (S : Works Φ) :
    Acts (Movement Φ) W α ↔ Works (mvOp Φ W (itr Φ α)) := by
  constructor
  · intro h
    apply works_of_runs S
    intro T G J U z B E l
    rw [op_layer S]
    exact h _ ⟨_,_,_,_,J,B,E,l,rfl⟩
  rintro h _ ⟨T,G,U,z,J,B,E,l,rfl⟩
  have k := (h.jumps J).step B E l
  rw [op_layer S] at k
  exact k

theorem Works.rules (S : Works Φ) : Rules (Movement Φ) := by
  constructor
  · rintro _ ⟨T,G,U,z,J,B,E,l,rfl⟩
    change Tape _ (nextOf (itr Φ 0 G) z)
    rw [itr_zero]
    exact (S.jumps J).step B E l
  · rintro _ ⟨T,G,U,z,J,B,E,l,rfl⟩ b
    exact next_sup S J b z
  intro D ρ _ ih
  rw [movement_iff S] at ih ⊢
  apply works_of_runs S
  intro T G J U z B E l
  have h := (ih.diag.jumps J).step B E l
  have g := slot_gt l
  have il : (stem++D).length+1 = 4+D.length := by simp; omega
  rw [itr_succ S J]
  have eq : (mvOp Φ (D++[nodeRow 3 ((stem++D).length+1)]) (itr Φ (ρ+1))).op T (slot U) =
      (mvOp Φ D (itr Φ ρ)).diag.op T (slot U) := by
    simp only [TailOp.op,TailOp.diag,mvOp,il]
    rw [mv_node S.pos (by omega),List.append_assoc (Φ.rows _ _)]
  rw [eq]
  exact h

theorem Works.move (S : Works Φ) (k : Tape W b) :
    ∃ ρ : O, b=(ω:O)^ρ ∧ Works (mvOp Φ W (itr Φ ρ)) := by
  obtain ⟨ρ,e,v⟩ := S.rules.evaluate k
  exact ⟨ρ,e,(movement_iff S).mp v⟩

theorem Works.move_eps (S : Works Φ) (k : Tape W b) (e : (ω:O)^b=b) :
    Works (mvOp Φ W (itr Φ b)) := by
  apply (movement_iff S).mp
  exact S.rules.run (show Tape W ((ω:O)^b) by rw [e];exact k)

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.op_layer
#print axioms LogicUnity.CrossRepo.RankLinked.mv_segment
#print axioms LogicUnity.CrossRepo.RankLinked.works_of_runs
#print axioms LogicUnity.CrossRepo.RankLinked.movement_iff
#print axioms LogicUnity.CrossRepo.RankLinked.Works.rules
#print axioms LogicUnity.CrossRepo.RankLinked.Works.move
#print axioms LogicUnity.CrossRepo.RankLinked.Works.move_eps
