import LogicUnity.CrossRepo.RankWidthRepeat

/-!
# The gain at a link pointing to the marked successor

The first copy is retained as a prefix. The remaining copies already
give the full right multiple by omega in the limit.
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

theorem first_eq (h : Mark Q D) (V : Pat) :
    raise Q D (V++[nodeRow 3 (slot V)]) =
      (stem++Q++piece Q D V)++[nodeRow (slot Q) ((stem++Q++piece Q D V).length+1)] := by
  unfold raise
  rw [show slot V=(stem++V).length+1 by rfl,lay_node _ _ le_rfl (by simp),h.jump_eq]
  have e : (stem++V).length+1+(Q++D).length=(stem++Q++piece Q D V).length+1 := by
    simp only [piece,relabel,List.length_append,List.length_map]
    omega
  rw [e]
  exact congrArg (fun x=>x++[_]) piece_eq

theorem first_step (h : Mark Q D) (v : Valid (raise Q D (V++[nodeRow 3 (slot V)])))
    (m : ℕ) : rawStep (raise Q D (V++[nodeRow 3 (slot V)])) m =
      some (stem++series Q D V (2^(m+1))) := by
  rw [first_eq h] at v ⊢
  have a : 3 ≤ slot Q := by rw [slot_eq];omega
  have b : slot Q ≤ (stem++Q++piece Q D V).length := by
    rw [List.length_append,slot]
    have := h.piece_pos V
    omega
  rw [node_step v a b,show slot Q-1=(stem++Q).length by rw [slot];omega,
    List.take_left,List.drop_left,series,List.append_assoc]

theorem Adds.first_link (a : Adds V b) : Adds (V++[nodeRow 3 (slot V)]) (b*ω) := by
  intro Q D x y h p q
  have tag := (node_tags (pivot:=slot Q-3) (U:=Q++D) (D:=V)
    (p:=3) (i:=slot V) le_rfl (by rw [slot_eq];omega)).2
  obtain ⟨f,g,rfl,e,t⟩ := rank_lim tag q.rank
  have child (m : ℕ) : AtRank (stem++series Q D V (2^(m+1))) (f m) := by
    have w : rawStep (raise Q D (V++[nodeRow 3 (slot V)])) m=some (g m) := by
      simp only [raise,rawStep,tag]
      exact e m
    have eq := Option.some.inj (w.symm.trans (first_step h q.valid m))
    rw [←eq]
    exact q.child w (t m)
  have c : x+b*ω ≤ ⨆ m,f m := by
    rw [←iSup_mul_natCast,Ordinal.add_iSup]
    apply Ordinal.iSup_le
    intro m
    let k := 2^(m+1)-1
    have km : m ≤ k := by have := Nat.lt_two_pow_self (n:=m+1);unfold k;omega
    have eq : 2^(m+1)=k+1 := by unfold k;have := Nat.lt_two_pow_self (n:=m+1);omega
    have u := child m
    rw [eq] at u
    have l := a.repeat h p k u
    exact (add_le_add le_rfl (mul_le_mul_right (by exact_mod_cast km) b)).trans
      (l.trans (Ordinal.le_iSup f m))
  exact ⟨le_self_add.trans c,fun _=>c⟩

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.first_eq
#print axioms LogicUnity.CrossRepo.RankWidth.first_step
#print axioms LogicUnity.CrossRepo.RankWidth.Adds.first_link
