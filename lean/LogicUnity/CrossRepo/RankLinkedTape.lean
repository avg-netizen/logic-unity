import LogicUnity.CrossRepo.ClaudeRank2Sum
import LogicUnity.CrossRepo.OpusRankWidthMove

/-!
# Ranked stable linked tapes with deletions allowed

The support and prefix arguments need only validity, stability and rank.
An edge to address three repeats an isolated suffix and multiplies by ω.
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


structure Tape (U : Pat) (a : O) : Prop where
  linked : Linked U
  valid : Valid (stem++U)
  stable : Stable (stem++U)
  rank : HasRankRaw (stem++U) a

theorem ofBlock (h : Block U a) : Tape U a :=
  ⟨h.linked,h.root.valid,h.root.stable,h.rank⟩

theorem empty : Tape [] 1 := ofBlock Product.unit

theorem Tape.child (h : Tape U a) (l : Linked V) (w : rawStep (stem++U) m = some (stem++V))
    (r : HasRankRaw (stem++V) b) : Tape V b :=
  ⟨l,raw_call_valid h.valid w,raw_stable h.valid h.stable ⟨_,w⟩,r⟩

theorem Tape.init (h : Tape (D++[t]) b) :
    ∃ x, Tape D x ∧ Reaches (stem++(D++[t])) (stem++D) := by
  have e := RawStablePrefixAccess.complete_prefix_reached h.valid h.stable
    ⟨_,h.rank⟩ (show 2 ≤ (stem++D).length by simp;omega) (by simp)
  rw [←List.append_assoc,List.take_left] at e
  rw [List.append_assoc] at e
  obtain ⟨x,_,r⟩ := rank_below_reaches h.rank e
  exact ⟨x,⟨(Linked.cat.mp h.linked).1,Projection.valid_path h.valid e,
    Projection.stable_path h.valid h.stable e,r⟩,e⟩

theorem Tape.positive (h : Tape U a) : 0 < a := by
  have e := RawStablePrefixAccess.complete_prefix_reached h.valid h.stable
    ⟨_,h.rank⟩ (show 2 ≤ stem.length by decide) (by simp)
  rw [List.take_left] at e
  obtain ⟨x,i,r⟩ := rank_below_reaches h.rank e
  have t : HasRankRaw stem 1 := leaf_solid.rank
  exact zero_lt_one.trans_le ((hasRankRaw_unique t r).trans_le i)

theorem Tape.assemble (h : Tape U a) (k : Tape V b)
    (r : HasRankRaw (lay pivot U V) x) : Tape (layer pivot U V) x := by
  refine ⟨Linked.cat.mpr ⟨h.linked,k.linked.place pivot U.length⟩,?_,?_,?_⟩
  · rw [as_layer]; exact lay_valid h.valid k.valid
  · rw [as_layer]; exact lay_stable k.valid k.stable k.linked h.stable
  · rwa [as_layer]

theorem Tape.node (h : Tape U a) (l : 3 ≤ p) (k : p < (stem++U).length+1)
    (r : HasRankRaw (stem++U++[nodeRow p ((stem++U).length+1)]) b) :
    Tape (U++[nodeRow p ((stem++U).length+1)]) b := by
  refine ⟨h.linked.node l k,?_,?_,by rwa [←List.append_assoc]⟩
  · rw [←List.append_assoc,nodeRow,if_neg (show p ≠ 0 by omega)]
    exact valid_snoc h.valid (ClaudeRank2Linked.link_at (by omega) (by omega))
  rw [←List.append_assoc]
  exact stable_append_unsuitable h.stable (by simp [nodeRow,show p ≠ 0 by omega,suitable])

theorem Tape.first (h : Tape U a) :
    Tape (U++[nodeRow 3 ((stem++U).length+1)]) (a*ω) := by
  have e : stem++U = base++(Above.leaf++U) := List.append_assoc ..
  have iso : Isolated (Above.leaf++U) := isolated_append leaf_solid.iso (fun t m => (h.linked t m).shell)
  apply h.node le_rfl (by simp)
  rw [e]
  exact omega_pointer_rank (by simp [Above.leaf]) (e ▸ h.valid) (e ▸ h.stable) iso (e ▸ h.rank)

theorem Tape.close {g : ℕ → O} (h : Tape (U++V) a) (l : 0 < V.length)
    (k : ∀ m, Tape (sequence U V (2^(m+1))) (g m)) :
    Tape (closeAt U V) (⨆ m,g m) := by
  have u : 3 ≤ slot U := by rw [slot_eq];omega
  have t : slot U < slot (U++V) := by rw [slot_eq,slot_eq,List.length_append];omega
  have i : Valid (stem++U++V) := by rw [List.append_assoc]; exact h.valid
  have bd := valid_suffix_bounds i rfl (show (stem++U).length+1 = slot U from rfl)
  have tag := (node_tags (D:=U++V) (pivot:=0) (U:=[]) u (show 4 ≤ slot (U++V) by omega)).1
  rw [←List.append_assoc stem] at tag
  apply h.node u t
  refine .lim g (fun m => stem++sequence U V (2^(m+1))) tag ?_ (fun m => (k m).rank)
  intro m
  rw [←List.append_assoc stem U V]
  rw [E_suffix (h:=slot U) rfl u l bd,layout_copies,Product.sequence,List.append_assoc stem U]

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.ofBlock
#print axioms LogicUnity.CrossRepo.RankLinked.empty
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.child
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.init
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.positive
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.assemble
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.node
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.first
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.close
