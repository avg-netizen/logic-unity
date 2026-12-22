import LogicUnity.CrossRepo.RankLinkedBounds

/-!
# Detecting the absence of links by two placements

Raising every name and raising only the upper names agree precisely
on suffixes without links. Both placements commute with the entire M
operation, so copy and completion cannot create a link there.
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

def Plain (V : Pat) := ∀ t ∈ V, t.1.length ≠ 3 ∧ High t.1

theorem plain_iff (l : Linked V) :
    Plain V ↔ lam (stem++V) = lay 3 (stem.map la) V := by
  rw [lam_append,Product.lay,relabel,lam,show (stem.map la).length=3 by decide,
    List.append_cancel_left_eq]
  constructor
  · intro h
    apply List.map_congr_left
    intro r m
    rw [la_long (h _ m).1,mapRow]
    congr 1
    apply List.map_congr_left
    intro i e
    have a := (h _ m).2 _ e
    unfold ClaudeRank2Linked.up jump sh
    split_ifs <;> omega
  intro h r m
  obtain ⟨i,e,rfl⟩ := List.getElem_of_mem m
  have g := congrArg (fun (w : Pat)=>w[i]?) h
  simp only [List.getElem?_map,List.getElem?_eq_getElem e,Option.map_some,Option.some.injEq] at g
  generalize eq : V[i]=t at g
  have z := l t (eq ▸ m)
  cases z with
  | upper u =>
    refine ⟨?_,u.1⟩
    intro len
    rw [la_short len] at g
    have j := congrArg (fun r : Row×ℕ => r.1.length) g
    simp [mapRow] at j
    omega
  | @link w len hi =>
    rw [la_long (by simp [len])] at g
    simp [mapRow,ClaudeRank2Linked.up,jump,sh] at g

theorem lam_move (v : Valid (stem++(D++[t]))) (plain : Plain (D++[t]))
    (m : M (stem++(D++[t])) = some Q) : M (lam (stem++(D++[t]))) = some (lam Q) := by
  rw [←List.append_assoc] at v m ⊢
  rw [M_up v (by simp;omega) (plain t (by simp)).1,m]
  rfl

theorem plain_upper (v : Valid (stem++D++[t])) (l : Linked (D++[t]))
    (plain : Plain (D++[t])) : Upper t := by
  rcases Form.view (rowAt_last v) (l t (by simp)) with u|⟨x,b,_,rfl⟩
  · exact u
  have z := (plain _ (List.mem_append_right _ (List.mem_singleton_self _))).2
  have k := z 0 (by simp [nodeRow,show x≠0 by omega])
  omega

theorem plain_step (v : Valid (stem++(D++[t]))) (l : Linked (D++[t]))
    (plain : Plain (D++[t])) (m : M (stem++(D++[t])) = some Q) :
    ∃ W, Q = stem++W ∧ Linked W ∧ Plain W := by
  have p := lam_move v plain m
  rw [(plain_iff l).mp plain] at p
  rw [←List.append_assoc] at v m
  have hi := plain_upper v l plain
  obtain ⟨o,c,d,i⟩ := active_moves_at_cut (pivot:=3) (lam_valid RankLinked.empty.valid)
    (lam_stable RankLinked.empty.valid RankLinked.empty.stable) v (Linked.cat.mp l).1 hi
  rw [m] at c
  rw [List.append_nil,p] at d
  cases o with
  | none => contradiction
  | some W =>
    obtain rfl := Option.some.inj c
    exact ⟨_,rfl,i _ rfl,(plain_iff (i _ rfl)).mpr (Option.some.inj d)⟩

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.plain_iff
#print axioms LogicUnity.CrossRepo.RankWidth.lam_move
#print axioms LogicUnity.CrossRepo.RankWidth.plain_upper
#print axioms LogicUnity.CrossRepo.RankWidth.plain_step
