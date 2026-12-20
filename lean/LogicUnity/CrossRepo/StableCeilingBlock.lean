import LogicUnity.CrossRepo.StableCeilingPair

namespace LogicUnity.CrossRepo.StableCeiling

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open RawNumericLeaves RawStablePrefixAccess RawPersistentPrefix
open RawCompletionConfluence RawNormalizationReduction
open BOPath.Projection
open JointPinsFullDemandReduction (allRankSup)
open scoped Ordinal
open Relation
private abbrev O := Ordinal.{0}

variable {P Q R U V D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {w : ℕ → Pat} {f : ℕ → O}

open RawCompletionPrefix RawCompletionNormal RawStableSweep RawStableCopy RawOrderedCopy
open RawAffineTransient RawCompletionLocality RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two (index_map)
variable {Z B X : Pat} {t s r : Row × ℕ} {p d h : ℕ}

open RawReplicaCompletion
variable {u v w z c l b q : ℕ} {S T : Row} {Y C A : Pat}

/-!
# Reading the faces inserted by a completion
-/

theorem Writes.new_or_next (tag : RowAt n t) (low : cutLo t < p) (high : p ≤ cutHi t)
    (start : p ≤ u) (bound : u ≤ p+d) :
    Writes (mapRow (sh p d) t) u (sh p d (n+u-cutLo t)) := by
  rcases bound.eq_or_lt with eq|lt
  · subst u
    have old := (Writes.high tag low.le high).inside tag low high d
    rw [show sh p d p=p+d from if_neg (lt_irrefl _),
      show sh (n+p-cutLo t) d (n+p-cutLo t)=n+p-cutLo t+d from if_neg (lt_irrefl _),
      show n+p-cutLo t+d = n+(p+d)-cutLo t by omega] at old
    exact old
  exact Writes.fresh tag low high start lt

theorem write_range (tag : RowAt n t) (low : cutLo t ≤ i) (high : i < cutHi t)
    (len : k ≤ d+1) :
    List.Forall₂ (Writes (mapRow (sh (i+1) d) t)) (List.range' (i+1) k)
      ((List.range' (n+i-cutLo t+1) k).map (sh (i+1) d)) := by
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro j p q
  simp only [List.get_eq_getElem,List.getElem_range',one_mul]
  have small : j < k := by simpa using p
  rw [show n+i-cutLo t+1+j=n+(i+1+j)-cutLo t by omega]
  exact Writes.new_or_next tag (by omega) high (by omega) (by omega)

theorem Reads.face (g : Reads t s r) (e : List.Forall₂ (Writes t) S T)
    (tag : RowAt n t) (low : cutLo t ≤ i) (high : i < cutHi t)
    (row : RowAt i s) (awake : suitable s.1 = true) (names : ∀ x∈S,x < i)
    (len : k ≤ d+1) (b : ℕ) :
    Reads (mapRow (sh (i+1) d) t) (completedCore s S ++ List.range' (i+1) k, s.2+b)
      (mapRow (sh (i+1) d) (completedCore r T ++ List.range' (n+i-cutLo t+1) k,r.2+b)) := by
  have bound : ∀ x ∈ completedCore s S, x < i+1 := by
    obtain ⟨l,h,a,b⟩ := gap_bounds row awake
    intro x hx
    simp only [completedCore,List.mem_append] at hx
    rcases hx with (left|middle)|right
    · have := a _ left;omega
    · exact Nat.lt_succ_of_lt (names _ middle)
    · exact Nat.lt_succ_of_le (b _ right).2
  refine ⟨congrArg (·+b) g.1,?_⟩
  simp only [mapRow,List.map_append]
  exact pair_append (reads_early (g.core e) tag (by omega) high bound d)
    (write_range tag low high len)

theorem Reads.block (g : Reads t s r) (e : List.Forall₂ (Writes t) S T)
    (tag : RowAt n t) (low : cutLo t ≤ i) (high : i < cutHi t)
    (row : RowAt i s) (awake : suitable s.1 = true) (names : ∀ x∈S,x < i) :
    let f := sh (i+1) S.length
    List.Forall₂ (Reads (mapRow f t)) (compBlock s i S)
      ((compBlock r (n+i-cutLo t) T).map (mapRow f)) := by
  intro f
  rw [compBlock,compBlock,List.map_append]
  apply pair_append
  · simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff,←e.length_eq]
    apply List.forall₂_same.mpr
    intro j m
    have h : j < S.length := List.mem_range.mp m
    simp only [Nat.add_assoc]
    exact g.face (List.forall₂_take _ e) tag low high row awake
      (fun x hx => names _ (List.mem_of_mem_take hx)) (by omega) (j+1)
  · rw [List.map_singleton,←e.length_eq]
    exact .cons (g.face e tag low high row awake names le_rfl S.length) .nil

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.Writes.new_or_next
#print axioms LogicUnity.CrossRepo.StableCeiling.Reads.face
#print axioms LogicUnity.CrossRepo.StableCeiling.Reads.block

