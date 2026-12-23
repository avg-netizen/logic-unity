import LogicUnity.CrossRepo.BOPathAboveScheme
import LogicUnity.CrossRepo.BOPathAboveSum
import LogicUnity.CrossRepo.RawPointerWords
import LogicUnity.CrossRepo.RawPointerAccessible
import LogicUnity.CrossRepo.RawRankCutCertificates

namespace LogicUnity.CrossRepo.DotRankWidthUpperParentObstruction
open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawPointerWords RawPointerAccessible RawNodeProjection
open RawBLPWellFormed RawCallOrder RawCompleteReduction RawRankCutCertificates
open LogicUnity.Lanes.AstraA2
open BOPath.Above
noncomputable section
private abbrev O := Ordinal.{0}

def roots (n : ℕ) : Word := 0::List.replicate n 3
def earlier (n : ℕ) : Word := roots (n+2)
def later (n : ℕ) : Word := roots (n+1)++[n+4]

theorem roots_allowed (n : ℕ) : Allowed (roots n) := by
  intro j J
  cases j with
  | zero => exact .inl rfl
  | succ j =>
    right
    have E : (roots n)[j+1]=3 := by simp [roots]
    rw [E]
    omega

theorem later_allowed (n : ℕ) : Allowed (later n) := by
  intro j J
  by_cases K : j<(roots (n+1)).length
  · simpa only [later,List.getElem_append_left K] using roots_allowed (n+1) j K
  · have L : j=n+2 := by simp [later,roots] at K J; omega
    subst j
    unfold later
    rw [List.getElem_append_right (by simp [roots])]
    have E : (n+2)-(roots (n+1)).length=0 := by simp [roots]
    simp [E]

private theorem roots_solid (n : ℕ) : Solid (nodes 3 (roots n)) (ω^(n:O)) := by
  induction n with
  | zero => exact (by simpa [roots,nodes,leaf] using leaf_solid)
  | succ n IH =>
    have E : roots (n+1)=roots n++[3] := by simp [roots,List.replicate_succ']
    have X := basic.step IH
    change Solid (push (nodes 3 (roots n)) 3) (ω^(n:O)*ω) at X
    have F : nodes 3 (roots (n+1))=push (nodes 3 (roots n)) 3 := by
      rw [E,nodes_append]
      simp [push,point,base,nodes_len,nodes,Nat.add_comm,Nat.add_assoc]
      congr 1
      omega
    rw [F,Nat.cast_succ,opow_add_one]
    exact X

theorem roots_rank (n : ℕ) : HasRankRaw (encode (roots n)) (ω^(n:O)) := (roots_solid n).rank

private theorem blocks_single {a : ℕ} (H : 3<a) (k : ℕ) :
    blocks a [3] k=List.replicate k 3 := by
  induction k with
  | zero => rfl
  | succ k IH =>
    rw [blocks,IH,List.replicate_succ']
    simp [sh,H]

theorem later_expansion (n : ℕ) :
    step (later n) 1=some (roots (n+4)) := by
  have D : (later n).dropLast=roots (n+1) := List.dropLast_concat ..
  have K : (later n).getLast?=some (n+4) := by simp [later]
  have A : n+4-3 = n+1 := by omega
  have T : (roots (n+1)).take (n+1)=roots n := by
    unfold roots
    simp [List.take_succ_cons,List.take_replicate]
  have S : (roots (n+1)).drop (n+1)=[3] := by
    unfold roots
    simp [List.drop_succ_cons,List.drop_replicate]
  unfold step
  rw [K]
  change some ((later n).dropLast.take (n+4-3)++
    blocks (n+4) ((later n).dropLast.drop (n+4-3)) (2^(1+1)))=_
  rw [D,A,T,S,blocks_single (by omega)]
  change some (roots n++List.replicate 4 3)=_
  rw [roots,roots,List.cons_append,←List.replicate_add]

/-- Moving only the last positive pointer later can raise the pure ordinal
rank at every finite length of this family. This rules out an antitone
coordinatewise upper measure on positive pointer addresses. -/
theorem later_rank_larger (n : ℕ) {b : O} (R : HasRankRaw (encode (later n)) b) :
    ω^((n+2:ℕ):O)<b := by
  have W : rawStep (encode (later n)) 1=some (encode (roots (n+4))) := by
    rw [word_move (later_allowed n),later_expansion]
    rfl
  obtain ⟨c,L,T⟩ := rank_below_call R ⟨1,W⟩
  have Eq := hasRankRaw_unique T (roots_rank (n+4))
  rw [Eq] at L
  exact ((isNormal_opow one_lt_omega0).strictMono
    (by exact_mod_cast (show n+2<n+4 by omega))).trans_le L

theorem rank_counterfamily (n : ℕ) :
    ∃ a b : O, HasRankRaw (encode (earlier n)) a ∧ HasRankRaw (encode (later n)) b ∧ a<b := by
  obtain ⟨b,B⟩ := pure_ranked _ (encode_valid_iff.mpr (later_allowed n)) (encode_pure (later_allowed n))
  exact ⟨_,b,roots_rank (n+2),B,later_rank_larger n B⟩

#print axioms rank_counterfamily
end
end LogicUnity.CrossRepo.DotRankWidthUpperParentObstruction
