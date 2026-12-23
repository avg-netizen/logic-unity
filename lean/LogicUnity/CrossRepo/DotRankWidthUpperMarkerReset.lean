import LogicUnity.CrossRepo.DotRankWidthUpperOldNames
import LogicUnity.CrossRepo.DotRankWidthUpperFaultExample
import LogicUnity.CrossRepo.RankWidthSweep

namespace LogicUnity.CrossRepo.DotRankWidthUpperMarkerReset
open LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawPointerAccessible
open RawBLPWellFormed RawAffineProjection
open RawCallOrder RawMacroLeaves
open LogicUnity.Lanes.AstraA2
open PointerCover.Stack
open DotRankWidthUpperOldNames
open DotRankWidthUpperFaultExample (decode_shadow_eq)
open BOPath.Above (leaf)
open BOPath.Above.Product (stem)
open RankWidth (front marker extra push opened push_valid push_tag push_move push_stable)
open Ordinal
open scoped Ordinal
noncomputable section

def input (w : Word) : Pat := push (encode (0::w))
def child (w : Word) : Pat := opened (encode (0::w))

private theorem front_prefix {w : Word} (A : Allowed (0::w)) (N : w≠[]) (H : 3∉w) :
    front<+:encode (0::w) := by
  cases w with
  | nil => contradiction
  | cons p w =>
    have K := A 1 (by simp)
    change p=0 ∨ 3≤p ∧ p<4 at K
    have P : p=0 := by
      rcases K with K|K
      · exact K
      · have E : p=3 := by omega
        exact False.elim (H (by simp [E]))
    subst p
    exact ⟨nodes 5 w,by simp [front,stem,leaf,encode,nodes,List.append_assoc]⟩

private theorem address_node (p j : ℕ) (H : p=0 ∨ 3≤p) : shadowAddress (nodeRow p j)=p := by
  rcases H with rfl|H
  · unfold shadowAddress
    split
    · rename_i T
      change 3≤fromEnd (nodeRow 0 j).1 3 ∧ _ at T
      simp [nodeRow,fromEnd] at T
    · rfl
  · unfold shadowAddress
    split
    · simp [nodeRow,fromEnd,show p≠0 by omega]
    · rename_i T
      exfalso
      apply T
      change 3≤fromEnd (nodeRow p j).1 3 ∧
        nodeRow p j=nodeRow (fromEnd (nodeRow p j).1 3) (fromEnd (nodeRow p j).1 2)
      simp [nodeRow,fromEnd,show p≠0 by omega,H]

private theorem address_nodes (i : ℕ) (w : Word) (H : Good w) :
    (nodes i w).map shadowAddress=w := by
  induction w generalizing i with
  | nil => rfl
  | cons p w IH =>
    simp only [nodes,List.map_cons,address_node p i (H p (by simp))]
    rw [IH (i+1) (fun q Q=>H q (List.mem_cons_of_mem _ Q))]

private theorem address_marker (i : ℕ) : shadowAddress (marker i)=3 := by
  unfold shadowAddress
  split
  · rename_i T
    change 3≤fromEnd (marker i).1 3 ∧
      marker i=nodeRow (fromEnd (marker i).1 3) (fromEnd (marker i).1 2) at T
    have E := congrArg Prod.snd T.2
    simp [marker,nodeRow,fromEnd] at E
  · rfl

private theorem address_extra (i : ℕ) : shadowAddress (extra i)=0 := by
  unfold shadowAddress
  split
  · rename_i T
    change 3≤fromEnd (extra i).1 3 ∧
      extra i=nodeRow (fromEnd (extra i).1 3) (fromEnd (extra i).1 2) at T
    have E := congrArg (fun r : Row×ℕ=>r.1.length) T.2
    by_cases Z : i=0 <;> simp [extra,nodeRow,fromEnd,Z] at E
  · rfl

theorem valid_input {w : Word} (A : Allowed (0::w)) (N : w≠[]) (H : 3∉w) :
    Valid (input w) := push_valid (encode_valid_iff.mpr A) (front_prefix A N H)

theorem stable_input {w : Word} (A : Allowed (0::w)) (N : w≠[]) (H : 3∉w) :
    Stable (input w) := push_stable (pure_stable (encode_valid_iff.mpr A) (encode_pure A)) (front_prefix A N H)

theorem move_input {w : Word} (A : Allowed (0::w)) (N : w≠[]) (H : 3∉w) :
    case (input w)=.M ∧ M (input w)=some (child w) :=
  ⟨push_tag (front_prefix A N H),push_move
    (pure_stable (encode_valid_iff.mpr A) (encode_pure A)) (front_prefix A N H)⟩

theorem width_input {w : Word} (A : Allowed (0::w)) :
    ∀ r∈input w,r.1.length≤6 := by
  intro r T
  rcases List.mem_append.mp T with T|T
  · unfold encode at T
    rcases List.mem_append.mp T with B|B
    · exact (by decide : ∀ s∈base,s.1.length≤6) r B
    · obtain ⟨j,J,rfl⟩ := List.mem_iff_getElem.mp B
      have I : j<(0::w).length := by simpa [nodes_len] using J
      rw [nodes_entry I]
      unfold nodeRow
      split <;> simp
  · obtain rfl := List.mem_singleton.mp T
    exact (by decide : (marker 0).1.length≤6)

theorem old_shadow_word {w : Word} (A : Allowed (0::w)) (N : w≠[]) (H : 3∉w) :
    decode (shadow (input w))=(0::w)++[3] := by
  rw [decode_shadow_eq (valid_input A N H)]
  unfold input push encode
  simp only [List.append_assoc]
  rw [show (2:ℕ)=base.length by decide,List.drop_left,List.map_append,address_nodes _ _ (allowed_good A)]
  simp [address_marker]

theorem new_shadow_word {w : Word} (A : Allowed (0::w)) (N : w≠[]) (H : 3∉w) :
    decode (shadow (child w))=(0::w)++[4,0] := by
  have V := M_valid (valid_input A N H) (move_input A N H).2
  rw [decode_shadow_eq V]
  unfold child RankWidth.opened encode
  simp only [List.append_assoc]
  rw [show (2:ℕ)=base.length by decide,List.drop_left,List.map_append,address_nodes _ _ (allowed_good A)]
  simp [address_node 4 _ (.inr (by decide : 3≤4)),address_extra]

private theorem read_pos {w : Word} (N : w≠[]) (i : ℕ) : 0<(Script.read i w).size := by
  cases w with
  | nil => contradiction
  | cons p w =>
    have H : (1:K)≤(Script.read i (p::w)).size := by
      change (Script.say p).size≤(Script.process i (.say p) (Script.read (i+1) w)).size
      rw [←Script.eval_one,←Script.eval_one,Script.process_eval]
      exact Act.inc ..
    exact zero_lt_one.trans_le H

theorem rank_increase {w : Word} (A : Allowed (0::w)) (N : w≠[]) (H : 3∉w)
    {a b : K} (R : HasRankRaw (shadow (input w)) a) (S : HasRankRaw (shadow (child w)) b) : a<b := by
  have V := shadow_valid (valid_input A N H)
  have U := shadow_valid (M_valid (valid_input A N H) (move_input A N H).2)
  have P : encode ((0::w)++[3])=shadow (input w) :=
    old_shadow_word A N H ▸ encode_decode V (shadow_pure (valid_input A N H))
  have Q : encode ((0::w)++[4,0])=shadow (child w) :=
    new_shadow_word A N H ▸ encode_decode U (shadow_pure (M_valid (valid_input A N H) (move_input A N H).2))
  have J := exact_size (encode_valid_iff.mp (P.symm ▸ V)) (P.symm ▸ R)
  have K0 := exact_size (encode_valid_iff.mp (Q.symm ▸ U)) (Q.symm ▸ S)
  exact K0 ▸ J ▸ independent_suffix_reset N H (read_pos N 4)

/-- Uniform genuine semantic increases from stable width-six inputs
with *no new name at all* in the pure dictionary, whenever the
independent suffix already has pointer 4. -/
theorem actual_reset_no_new_names {w : Word} (A : Allowed (0::w)) (N : w≠[]) (H : 3∉w) (F : 4∈w) :
    Valid (input w) ∧ Stable (input w) ∧ (∀ r∈input w,r.1.length≤6) ∧
    case (input w)=.M ∧ M (input w)=some (child w) ∧
    decode (shadow (child w)) ⊆ decode (shadow (input w)) ∧
    ∃ a b : K, HasRankRaw (shadow (input w)) a ∧ HasRankRaw (shadow (child w)) b ∧ a<b := by
  refine ⟨valid_input A N H, stable_input A N H,width_input A,(move_input A N H).1,(move_input A N H).2,?_,?_⟩
  · rw [old_shadow_word A N H,new_shadow_word A N H]
    intro p Q
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at Q ⊢
    rcases Q with (rfl|Q)|(rfl|rfl)
    · tauto
    · tauto
    · exact Or.inl (Or.inr F)
    · tauto
  · obtain ⟨a,R⟩ := pure_ranked _ (shadow_valid (valid_input A N H)) (shadow_pure (valid_input A N H))
    have V := M_valid (valid_input A N H) (move_input A N H).2
    obtain ⟨b,S⟩ := pure_ranked _ (shadow_valid V) (shadow_pure V)
    exact ⟨a,b,R,S,rank_increase A N H R S⟩

#print axioms actual_reset_no_new_names
end
end LogicUnity.CrossRepo.DotRankWidthUpperMarkerReset
