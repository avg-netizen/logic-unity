import LogicUnity.CrossRepo.DotRankWidthUpperParentObstruction
import LogicUnity.CrossRepo.DotRankWidthUpperFaultExample
import LogicUnity.CrossRepo.DotRankWidthUpperOldNames
import LogicUnity.CrossRepo.RankWidthSweep

namespace LogicUnity.CrossRepo.DotRankWidthUpperDryOldNames
open LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawPointerAccessible
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawAffineProjection
open LogicUnity.Lanes.AstraA2 RawFrozenSuffixCopy
open DotRankWidthUpperFaultExample (decode_shadow_eq)
open DotRankWidthUpperOldNames
open PointerCover.Stack Script DotRankWidthUpperScriptBounds
open Ordinal
open scoped Ordinal
noncomputable section
private abbrev O := Ordinal.{0}
open LogicUnity.Lanes.AstraA6.BlockAmplification

def b (n : ℕ) := n+3
def rail (j : ℕ) : Row×ℕ := ([0,1,j,j+1],1)
def pre (n : ℕ) : Pat :=
  ((encode (List.replicate n 0)++[rail (b n)])++[nodeRow (b n) (b n+1)])++[nodeRow (b n+1) (b n+2)]
def drive (x : ℕ) : Row×ℕ := ([0,1,x,x+1,x+3,x+4],2)
def echo (x : ℕ) : Row×ℕ := ([x,x+1,x+3,x+4],1)
def input (n : ℕ) : Pat := pre n++[drive (b n)]
def child (n : ℕ) : Pat := pre n++[echo (b n)]

private theorem root_allow (n : ℕ) : Allowed (List.replicate n 0) := by
  intro i H
  left
  simp

theorem pre_len (n : ℕ) : (pre n).length=b n+2 := by simp [pre,enc_len,b]

private theorem pre_valid (n : ℕ) : Valid (pre n) := by
  apply valid_snoc
  · apply valid_snoc
    · apply valid_snoc (encode_valid_iff.mpr (root_allow n))
      refine ⟨?_,?_,?_,?_,?_⟩ <;>
        simp [rail,b,enc_len,Increasing,List.pairwise_cons,fromEnd,StepAllowed] <;> omega
    · have L : (encode (List.replicate n 0)++[rail (b n)]).length+1=b n+1 := by simp [enc_len,b]
      rw [L]
      exact node_row (by unfold b;omega) (.inr ⟨by unfold b;omega,by omega⟩)
  · have L : ((encode (List.replicate n 0)++[rail (b n)])++[nodeRow (b n) (b n+1)]).length+1=b n+2 := by
      simp [enc_len,b]
    rw [L]
    exact node_row (by unfold b;omega) (.inr ⟨by unfold b;omega,by omega⟩)

theorem valid_input (n : ℕ) : Valid (input n) := by
  apply valid_snoc (pre_valid n)
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [drive,b,pre_len,fromEnd,Increasing,List.pairwise_cons,StepAllowed] <;> omega

private theorem pre_stable (n : ℕ) : Stable (pre n) := by
  have R := pure_stable (encode_valid_iff.mpr (root_allow n)) (encode_pure (root_allow n))
  intro D t T A
  rcases List.mem_append.mp T with T|T
  · rcases List.mem_append.mp T with T|T
    · rcases List.mem_append.mp T with T|T
      · simpa only [pre,List.append_assoc] using R
          ([rail (b n)]++[nodeRow (b n) (b n+1)]++[nodeRow (b n+1) (b n+2)]++D) t T A
      · obtain rfl := List.mem_singleton.mp T
        simp [rail,suitable] at A
    · obtain rfl := List.mem_singleton.mp T
      simp [nodeRow,suitable,show b n≠0 by unfold b;omega] at A
  · obtain rfl := List.mem_singleton.mp T
    simp [nodeRow,suitable] at A

theorem input_stable (n : ℕ) : Stable (input n) := by
  intro D r T A
  rcases List.mem_append.mp T with T|T
  · simpa only [input,List.append_assoc] using pre_stable n ([drive (b n)]++D) r T A
  · obtain rfl := List.mem_singleton.mp T
    simp [drive,suitable] at A

theorem input_width (n : ℕ) : ∀ r∈input n,r.1.length≤6 := by
  intro r T
  rcases List.mem_append.mp T with T|T
  · rcases List.mem_append.mp T with T|T
    · rcases List.mem_append.mp T with T|T
      · rcases List.mem_append.mp T with T|T
        · unfold encode at T
          rcases List.mem_append.mp T with B|B
          · exact (by decide : ∀ t∈base,t.1.length≤6) r B
          · obtain ⟨j,J,rfl⟩ := List.mem_iff_getElem.mp B
            have I : j<(List.replicate n 0).length := by simpa [nodes_len] using J
            rw [nodes_entry I]
            simp [nodeRow]
        · obtain rfl := List.mem_singleton.mp T
          exact (by decide : (rail 0).1.length≤6)
      · obtain rfl := List.mem_singleton.mp T
        unfold nodeRow
        split <;> simp
    · obtain rfl := List.mem_singleton.mp T
      unfold nodeRow
      split <;> simp
  · obtain rfl := List.mem_singleton.mp T
    exact le_rfl

theorem copy_input (n : ℕ) : copied (input n)=some (child n) := by
  have G : 3≤b n := by unfold b;omega
  have L := pre_len n
  rw [input,copied_concat (by omega)]
  have E : ((drive (b n)).1,(drive (b n)).2)=drive (b n) := rfl
  rw [E]
  unfold copiedWith
  rw [if_neg (by simp [drive,fromEnd];omega)]
  have X : fromEnd (drive (b n)).1 ((drive (b n)).2+2)=b n := rfl
  have Y : fromEnd (drive (b n)).1 ((drive (b n)).2+1)=b n+1 := rfl
  rw [X,Y,show b n+1-b n=1 by omega]
  change (optMap (fun r : Row×ℕ=>(ap r.1 (drive (b n)).1 2).map (fun s=>(s,r.2)))
    (((pre n++[drive (b n)]).drop (b n-1)).take 1)).map
      (fun z=>(pre n++[drive (b n)]).dropLast++z)=_
  have K : ((pre n++[drive (b n)]).drop (b n-1)).take 1=[rail (b n)] := by
    rw [show b n-1=(encode (List.replicate n 0)).length by simp [b,enc_len]]
    simp [pre,List.append_assoc]
  rw [K,List.dropLast_concat]
  simp [drive,echo,child,rail,ap,fromEnd,optMap,apEntry,
    show 0<b n by omega,show b n≠0 by omega,show ¬b n+1<1 by omega,show 1<b n by omega,
    show ¬b n+1<b n by omega,show ¬b n<1 by omega,
    List.getElem?_cons_zero,List.getElem?_cons_succ]
  omega

theorem move_input (n : ℕ) : case (input n)=.M ∧ M (input n)=some (child n) := by
  constructor
  · unfold case
    have L : (input n).length≠2 := by simp [input,pre_len,b]
    rw [if_neg L,copy_input,if_neg (by simp),input,kind_concat (by rw [pre_len];unfold b;omega)]
    simp [drive]
  · rw [M,copy_input,Option.map_some]
    have E : schedule (child n)=schedule (pre n) := by
      have F := schedule_inflated (pre n) [echo (b n)] 0
      have G : Lift 0 [echo (b n)]=[echo (b n)] := BOPath.Above.lift_id 3 [echo (b n)]
      rw [G] at F
      have S : schedule [echo (b n)]=[] := by simp [schedule,echo,suitable]
      simpa only [child,S,List.map_nil,List.nil_append] using F
    change some (finish (child n) (schedule (child n)))=_
    rw [E]
    exact congrArg some (finish_before_cut (pre_stable n) (fun _=>schedule_hit))

private theorem address_rail (j : ℕ) : shadowAddress (rail j)=0 := by
  unfold shadowAddress
  split
  · rename_i H
    change 3≤fromEnd (rail j).1 3 ∧ _ at H
    simp [rail,fromEnd] at H
  · rfl

private theorem address_drive {x : ℕ} (H : 3≤x) : shadowAddress (drive x)=x := by
  unfold shadowAddress
  split
  · rename_i T
    change 3≤fromEnd (drive x).1 3 ∧ drive x=nodeRow (fromEnd (drive x).1 3) (fromEnd (drive x).1 2) at T
    have E := congrArg Prod.snd T.2
    simp [drive,fromEnd,nodeRow,show x+1≠0 by omega] at E
  · exact if_pos H ▸ rfl

private theorem address_echo {x : ℕ} (H : 3≤x) : shadowAddress (echo x)=x+1 := by
  unfold shadowAddress
  split
  · rename_i T
    change 3≤fromEnd (echo x).1 3 ∧ echo x=nodeRow (fromEnd (echo x).1 3) (fromEnd (echo x).1 2) at T
    have E := congrArg Prod.snd T.2
    simp [echo,fromEnd,nodeRow,show x+1≠0 by omega] at E
  · change (if 3≤x+1 then x+1 else 0)=x+1
    rw [if_pos (by omega)]

private theorem address_node {p j : ℕ} (H : p=0 ∨ 3≤p) : shadowAddress (nodeRow p j)=p := by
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

private theorem address_roots (i k : ℕ) :
    (nodes i (List.replicate k 0)).map shadowAddress=List.replicate k 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k IH =>
    rw [List.replicate_succ,nodes,List.map_cons,IH,address_node (.inl rfl)]

theorem old_shadow (n : ℕ) :
    decode (shadow (input n))=List.replicate n 0++[0,b n,b n+1,b n] := by
  rw [decode_shadow_eq (valid_input n)]
  unfold input pre encode
  simp only [List.append_assoc]
  rw [show (2:ℕ)=base.length by decide,List.drop_left,List.map_append,address_roots]
  simp [address_rail,address_drive (show 3≤b n by unfold b;omega),address_node (.inr (show 3≤b n by unfold b;omega)),address_node (.inr (show 3≤b n+1 by unfold b;omega))]

theorem new_shadow (n : ℕ) :
    decode (shadow (child n))=List.replicate n 0++[0,b n,b n+1,b n+1] := by
  rw [decode_shadow_eq (M_valid (valid_input n) (move_input n).2)]
  unfold child pre encode
  simp only [List.append_assoc]
  rw [show (2:ℕ)=base.length by decide,List.drop_left,List.map_append,address_roots]
  simp [address_rail,address_echo (show 3≤b n by unfold b;omega),address_node (.inr (show 3≤b n by unfold b;omega)),address_node (.inr (show 3≤b n+1 by unfold b;omega))]

theorem prefix_zero_size {d n : ℕ} (D : 0<d) {w : Word}
    (H : ∀ k, d≤k → k<d+n → k∉w) :
    (read d (List.replicate n 0++w)).size=(n:O)+(read (d+n) w).size := by
  induction n generalizing d with
  | zero => simp
  | succ n IH =>
    change (process d (.say 0) (read (d+1) (List.replicate n 0++w))).size=_
    have A : d∉(List.replicate n 0++w : Word) := by
      intro M
      rcases List.mem_append.mp M with M|M
      · have := List.eq_of_mem_replicate M
        omega
      · exact H d le_rfl (by omega) M
    rw [process_absent_size (read_avoids A),IH (by omega) (fun k P Q=>H k (by omega) (by omega))]
    simp only [Script.size,Nat.cast_succ]
    rw [show d+1+n=d+(n+1) by omega]
    rw [←add_assoc]
    congr 1
    exact_mod_cast (Nat.add_comm 1 n)

private theorem old_suffix (x : ℕ) (H : 0<x) :
    (read x [0,x,x+1,x]).size=ω^(ω+1) := by
  simp [Script.read,process,Script.size,select,live,show x≠x+1 by omega,show x≠0 by omega,
    show 0≠x by omega,show x+1≠x by omega,show x+2≠x by omega,show x+2≠x+1 by omega,
    show x+1≠x+2 by omega,show x≠x+2 by omega,opow_add_one]

private theorem new_suffix (x : ℕ) (H : 0<x) :
    (read x [0,x,x+1,x+1]).size=ω^(ω^(2:O)) := by
  simp [Script.read,process,Script.size,select,live,show x≠x+1 by omega,show x≠0 by omega,
    show 0≠x by omega,show x+1≠x by omega,show x+2≠x by omega,show x+2≠x+1 by omega,
    show x+1≠x+2 by omega,show x≠x+2 by omega,opow_add_one]
  rw [show (2:O)=1+1 by simp [one_add_one_eq_two],opow_add,opow_one]

theorem shadow_script_increase (n : ℕ) :
    (code (decode (shadow (input n)))).size <
      (code (decode (shadow (child n)))).size := by
  rw [old_shadow,new_shadow]
  unfold code
  have A : ∀ k,3≤k→k<3+n→k∉([0,b n,b n+1,b n] : Word) := by
    intro k P Q
    simp [b]
    omega
  have B : ∀ k,3≤k→k<3+n→k∉([0,b n,b n+1,b n+1] : Word) := by
    intro k P Q
    simp [b]
    omega
  rw [prefix_zero_size (by decide : 0<3) A,prefix_zero_size (by decide : 0<3) B,
    show 3+n=b n by unfold b;omega,old_suffix _ (by unfold b;omega),new_suffix _ (by unfold b;omega)]
  apply (isNormal_add_right _).strictMono
  apply (isNormal_opow one_lt_omega0).strictMono
  have H : (ω:O)+1<ω+ω := (isNormal_add_right _).strictMono one_lt_omega0
  have E : (ω:O)+ω=ω*2 := by rw [show (2:O)=1+1 by simp [one_add_one_eq_two],mul_add,mul_one]
  rw [E] at H
  rw [show (2:O)=1+1 by simp [one_add_one_eq_two],opow_add,opow_one]
  exact H.trans ((isNormal_mul_right omega0_pos).strictMono (by simpa using natCast_lt_omega0 2))

theorem dry_semantic_reset (n : ℕ) :
    Valid (input n) ∧ Stable (input n) ∧ (∀ r∈input n,r.1.length≤6) ∧
    case (input n)=.M ∧ M (input n)=some (child n) ∧ copied (input n)=some (child n) ∧
    decode (shadow (child n)) ⊆ decode (shadow (input n)) ∧
    ∃ a b : O, HasRankRaw (shadow (input n)) a ∧ HasRankRaw (shadow (child n)) b ∧ a<b := by
  refine ⟨valid_input n,input_stable n,input_width n,(move_input n).1,(move_input n).2,copy_input n,?_⟩
  have V := shadow_valid (valid_input n)
  have Q := M_valid (valid_input n) (move_input n).2
  have W := shadow_valid Q
  obtain ⟨a,A⟩ := pure_ranked _ V (shadow_pure (valid_input n))
  obtain ⟨b,B⟩ := pure_ranked _ W (shadow_pure Q)
  have E := encode_decode V (shadow_pure (valid_input n))
  have F := encode_decode W (shadow_pure Q)
  have I := exact_size (encode_valid_iff.mp (E.symm ▸ V)) (E.symm ▸ A)
  have J := exact_size (encode_valid_iff.mp (F.symm ▸ W)) (F.symm ▸ B)
  refine ⟨?_,a,b,A,B,J ▸ I ▸ shadow_script_increase n⟩
  rw [old_shadow,new_shadow]
  intro p M
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at M ⊢
  tauto

#print axioms dry_semantic_reset
end
end LogicUnity.CrossRepo.DotRankWidthUpperDryOldNames
