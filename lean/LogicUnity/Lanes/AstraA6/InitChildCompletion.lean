import LogicUnity.Lanes.AstraA6.InitChildStemTrace

/-! The eighth step on every original p_init first child performs the
same nontrivial 63-entry completion. The fresh rows are a uniform
consequence of a chain inside the fixed 69-row prefix. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def initStemPrefix (k : ℕ) : Pat :=
  firstInitPrefix++fixedStemRows [64,65,66,67,68,69] 4 70 k

def initCompletionRow (j : ℕ) : Row × ℕ := ([0,1,2,68,69,j,j+1],3)

def initCompletionEntries : List ℕ :=
  ((chainXs firstInitPrefix 2 68 68).drop 1).dropLast

theorem initCompletionEntries_length : initCompletionEntries.length=63 := by decide

private def ChainContained (P : Pat) (lo : ℕ) : ℕ→ℕ→Prop
  | 0,_=>True
  | n+1,x=>if lo<x then x≤P.length ∧ ChainContained P lo n (fromEnd (P.getD (x-1) ([],0)).1 3)
    else True

private instance (P : Pat) (lo n x : ℕ) : Decidable (ChainContained P lo n x) := by
  induction n generalizing x with
  | zero=>simp only [ChainContained]; infer_instance
  | succ n ih=>simp only [ChainContained]; split <;> infer_instance

private theorem chain_append {P : Pat} (Q : Pat) (lo n x : ℕ)
    (inside : ChainContained P lo n x) :
    chainXs (P++Q) lo n x=chainXs P lo n x := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    by_cases lt : lo<x
    · simp only [ChainContained,if_pos lt] at inside
      rw [chainXs,if_pos lt,chainXs,if_pos lt,
        List.getD_append _ _ _ _ (by have := inside.1; omega),ih _ inside.2]
    · simp only [chainXs,if_neg lt]

private theorem init_chain_stable (Q : Pat) :
    chainXs (firstInitPrefix++Q) 2 68 68=chainXs firstInitPrefix 2 68 68 :=
  chain_append Q 2 68 68 (by decide)

private theorem fold_suitable_completion_stable {P Q : Pat} (st : Stable P) (hpfx : P<+:Q)
    (positions : List ℕ) (upper : ∀ k∈positions, k<P.length ∧ suitable (P.getD k ([],0)).1=true) :
    positions.foldl (fun q k=>fullcomp q (k+1)) Q=Q := by
  obtain ⟨extra,rfl⟩ := hpfx
  induction positions with
  | nil=>rfl
  | cons k ks ih=>
    obtain ⟨kp,fit⟩ := upper k (by simp)
    let r := P[k]
    have R : (P++extra)[k]?=some r := by
      rw [List.getElem?_append_left kp,List.getElem?_eq_getElem kp]
    have fit' : suitable r.1=true := by rwa [List.getD_eq_getElem _ _ kp] at fit
    have triv := st extra r (List.getElem_mem kp) fit'
    rw [List.foldl_cons,fullcomp_triv R triv]
    exact ih (fun i hi=>upper i (List.mem_cons_of_mem _ hi))

private theorem comp_preserves_prefix {P : Pat} (r : Row × ℕ) (T : List ℕ) :
    P <+: comp (P++[r]) (P.length+1) T := by
  unfold comp
  dsimp only
  split
  · exact List.prefix_append ..
  · simp only [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    have len : (P++[r]).take P.length=P := by simp
    rw [len]
    exact (List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))

private theorem complete_only_last {p P : Pat} {r : Row × ℕ}
    (copy : copied p=some (P++[r])) (st : Stable P) (fit : suitable r.1=true) :
    M p=some (fullcomp (P++[r]) (P.length+1)) := by
  rw [M,copy,Option.map_some]
  simp only [List.length_append,List.length_singleton,List.range_succ,List.reverse_append,
    List.reverse_singleton,List.singleton_append,List.filter_cons]
  have last : (P++[r]).getD P.length ([],0)=r := by
    rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  rw [last,fit,if_pos rfl,List.foldl_cons]
  let k := ((chainXs (P++[r]) (r.1.getD (r.2-1) 0) (r.1.getD r.2 0) (r.1.getD r.2 0)).drop 1).dropLast
  have E : fullcomp (P++[r]) (P.length+1)=comp (P++[r]) (P.length+1) k := by
    simp only [fullcomp,Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,k]
  apply congrArg some
  apply fold_suitable_completion_stable st (E.symm ▸ comp_preserves_prefix r k)
  intro j hj
  have pair := List.mem_filter.mp hj
  have jP : j<P.length := List.mem_range.mp (by simpa only [List.mem_reverse] using pair.1)
  have fit := pair.2
  rw [List.getD_append _ _ _ _ jP] at fit
  exact ⟨jP,fit⟩

private theorem init_eighth_copy (k j : ℕ) (hj : 70≤j) :
    copied (initStemState k [3,5,6,7,68,69] j)=some (initStemPrefix k++[initCompletionRow j]) := by
  let pre := firstInitPrefix.take 5
  let row : Row := [0,1,2,3,5,6,7]
  let mid := firstInitPrefix.drop 6++fixedStemRows [64,65,66,67,68,69] 4 70 k
  have R : firstInitPrefix=pre++[(row,3)]++firstInitPrefix.drop 6 := by decide
  have app : ap row [3,5,6,7,68,69,j,j+1] 4=some (initCompletionRow j).1 := by
    simp (disch := omega) [row,initCompletionRow,ap,apEntry,fromEnd,optMap,List.idxOf,
      List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega
  unfold initStemState initStemPrefix
  rw [R]
  have H := copied_block (pre:=pre) (blk:=[(row,3)]) (mid:=mid) (blk':=[initCompletionRow j])
    (t:=[3,5,6,7,68,69,j,j+1]) (l:=4)
    (by simp) (by simp [fromEnd,pre,firstInitPrefix_length]) (by simp [fromEnd]) (by
      simp only [pre,mid,List.length_take,firstInitPrefix_length,List.length_append,
        List.length_singleton,List.length_drop,fixedStemRows_length]
      omega) (by simp [optMap,app,initCompletionRow])
  simpa only [pre,mid,List.append_assoc,List.cons_append,List.nil_append] using H

/-- Uniform first nontrivial completion in the exposed child family. -/
theorem init_eighth_move (k j : ℕ) (hj : 70≤j) :
    Raw.case (initStemState k [3,5,6,7,68,69] j)=.M ∧
    M (initStemState k [3,5,6,7,68,69] j)=some
      (comp (initStemPrefix k++[initCompletionRow j]) ((initStemPrefix k).length+1) initCompletionEntries) := by
  have cp := init_eighth_copy k j hj
  have kind : Raw.case (initStemState k [3,5,6,7,68,69] j)=.M := by
    rw [Raw.case,if_neg (by simp [initStemState,firstInitPrefix_length,fixedStemRows_length]; omega),
      cp,if_neg (by simp)]
    unfold initStemState
    rw [kind_concat (by simp [firstInitPrefix_length,fixedStemRows_length]; omega)]
    rfl
  refine ⟨kind,?_⟩
  rw [complete_only_last cp (init_stem_prefix_stable k) (by simp [initCompletionRow,suitable])]
  simp only [fullcomp,Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,
    List.getElem?_cons_zero]
  have E : chainXs (initStemPrefix k++[initCompletionRow j]) 2 68 68=
      chainXs firstInitPrefix 2 68 68 := by
    simpa only [initStemPrefix,List.append_assoc] using
      init_chain_stable (fixedStemRows [64,65,66,67,68,69] 4 70 k++[initCompletionRow j])
  change some (comp (initStemPrefix k++[initCompletionRow j]) ((initStemPrefix k).length+1)
    (((chainXs (initStemPrefix k++[initCompletionRow j]) 2 68 68).drop 1).dropLast))=_
  rw [E,initCompletionEntries]

/-- The new explicit frontier after eight transient moves from a
fundamental child of the original first limit. -/
def initChildAfterCompletion (m : ℕ) : Pat :=
  let k := 2^m-1
  let j := 70+k
  let P := initStemPrefix k
  comp (P++[initCompletionRow j]) (P.length+1) initCompletionEntries

theorem init_child_moves_eight (m : ℕ) :
    moves 8 (firstInitPrefix++initChildRows m)=some (initChildAfterCompletion m) := by
  have H := init_first_seven_moves m
  dsimp only at H
  have hop := init_eighth_move (2^m-1) (70+(2^m-1)) (by omega)
  refine moves_append_checked H (n:=1) ?_
  simp only [moves,hop.1,if_true,hop.2,Option.bind_some,initChildAfterCompletion]

theorem init_child_after_completion_length (m : ℕ) :
    (initChildAfterCompletion m).length = 69+2^m+63 := by
  let P := initStemPrefix (2^m-1)
  let r := initCompletionRow (70+(2^m-1))
  have nlen := initCompletionEntries_length
  have p : 0<2^m := by positivity
  have plen : P.length=69+(2^m-1) := by
    simp only [P,initStemPrefix,List.length_append,firstInitPrefix_length,fixedStemRows_length]
  change (comp (P++[r]) (P.length+1) initCompletionEntries).length=_
  unfold comp
  dsimp only
  rw [List.length_insertionSort,nlen,if_neg (by decide : ¬(63:ℕ)=0),Nat.add_sub_cancel,
    List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [List.length_append,List.length_take,List.length_map,List.length_range,List.length_drop,List.length_singleton]
  omega

/-- Rank existence for p_init is equivalent to rank existence for
all the completed children, with the original supremum equation. -/
theorem init_rank_iff_completed_children {α : Ordinal.{0}} :
    HasRankRaw Named.init α ↔
      ∃ f : ℕ→Ordinal.{0}, (∀ m, HasRankRaw (initChildAfterCompletion (m+1)) (f m)) ∧ α=⨆ m, f m := by
  rw [init_rank_iff_stem_children]
  simp only [init_moves_iff (init_child_moves_eight (_+1))]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_eighth_move

#print axioms LogicUnity.Lanes.AstraA6.init_rank_iff_completed_children
