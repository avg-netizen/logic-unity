import LogicUnity.CrossRepo.RawPointerWords
import LogicUnity.CrossRepo.RawCompletionConfluence

/-! Completeness does not make ordinary M copying affine:
one four-entry terminal can recreate arbitrarily many
nonempty completion chains in a complete tape. -/
namespace LogicUnity.CrossRepo.RawMCompletionGrowth

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawPointerWords RawNodeProjection
open LogicUnity.CrossRepo.RawCompletionPrefix RawNormalizationReduction RawStableSweep
open LogicUnity.CrossRepo.RawPersistentPrefix RawOrderedCopy

def roots (k : ℕ) : Pat := encode (List.replicate k 0)

def sourceTape (k : ℕ) : Pat := roots k++[([2,3,k+3,k+4],1)]

def copiedRows (k : ℕ) : Pat :=
  (List.range k).map (fun j=>([0,1,3,k+3+j,k+4+j],2))

def copiedTape (k : ℕ) : Pat := roots k++copiedRows k

theorem roots_len (k : ℕ) : (roots k).length=k+2 := by simp [roots,enc_len]

theorem roots_valid (k : ℕ) : Valid (roots k) :=
  encode_valid_iff.mpr (fun j h=>.inl (by simp))

theorem roots_stable (k : ℕ) : Stable (roots k) :=
  pure_stable (roots_valid k) (encode_pure (fun j h=>.inl (by simp)))

theorem roots_rows (k : ℕ) :
    roots k=base++(List.range k).map (fun j=>nodeRow 0 (3+j)) := by
  unfold roots encode
  congr 1
  apply List.ext_getElem (by simp [nodes_len])
  intro j left right
  have fit : j<(List.replicate k 0).length := by simpa only [nodes_len] using left
  rw [nodes_entry fit,List.getElem_map,List.getElem_range,List.getElem_replicate]

theorem source_valid {k : ℕ} (nz : 0< k) : Valid (sourceTape k) := by
  have v := roots_valid k
  refine ⟨v.starts.trans (List.prefix_append ..),?_⟩
  intro i fit
  have c : (sourceTape k).length=k+3 := by simp [sourceTape,roots_len,Nat.add_assoc]
  by_cases early : i<(roots k).length
  · have e : (roots k)[i]=(sourceTape k)[i] := (List.prefix_append ..).getElem early
    exact e ▸ v.rows i early
  · have iK : i=k+2 := by rw [roots_len] at early; omega
    have last : (sourceTape k)[i]=(([2,3,k+3,k+4],1) : Row×ℕ) := by
      have e : (sourceTape k)[i]?=some ([2,3,k+3,k+4],1) := by
        unfold sourceTape
        rw [List.getElem?_append_right (Nat.le_of_not_gt early),roots_len,iK,Nat.sub_self]
        rfl
      exact Option.some.inj ((List.getElem?_eq_getElem fit).symm.trans e)
    rw [last,show i+1=k+3 by omega]
    refine ⟨?_,by simp,by simp [fromEnd],by simp [fromEnd],by simp [StepAllowed]⟩
    simp [Increasing,List.pairwise_cons]
    omega

theorem source_stable (k : ℕ) : Stable (sourceTape k) := by
  intro D r mem suit
  rcases List.mem_append.mp mem with earlier|last
  · simpa only [sourceTape,List.append_assoc] using roots_stable k ([([2,3,k+3,k+4],1)]++D) r earlier suit
  · obtain rfl := List.mem_singleton.mp last
    simp [suitable] at suit

theorem copy_root {k j : ℕ} (fit : j< k) :
    ap (nodeRow 0 (3+j)).1 [2,3,k+3,k+4] 1=
      some [0,1,3,k+3+j,k+4+j] := by
  have l0 : ¬k+3<0 := by omega
  have l1 : ¬k+3<1 := by omega
  have l2 : ¬k+3<2 := by omega
  have l3 : ¬k+3<3+j := by omega
  have l4 : ¬k+3<3+j+1 := by omega
  have hh : ¬3+j<2 := by omega
  have hh' : ¬3+j+1<2 := by omega
  have gg : ¬3+j<3 := by omega
  have gg' : ¬3+j+1<3 := by omega
  simp [nodeRow,ap,fromEnd,optMap,apEntry,l0,l1,l2,l3,l4,hh,hh',gg,gg']
  omega

theorem copies_exact (k : ℕ) : copied (sourceTape k)=some (copiedTape k) := by
  rw [sourceTape,copied_concat (by rw [roots_len]; omega)]
  unfold copiedWith
  simp only [List.length_cons,List.length_nil,show ¬((4:ℕ)<1+2 ∨
    fromEnd [2,3,k+3,k+4] (1+2)<1) by simp [fromEnd],if_false,
    show fromEnd [2,3,k+3,k+4] (1+2)=3 by simp [fromEnd],
    show fromEnd [2,3,k+3,k+4] (1+1)=k+3 by simp [fromEnd],
    Nat.add_sub_cancel,List.dropLast_concat,copiedTape]
  have drop : ((roots k++[([2,3,k+3,k+4],1)]).drop (3-1)).take k=
      (List.range k).map (fun j=>nodeRow 0 (3+j)) := by
    let A := (List.range k).map (fun j=>nodeRow 0 (3+j))
    rw [roots_rows]
    simp only [List.append_assoc,show (3:ℕ)-1=base.length by decide,List.drop_left]
    change (A++[([2,3,k+3,k+4],1)]).take k=A
    rw [show k=A.length by simp [A],List.take_left]
  rw [drop]
  have map : optMap (fun r : Row×ℕ=>(ap r.1 [2,3,k+3,k+4] 1).map (fun s=>(s,r.2)))
      ((List.range k).map (fun j=>nodeRow 0 (3+j)))=some (copiedRows k) := by
    let f (r : Row×ℕ) := ([0,1,3,k+3+(fromEnd r.1 2-3),k+4+(fromEnd r.1 2-3)],2)
    have a := optMap_eq_map (f:=fun r : Row×ℕ=>(ap r.1 [2,3,k+3,k+4] 1).map (fun s=>(s,r.2))) (g:=f) (l:=(List.range k).map (fun j=>nodeRow 0 (3+j)))
      (by
        intro r mem
        obtain ⟨j,jk,rfl⟩ := List.mem_map.mp mem
        rw [copy_root (List.mem_range.mp jk)]
        simp [f,nodeRow,fromEnd])
    rw [a]
    congr 1
    simp [copiedRows,List.map_map,f,nodeRow,fromEnd]
  rw [map,Option.map_some]
  rfl

theorem inserted_at_copies {k j : ℕ} (nz : 0< k) (fit : j< k) :
    let row := ([0,1,3,k+3+j,k+4+j],2)
    inserted (copiedTape k) (gapLo row) (gapHi row)=[2] := by
  intro row
  have rPref : roots 1<+:roots k := by
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨nodes 4 (List.replicate k 0),?_⟩
      change (base++[nodeRow 0 3])++nodes 4 (List.replicate k 0)=
        base++(nodeRow 0 3::nodes 4 (List.replicate k 0))
      simp only [List.append_assoc,List.singleton_append]
  have pref : roots 1<+:copiedTape k := rPref.trans (List.prefix_append ..)
  change inserted (copiedTape k) 1 3=[2]
  rw [←inserted_prefix (roots_valid 1) pref (by rw [roots_len])]
  decide

theorem terminal_is_M {k : ℕ} (nz : 0< k) : case (sourceTape k)=.M := by
  unfold case
  rw [if_neg (by simp [sourceTape,roots_len]),copies_exact,if_neg (by simp)]
  rw [sourceTape,kind_concat (by rw [roots_len]; omega)]
  simp

theorem exact_boundary {k : ℕ} (nz : 0< k) :
    Valid (sourceTape k) ∧ Stable (sourceTape k) ∧ case (sourceTape k)=.M ∧
      (∀ j (fit : j< k),
        ∃ i : ℕ, ∃ inside : i<(copiedTape k).length,
          i=k+2+j ∧ suitable (copiedTape k)[i].1=true ∧
          inserted (copiedTape k) (gapLo (copiedTape k)[i]) (gapHi (copiedTape k)[i])=[2]) := by
  refine ⟨source_valid nz,source_stable k,terminal_is_M nz,?_⟩
  intro j fit
  let i := k+2+j
  have inside : i<(copiedTape k).length := by simp [i,copiedTape,copiedRows,roots_len]; omega
  have row : (copiedTape k)[i]=(([0,1,3,k+3+j,k+4+j],2) : Row×ℕ) := by
    have e : (copiedTape k)[i]?=some ([0,1,3,k+3+j,k+4+j],2) := by
      unfold copiedTape
      rw [List.getElem?_append_right (by rw [roots_len]; dsimp [i]; omega),roots_len]
      simp only [i,Nat.add_sub_cancel_left,copiedRows,List.getElem?_map,List.getElem?_range,fit,
        Option.map_some]
    exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans e)
  refine ⟨i,inside,rfl,?_,?_⟩
  · rw [row]
    simp [suitable]
  · rw [row]
    exact inserted_at_copies nz fit

end LogicUnity.CrossRepo.RawMCompletionGrowth

#print axioms LogicUnity.CrossRepo.RawMCompletionGrowth.exact_boundary
