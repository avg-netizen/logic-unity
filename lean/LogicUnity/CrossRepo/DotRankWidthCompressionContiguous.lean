import LogicUnity.CrossRepo.DotRankWidthCompressionFamily

namespace LogicUnity.CrossRepo.DotRankWidthCompressionContiguous
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableCopy
open LogicUnity.Lanes.AstraA2 RawFrozenSuffixCopy
open DotRankWidthCompressionFamily

def row (a n l : ℕ) : Row×ℕ := (List.range' a n,l)

private theorem rangeD {a n i : ℕ} (H : i<n) :
    (List.range' a n).getD i 0=a+i := by
  rw [List.getD_eq_getElem _ _ (by simpa using H)]
  simp

theorem cuts_eq {a n l : ℕ} (L : 0<l) (F : l+3≤n) :
    cutLo (row a n l)=a+(n-(l+2)) ∧ cutHi (row a n l)=a+(n-(l+1)) := by
  constructor <;> simp only [cutLo,cutHi,row,fromEnd,List.length_range'] <;>
    rw [rangeD (by omega)]

theorem contiguous_entry {a n l x : ℕ} (L : 0<l) (F : l+3≤n)
    (X : x≤cutHi (row a n l)) :
    apEntry (row a n l).1 l x=some (if x<a then x else x+l) := by
  have C := cuts_eq (a:=a) L F
  have HP : (row a n l).1.headD 0=a := by
    rw [head_getD]
    exact rangeD (by omega)
  have HI : fromEnd (row a n l).1 (l+1)=a+(n-(l+1)) := C.2
  have LO : fromEnd (row a n l).1 (l+2)=a+(n-(l+2)) := C.1
  have OW : fromEnd (row a n l).1 2=a+(n-2) := by
    simp only [row,fromEnd,List.length_range']
    rw [rangeD (by omega)]
  change x≤fromEnd (row a n l).1 (l+1) at X
  unfold apEntry
  rw [if_neg (not_lt.mpr X),HP]
  by_cases B : x<a
  · simp only [if_pos B]
  rw [if_neg B,if_neg B,LO,OW]
  by_cases T : x<a+(n-(l+2))
  · rw [if_pos T]
    have I : x-a<(row a n l).1.length := by simp [row];omega
    have E : (row a n l).1[x-a]=x := by
      change (List.range' a n)[x-a]=x
      simp
      omega
    have M : x∈(row a n l).1 := E ▸ List.getElem_mem I
    have N : (row a n l).1.Nodup := (show Increasing (row a n l).1 from List.pairwise_lt_range').nodup
    have Z : (row a n l).1.idxOf x=x-a := by
      have G := N.idxOf_getElem (x-a) I
      rwa [E] at G
    rw [if_pos M,Z]
    change some ((List.range' a n).getD (x-a+l) 0)=some (x+l)
    rw [rangeD (by omega)]
    congr 1;omega
  · rw [if_neg T]
    congr 1;omega

theorem link_image {a n l : ℕ} (A : 3≤a) (L : 0<l) (F : l+3≤n) :
    remap (row a n l) (link (cutLo (row a n l))) =
      some (link (a+(n-2))) := by
  have C := cuts_eq (a:=a) L F
  have H0 : 0 ≤ cutHi (row a n l) := Nat.zero_le _
  have H1 : 1 ≤ cutHi (row a n l) := by rw [C.2];omega
  have H2 : 2 ≤ cutHi (row a n l) := by rw [C.2];omega
  have H3 : cutLo (row a n l)-1 ≤ cutHi (row a n l) := by rw [C.1,C.2];omega
  have H4 : cutLo (row a n l) ≤ cutHi (row a n l) := by rw [C.1,C.2];omega
  have H5 : cutLo (row a n l)+1 ≤ cutHi (row a n l) := by rw [C.1,C.2];omega
  have H6 : a≤cutLo (row a n l)-1 := by rw [C.1];omega
  have X0 := contiguous_entry L F H0
  have X1 := contiguous_entry L F H1
  have X2 := contiguous_entry L F H2
  have X3 := contiguous_entry L F H3
  have X4 := contiguous_entry L F H4
  have X5 := contiguous_entry L F H5
  unfold remap ap
  have D : ¬((row a n l).1.length < (row a n l).2+2 ∨ fromEnd (row a n l).1 ((row a n l).2+2)=0) := by
    change ¬((row a n l).1.length<l+2 ∨ cutLo (row a n l)=0)
    rw [C.1]
    simp [row]
    omega
  rw [if_neg D]
  change (optMap (apEntry (row a n l).1 l)
    [0,1,2,cutLo (row a n l)-1,cutLo (row a n l),cutLo (row a n l)+1]).map (fun t=>(t,3)) = _
  rw [optMap,optMap,optMap,optMap,optMap,optMap,optMap,X0,X1,X2,X3,X4,X5]
  simp only [if_pos (show 0<a by omega),if_pos (show 1<a by omega),
    if_pos (show 2<a by omega),if_neg (show ¬cutLo (row a n l)-1<a by omega),
    if_neg (show ¬cutLo (row a n l)<a by omega),
    if_neg (show ¬cutLo (row a n l)+1<a by omega),Option.map_some]
  simp only [link,C.1]
  simp only [Option.some.injEq,Prod.mk.injEq,List.cons.injEq,and_true,true_and]
  omega

/-- A contiguous arbitrary-width terminal row over a copied single
link normalizes in one real M call to the immediate predecessor link.
No exact register serialization is required at the rank level. -/
theorem contiguous_move {P : Pat} {a n l : ℕ}
    (V : Valid P) (S : Stable P) (A : 3≤a) (L : 0<l) (F : l+3≤n)
    (Own : a+(n-2)=P.length+1)
    (Span : spanRows (P++[row a n l]) (row a n l)=[link (cutLo (row a n l))]) :
    case (P++[row a n l])=.M ∧
    M (P++[row a n l])=some (P++[link (P.length+1)]) := by
  have B := V.base_len
  have C := cuts_eq (a:=a) L F
  have cp : copied (P++[row a n l])=some (P++[link (P.length+1)]) := by
    rw [show row a n l=(List.range' a n,l) by rfl,copied_concat (by omega)]
    change (if (row a n l).1.length<(row a n l).2+2 ∨ cutLo (row a n l)<1 then none else
      (optMap (remap (row a n l)) (spanRows (P++[row a n l]) (row a n l))).map
      ((P++[row a n l]).dropLast++·))=_
    rw [if_neg (by change ¬((row a n l).1.length<l+2 ∨ cutLo (row a n l)<1);rw [C.1];simp [row];omega),Span]
    simp only [optMap,link_image A L F,Own,List.dropLast_concat,Option.map_some]
  constructor
  · unfold case
    rw [if_neg (by simp;omega),cp,if_neg (by simp),row,kind_concat (by omega)]
    have HH : (List.range' a n).take 3 ≠ [0,1,2] := by
      intro E
      have G := congrArg (fun r : Row=>r.headD 0) E
      obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
      simp [List.range'_succ] at G
      omega
    simp [HH]
  · rw [M,cp,Option.map_some]
    have G := stable_append_unsuitable S (r:=link (P.length+1)) (by simp [link,suitable])
    have E := finish_before_cut (D:=[]) G (is:=schedule (P++[link (P.length+1)])) (fun _=>schedule_hit)
    simpa only [List.append_nil,finish,schedule] using congrArg some E

theorem contiguous_rank {P : Pat} {a n l : ℕ} {b : Ordinal.{0}}
    (V : Valid P) (S : Stable P) (A : 3≤a) (L : 0<l) (F : l+3≤n)
    (Own : a+(n-2)=P.length+1)
    (Span : spanRows (P++[row a n l]) (row a n l)=[link (cutLo (row a n l))]) :
    HasRankRaw (P++[row a n l]) b ↔ HasRankRaw (P++[link (P.length+1)]) b := by
  obtain ⟨K,M⟩ := contiguous_move V S A L F Own Span
  constructor
  · intro R
    cases R with
    | zero E | del E _ | succ E _ | lim _ _ E _ _ => simp [K] at E
    | trans _ E R => exact (Option.some.inj (E.symm.trans M)) ▸ R
  · exact HasRankRaw.trans K M

#print axioms contiguous_entry
#print axioms link_image
#print axioms contiguous_move
#print axioms contiguous_rank
end LogicUnity.CrossRepo.DotRankWidthCompressionContiguous
