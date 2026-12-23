import LogicUnity.CrossRepo.DotRankWidthCompressionColumns
import LogicUnity.CrossRepo.RawStableFrontier
import LogicUnity.CrossRepo.RawCompletionPrefix

namespace LogicUnity.CrossRepo.DotRankWidthCompressionPrune
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableFrontier
open LogicUnity.Lanes.AstraA2 RawCompletionPrefix RawCompletionLocality
open DotRankWidthCompressionColumns

def liveNames (P : Pat) (r : Row×ℕ) : Row :=
  (spanRows P r).flatMap Prod.fst

private theorem map_success {α β : Type} {f g : α→Option β} {xs : List α} {ys : List β}
    (H : optMap f xs=some ys)
    (K : ∀ x∈xs,∀ y,f x=some y → g x=some y) : optMap g xs=some ys := by
  induction xs generalizing ys with
  | nil => simpa [optMap] using H
  | cons x xs IH =>
    cases E : f x <;> cases F : optMap f xs <;> simp [optMap,E,F] at H
    rename_i y zs
    subst ys
    have G := K x (by simp) y E
    have J := IH F (fun x X y Y=>K x (List.mem_cons_of_mem _ X) y Y)
    simp [optMap,G,J]

theorem same_span {P : Pat} {r s : Row×ℕ}
    (V : RowAt (P.length+1) r) (L : 0<cutLo r)
    (C₁ : cutLo s=cutLo r) (C₂ : cutHi s=cutHi r) :
    spanRows (P++[r]) r=spanRows (P++[s]) s := by
  have B := cuts V
  have E₁ : (spanRows (P++[r]) r).length = cutHi r-cutLo r :=
    span_length L (by simp;omega)
  have E₂ : (spanRows (P++[s]) s).length = cutHi r-cutLo r := by
    rw [span_length (by simpa [C₁] using L) (by simp [C₂];omega),C₁,C₂]
  apply List.ext_getElem (E₁.trans E₂.symm)
  intro j J K
  obtain ⟨I,F⟩ := span_get j J
  obtain ⟨I',G⟩ := span_get j K
  have Z : cutLo r-1+j < P.length := by omega
  rw [F,G,List.getElem_append_left Z]
  have W : cutLo s-1+j=cutLo r-1+j := by rw [C₁]
  rw [List.getElem_append_left (by rw [W];exact Z)]
  congr 1
  exact W.symm

/-- Delete only pairs whose source name never occurs in the actual donor.
The same physical copied suffix is produced, including its exact row data. -/
theorem selected_copy {P Q : Pat} {A : Pairs} {J : Row}
    (VP : Valid P) (N : 2≤A.length) (T : J.length≤2)
    (V : RowAt (P.length+1) (rig A J (P.length+1)))
    (H : copied (P++[rig A J (P.length+1)])=some Q) :
    let r := rig A J (P.length+1)
    let live := liveNames (P++[r]) r
    let s := rig (selectPairs A live) J (P.length+1)
    copied (P++[s])=some Q := by
  dsimp
  let r := rig A J (P.length+1)
  let live := liveNames (P++[r]) r
  let s := rig (selectPairs A live) J (P.length+1)
  change copied (P++[r])=some Q at H
  change copied (P++[s])=some Q
  have U : RowAt (P.length+1) s := selected_row N T V
  have C : cutLo s=cutLo r ∧ cutHi s=cutHi r := selected_cuts N
  have Len := VP.base_len
  have H' : copiedWith (P++[r]) r.1 r.2=some Q := by
    obtain ⟨a,b⟩ := r
    rwa [copied_concat (by omega)] at H
  change (if r.1.length<r.2+2 ∨ cutLo r<1 then none else
    (optMap (remap r) (spanRows (P++[r]) r)).map (P++[r]).dropLast.append)=some Q at H'
  split at H'
  · contradiction
  rename_i Guard
  have L : 0<cutLo r := by omega
  obtain ⟨D,E,F⟩ := Option.map_eq_some_iff.mp H'
  have Eq : spanRows (P++[r]) r=spanRows (P++[s]) s := same_span V L C.1 C.2
  have Transfer : ∀ t∈spanRows (P++[r]) r,∀ z, remap r t=some z → remap s t=some z := by
    intro t M z Z
    obtain ⟨out,W,G⟩ := Option.map_eq_some_iff.mp Z
    have Safe : ¬(r.1.length<r.2+2 ∨ cutLo r=0) := by have := V.step_fits;omega
    have Safe' : ¬(s.1.length<s.2+2 ∨ cutLo s=0) := by have := U.step_fits;omega
    change ap t.1 r.1 r.2=some out at W
    change (if r.1.length<r.2+2 ∨ cutLo r=0 then none else optMap (apEntry r.1 r.2) t.1)=some out at W
    rw [if_neg Safe] at W
    have K : optMap (apEntry s.1 s.2) t.1=some out := by
      apply map_success W
      intro x X y Y
      have X' : x∈live := List.mem_flatMap.mpr ⟨t,M,X⟩
      exact selected_entry N T V X' Y
    have Z' : ap t.1 s.1 s.2=some out := by
      change (if s.1.length<s.2+2 ∨ cutLo s=0 then none else optMap (apEntry s.1 s.2) t.1)=some out
      rw [if_neg Safe',K]
    exact Option.map_eq_some_iff.mpr ⟨out,Z',G⟩
  have Map := map_success E Transfer
  have Hs : copiedWith (P++[s]) s.1 s.2=some Q := by
    change (if s.1.length<s.2+2 ∨ cutLo s<1 then none else
      (optMap (remap s) (spanRows (P++[s]) s)).map (P++[s]).dropLast.append)=some Q
    rw [if_neg (by have := U.step_fits;omega),←Eq,Map,Option.map_some]
    simpa only [List.dropLast_concat] using congrArg some F
  obtain ⟨a,b⟩ := s
  rw [copied_concat (by omega)]
  exact Hs

theorem high_case_M {P Q : Pat} {r : Row×ℕ} (V : Valid P) (A : 3≤r.1.headD 0)
    (C : copied (P++[r])=some Q) : case (P++[r])=.M := by
  have N := V.base_len
  have HH : r.1.take 3≠[0,1,2] := by
    intro E
    have D := congrArg (fun t : Row=>t.headD 0) E
    cases F : r.1 with
    | nil => simp [F] at D A
    | cons x xs => simp [F] at D A; omega
  unfold case
  rw [if_neg (by simp;omega),C,if_neg (by simp)]
  obtain ⟨a,b⟩ := r
  rw [kind_concat (by omega)]
  simp [HH]

theorem selected_rank {P Q : Pat} {A : Pairs} {J : Row} {b : Ordinal.{0}}
    (VP : Valid P) (N : 2≤A.length) (T : J.length≤2)
    (V : RowAt (P.length+1) (rig A J (P.length+1)))
    (High : 3≤(rig A J (P.length+1)).1.headD 0)
    (H : copied (P++[rig A J (P.length+1)])=some Q) :
    let r := rig A J (P.length+1)
    let live := liveNames (P++[r]) r
    let s := rig (selectPairs A live) J (P.length+1)
    HasRankRaw (P++[r]) b ↔ HasRankRaw (P++[s]) b := by
  dsimp
  let r := rig A J (P.length+1)
  let live := liveNames (P++[r]) r
  let s := rig (selectPairs A live) J (P.length+1)
  change HasRankRaw (P++[r]) b ↔ HasRankRaw (P++[s]) b
  have C : copied (P++[s])=some Q := selected_copy VP N T V H
  have K : case (P++[r])=.M := high_case_M VP High H
  have K' : case (P++[s])=.M := high_case_M VP (High.trans (selected_head (live:=live) V)) C
  have M : M (P++[r])=M (P++[s]) := by unfold M;rw [H,C]
  constructor
  · intro R
    cases R with
    | zero E | del E _ | succ E _ | lim _ _ E _ _ => simp [K] at E
    | trans _ E R => exact .trans K' (M ▸ E) R
  · intro R
    cases R with
    | zero E | del E _ | succ E _ | lim _ _ E _ _ => simp [K'] at E
    | trans _ E R => exact .trans K (M.symm ▸ E) R

#print axioms same_span
#print axioms selected_copy
#print axioms selected_rank
end LogicUnity.CrossRepo.DotRankWidthCompressionPrune
