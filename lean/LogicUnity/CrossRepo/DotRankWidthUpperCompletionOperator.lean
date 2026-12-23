import LogicUnity.CrossRepo.DotRankWidthUpperScriptCompare
import LogicUnity.CrossRepo.RawAffineProjection

namespace LogicUnity.CrossRepo.DotRankWidthUpperCompletionOperator
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawAffineProjection
open PointerCover.Stack Script
open DotRankWidthUpperScriptCompare (read_external pushLetters pushLetters_cons)
open Ordinal
open scoped Ordinal
noncomputable section

def evenFace (r : Row×ℕ) (i : ℕ) (T : Row) (k : ℕ) : Row×ℕ :=
  (completedCore r (T.take (k+1))++List.range' (i+1) (k+1),r.2+k+1)

def lastFace (r : Row×ℕ) (i : ℕ) (T : Row) : Row×ℕ :=
  (completedCore r T++List.range' (i+1) (T.length+1),r.2+T.length)

private theorem core_width {r : Row×ℕ} (L : r.1.length=2*r.2+1) (T : Row) :
    (completedCore r T).length=2*r.2+T.length := by
  simp [completedCore,L,Nat.min_eq_left (by omega : r.2≤2*r.2+1)]
  omega

private theorem even_width {r : Row×ℕ} (L : r.1.length=2*r.2+1) {i : ℕ}
    {T : Row} {k : ℕ} (K : k<T.length) :
    (evenFace r i T k).1.length=2*r.2+2*(k+1) := by
  simp only [evenFace,List.length_append,List.length_range',core_width L,List.length_take,
    Nat.min_eq_left (by omega : k+1≤T.length)]
  omega

private theorem last_width {r : Row×ℕ} (L : r.1.length=2*r.2+1) {i : ℕ}
    {T : Row} : (lastFace r i T).1.length=2*r.2+2*T.length+1 := by
  simp only [lastFace,List.length_append,List.length_range',core_width L]
  omega

private theorem core_gap {r : Row×ℕ} (L : r.1.length=2*r.2+1) (B : 2≤r.2)
    (T Z : Row) :
    (completedCore r T++Z).getD (r.2-1) 0=gapLo r := by
  rw [List.getD_append _ _ _ _ (by rw [core_width L];omega)]
  unfold completedCore gapLo
  rw [List.append_assoc,List.getD_append _ _ _ _ (by simp [L];omega)]
  have K : r.2-1<(r.1.take r.2).length := by simp [L];omega
  rw [List.getD_eq_getElem _ _ K,List.getElem_take,List.getD_eq_getElem _ _ (by omega)]

private theorem core_entry {r : Row×ℕ} (L : r.1.length=2*r.2+1)
    {T : Row} {j : ℕ} (J : j<T.length) (Z : Row) :
    (completedCore r T++Z).getD (r.2+j) 0=T[j] := by
  rw [List.getD_append _ _ _ _ (by rw [core_width L];omega)]
  unfold completedCore
  rw [List.append_assoc]
  have K : (r.1.take r.2).length=r.2 := List.length_take_of_le (by omega)
  rw [List.getD_append_right _ _ _ _ (by rw [K];omega),K,Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ J,List.getD_eq_getElem _ _ J]

theorem even_cut_zero {r : Row×ℕ} (L : r.1.length=2*r.2+1)
    (B : 2≤r.2) {i : ℕ} {T : Row} (N : 0<T.length) :
    cutLo (evenFace r i T 0)=gapLo r := by
  unfold cutLo fromEnd
  rw [even_width L N,show (evenFace r i T 0).2=r.2+1 by rfl,
    show 2*r.2+2*(0+1)-(r.2+1+2)=r.2-1 by omega]
  exact core_gap L B _ _

theorem even_cut_succ {r : Row×ℕ} (L : r.1.length=2*r.2+1) (B : 2≤r.2)
    {i : ℕ} {T : Row} {k : ℕ} (K : k+1<T.length) :
    cutLo (evenFace r i T (k+1))=T[k]'(by omega) := by
  unfold cutLo fromEnd
  rw [even_width L K,show (evenFace r i T (k+1)).2=r.2+(k+1)+1 by rfl,
    show 2*r.2+2*(k+1+1)-(r.2+(k+1)+1+2)=r.2+k by omega]
  have J : k<(T.take (k+2)).length := by simp;omega
  exact (core_entry L J _).trans (List.getElem_take (h:=J))

theorem last_cut_zero {r : Row×ℕ} (L : r.1.length=2*r.2+1)
    (B : 2≤r.2) {i : ℕ} :
    cutLo (lastFace r i [])=gapLo r := by
  unfold cutLo fromEnd
  rw [last_width L,show (lastFace r i []).2=r.2 by rfl,
    show 2*r.2+2*([].length)+1-(r.2+2)=r.2-1 by simp;omega]
  exact core_gap L B _ _

theorem last_cut_pos {r : Row×ℕ} (L : r.1.length=2*r.2+1)
    (B : 2≤r.2) {i : ℕ} {T : Row} (N : 0<T.length) :
    cutLo (lastFace r i T)=T[T.length-1]'(by omega) := by
  unfold cutLo fromEnd
  rw [last_width L,show (lastFace r i T).2=r.2+T.length by rfl,
    show 2*r.2+2*T.length+1-(r.2+T.length+2)=r.2+(T.length-1) by omega]
  exact core_entry L (by omega) _

/-- The full cut-address word of a completed row is exactly its old
lower gap coordinate followed by the actual requests, at any arity. -/
theorem completed_cut_word {i : ℕ} {r : Row×ℕ} (U : RowAt i r) (A : suitable r.1=true)
    (T : Row) : (compBlock r i T).map cutLo=gapLo r::T := by
  obtain ⟨L,B⟩ := suitable_size U A
  apply List.ext_getElem
  · simp [comp_block_length]
  · intro j I J
    rw [List.getElem_map]
    have K : j<T.length+1 := by simpa [comp_block_length] using I
    change cutLo (((List.range T.length).map (evenFace r i T)++[lastFace r i T])[j]'(by simp; omega))=(gapLo r::T)[j]
    by_cases E : j<T.length
    · rw [List.getElem_append_left (by simpa using E),List.getElem_map,List.getElem_range]
      cases j with
      | zero => exact even_cut_zero L B E
      | succ k => exact even_cut_succ L B E
    · have F : j=T.length := by omega
      subst j
      have Z := List.getElem_of_append (l:=((List.range T.length).map (evenFace r i T)++[lastFace r i T]))
        (l₁:=(List.range T.length).map (evenFace r i T)) (i:=T.length) rfl (by simp)
      rw [Z]
      cases T with
      | nil => exact last_cut_zero L B
      | cons x xs =>
        simpa only [List.length_cons,Nat.add_sub_cancel,List.getElem_cons_succ] using
          (last_cut_pos (i:=i) L B (T:=x::xs) (by simp))

private theorem wide_shadow (r : Row×ℕ) (H : 6<r.1.length) :
    shadowAddress r=if 3≤cutLo r then cutLo r else 0 := by
  unfold shadowAddress
  split
  · rename_i T
    change 3≤fromEnd r.1 3 ∧ r=nodeRow (fromEnd r.1 3) (fromEnd r.1 2) at T
    have E : (nodeRow (fromEnd r.1 3) (fromEnd r.1 2)).1.length≤6 := by
      unfold nodeRow;split <;> simp
    exact False.elim ((not_le_of_gt H) (T.2.symm ▸ E))
  · rfl

def gate (x : ℕ) := if 3≤x then x else 0

private theorem tail_wide {i : ℕ} {r : Row×ℕ} (U : RowAt i r) (A : suitable r.1=true)
    {T : Row} {j : ℕ} (J : j<(compBlock r i T).length) (P : 0<j) :
    6<((compBlock r i T)[j]).1.length := by
  obtain ⟨L,B⟩ := suitable_size U A
  have K : j<T.length+1 := by simpa [comp_block_length] using J
  change 6<(((List.range T.length).map (evenFace r i T)++[lastFace r i T])[j]'(by simp;omega)).1.length
  by_cases E : j<T.length
  · rw [List.getElem_append_left (by simpa using E),List.getElem_map,List.getElem_range,even_width L E]
    omega
  · have F : j=T.length := by omega
    subst j
    have Z := List.getElem_of_append (l:=((List.range T.length).map (evenFace r i T)++[lastFace r i T]))
      (l₁:=(List.range T.length).map (evenFace r i T)) (i:=T.length) rfl (by simp)
    rw [Z,last_width L]
    omega

private theorem shadow_earlier {x : ℕ} {r : Row×ℕ} (U : RowAt x r) (X : 0<x) :
    shadowAddress r<x := by
  unfold shadowAddress
  split
  · have H := fromEnd_strict U.increasing (by decide : 0<2) (by decide : 2<3) U.nontrivial
    exact U.own ▸ H
  · split
    · exact (cuts U).1.trans_le (cuts U).2
    · exact X

/-- The whole completed family's pure shadow is an external word.
Only its first face can take the exceptional short forest-node
selector; every remaining face points at its corresponding request. -/
theorem completed_shadow_word {i : ℕ} {r : Row×ℕ} (U : RowAt i r) (A : suitable r.1=true)
    {T : Row} (O : Increasing T) (F : ∀ t∈T,gapLo r<t ∧ t<gapHi r) :
    ∃ p < i, (compBlock r i T).map shadowAddress=p::T.map gate := by
  have Z : 0<(compBlock r i T).length := by simp [comp_block_length]
  let p := shadowAddress (compBlock r i T)[0]
  have V := comp_block_at U A O F 0 Z
  have I : 0 < i := by have := (gap_bounds U A).2.1;omega
  have P : p < i := by simpa [p] using (shadow_earlier V (by omega))
  refine ⟨p,P,?_⟩
  have C := completed_cut_word U A T
  apply List.ext_getElem
  · simp [comp_block_length]
  · intro j J K
    rw [List.getElem_map]
    cases j with
    | zero => rfl
    | succ k =>
      have L : k+1<(compBlock r i T).length := by simpa using J
      have E := congrArg (fun w : Row=>w[k+1]?) C
      have H : k<T.length := by simpa [comp_block_length] using L
      simp only [List.getElem?_map,List.getElem?_eq_getElem L,Option.map_some,
        List.getElem?_cons_succ,List.getElem?_eq_getElem H,Option.some.injEq] at E
      rw [wide_shadow _ (tail_wide U A L (by omega))]
      simp only [List.getElem_cons_succ,List.getElem_map]
      change gate _=gate _
      rw [E]

private theorem eval_pushLetters {X : Type 1} [PartialOrder X] [Flow X] (ρ : ℕ→X)
    (s : Script) (w : List ℕ) :
    eval ρ (pushLetters s w)=(w.map ρ).foldl Flow.cat (eval ρ s) := by
  induction w generalizing s with
  | nil => rfl
  | cons p w IH =>
    rw [DotRankWidthUpperScriptCompare.pushLetters_cons,IH]
    rfl

/-- A completely filled row contributes a flat ordered fold of the
earlier context's values, not a new internal loop in the shadow compiler. -/
theorem completed_shadow_operator {X : Type 1} [PartialOrder X] [Flow X]
    {i : ℕ} {r : Row×ℕ} (U : RowAt i r) (A : suitable r.1=true)
    {T : Row} (O : Increasing T) (F : ∀ t∈T,gapLo r<t ∧ t<gapHi r) (ρ : ℕ→X) :
    ∃ p < i, out ρ i ((compBlock r i T).map shadowAddress)=
      (T.map (ρ ∘ gate)).foldl Flow.cat (ρ p) := by
  obtain ⟨p,P,E⟩ := completed_shadow_word U A O F
  have I : ∀ t∈T.map gate,t < i := by
    intro t H
    obtain ⟨q,Q,rfl⟩ := List.mem_map.mp H
    have L := (F q Q).2.trans (gap_bounds U A).2.1
    unfold gate
    split <;> omega
  refine ⟨p,P,?_⟩
  rw [E]
  unfold out
  rw [read_external i p _ I,eval_pushLetters,List.map_map]
  rfl

#print axioms completed_cut_word
#print axioms completed_shadow_word
#print axioms completed_shadow_operator
end
end LogicUnity.CrossRepo.DotRankWidthUpperCompletionOperator
