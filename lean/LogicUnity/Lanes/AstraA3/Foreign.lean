import LogicUnity.Lanes.AstraA3.ChildBlock

namespace LogicUnity.Lanes.AstraA3.Foreign
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

abbrev Entry := Row × ℕ

def C (a : ℕ) : Entry := ([a,a+1,a+2,a+3],1)
def T (a : ℕ) : Entry := ([a,a+1,a+2,a+3,a+4],2)
def K (a : ℕ) : Entry := ([a,a+1,a+2,a+3,a+4,a+5],3)
def foreign (a : ℕ) : Entry := ([a,a+1,a+2,a+3,a+4,a+5],2)
def short₁ (a : ℕ) := C (a+2)
def oddRow (a : ℕ) : Entry := ([a,a+1,a+3,a+4,a+5],2)
def longRow (a : ℕ) : Entry := ([a,a+1,a+2,a+3,a+4,a+5,a+6],3)
def short₂ (a : ℕ) := C (a+3)
def outerK (a : ℕ) : Entry := ([a,a+1,a+2,a+4,a+5,a+6],3)

private theorem single {pre mid : Pat} {src req out : Entry}
    (hmin : 2 ≤ pre.length)
    (lo : fromEnd req.1 (req.2+2) = pre.length+1)
    (hi : fromEnd req.1 (req.2+1) = pre.length+2)
    (hl : req.2+2 ≤ req.1.length)
    (h : ap src.1 req.1 req.2 = some out.1) (hs : out.2 = src.2) :
    copied (pre ++ [src] ++ mid ++ [req]) = some (pre ++ [src] ++ mid ++ [out]) := by
  apply copied_block hl lo.symm (by rw [hi,lo]; simp) (by simp; omega)
  simp [optMap,h,← hs]

theorem ap_first (a : ℕ) (ha : 3 ≤ a) : ap (C a).1 (foreign a).1 2 = some (short₁ a).1 := by
  have hb : (a == a+1) = false := beq_eq_false_iff_ne.2 (by omega)
  simp (disch := omega) [hb,C,foreign,short₁,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,show a ≠ 0 by omega,Nat.add_assoc]
  omega

theorem ap_second (a : ℕ) (ha : 3 ≤ a) : ap (T a).1 (short₁ a).1 1 = some (oddRow a).1 := by
  simp (disch := omega) [C,T,short₁,oddRow,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,show a ≠ 0 by omega,Nat.add_assoc]
  omega

theorem ap_third (a : ℕ) (ha : 3 ≤ a) : ap (C a).1 (longRow a).1 3 = some (short₂ a).1 := by
  have hb : (a == a+1) = false := beq_eq_false_iff_ne.2 (by omega)
  simp (disch := omega) [hb,C,longRow,short₂,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,show a ≠ 0 by omega,Nat.add_assoc]
  omega

theorem ap_fourth (a : ℕ) (ha : 3 ≤ a) : ap (K a).1 (short₂ a).1 1 = some (outerK a).1 := by
  simp (disch := omega) [C,K,short₂,outerK,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,show a ≠ 0 by omega,Nat.add_assoc]
  omega

theorem ap_fifth (a : ℕ) (ha : 3 ≤ a) :
    ap (nodeRow a (a+1)).1 (outerK a).1 3 = some (nodeRow (a+4) (a+5)).1 := by
  simp (disch := omega) [show 0 < a by omega,show 1 < a by omega,show 2 < a by omega,
    nodeRow,outerK,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,show a ≠ 0 by omega,Nat.add_assoc]; omega

private theorem fold_triv {q : Pat} (ks : List ℕ)
    (h : ∀ k ∈ ks, ∃ r, q[k]? = some r ∧ Triv q r) :
    ks.foldl (fun acc k => fullcomp acc (k+1)) q = q := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨r,hr,ht⟩ := h k (by simp)
    simp only [List.foldl_cons,fullcomp_triv hr ht]
    exact ih (fun j hj => h j (by simp [hj]))

/-- A single nontrivial completion at the very last row of the copied image. -/
private theorem complete_last {p P out : Pat} {r : Entry} (cp : copied p = some (P ++ [r]))
    (s : suitable r.1 = true) (hc : fullcomp (P ++ [r]) (P.length+1) = P ++ out) (hs : Stable P) :
    M p = some (P ++ out) := by
  unfold M
  rw [cp]
  change some (((List.range (P ++ [r]).length).reverse.filter _).foldl _ _) = _
  rw [List.length_append,List.length_singleton,List.range_succ,List.reverse_append]
  change some ((((P.length :: (List.range P.length).reverse).filter _).foldl _ _)) = _
  have last : suitable (((P ++ [r]).getD P.length ([],0)).1) = true := by simpa using s
  simp only [List.filter_cons,last,if_true,List.foldl_cons,hc]
  congr 1
  apply fold_triv
  intro k hk
  rw [List.mem_filter,List.mem_reverse,List.mem_range] at hk
  have lt := hk.1
  let z := P[k]
  have mem : z ∈ P := List.getElem_mem ..
  have he : (P ++ [r]).getD k ([],0) = z := by
    simp [z,List.getD_eq_getElem?_getD,List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
  exact ⟨z,by simp [z,List.getElem?_append_left lt,List.getElem?_eq_getElem lt],hs out z mem (he ▸ hk.2)⟩

theorem flat_stable {R : Pat} {a : ℕ} (ha : (base ++ R).length+1 = a) (hs : Stable (base ++ R)) :
    Stable ((base ++ R) ++ flatStart a) := by
  let c := Cursor.mk R emptyRegs
  have hc : Placed .roots .nil c := by
    refine ⟨?_,by simp,by simp,by simp,by simp⟩
    have h := c.start_ge
    change 0 < c.start ∧ 0 < c.start ∧ 0 < c.start ∧ 0 < c.start; omega
  have H := (flatTerm 0).stable hc hs
  rw [Cursor.read_eq,flat_emit] at H
  simpa only [c,Cursor.start,Cursor.front,ha,CopyChild.heads,List.append_nil] using H

/-- The only completion in the five moves inserts the unit address a+2.
The chain under the copied odd row is a+3, a+2, a+1. -/
theorem odd_completion {P : Pat} {a : ℕ} (hlen : P.length+1 = a) :
    let S := P ++ flatStart a
    fullcomp (S ++ [oddRow a]) (S.length+1) = S ++ [K a,longRow a] := by
  let S := P ++ flatStart a
  let q := S ++ [oddRow a]
  have gt : q.getD (a+3-1) ([],0) = T a := by
    change ((P ++ flatStart a) ++ [oddRow a]).getD _ _ = _
    have H := getD_len (P ++ [nodeRow 0 a,nodeRow a (a+1),C a]) (T a) [oddRow a]
      ([],0) (n := a+3-1) (by simp; omega)
    simpa [flatStart,C,T,List.append_assoc] using H
  have gc : q.getD (a+2-1) ([],0) = C a := by
    have H := getD_len (P ++ [nodeRow 0 a,nodeRow a (a+1)]) (C a) [T a,oddRow a]
      ([],0) (n := a+2-1) (by simp; omega)
    simpa [q,S,flatStart,C,T,List.append_assoc] using H
  have chain : chainXs q (a+1) (a+3) (a+3) = [a+3,a+2,a+1] := by
    rw [chainXs,if_pos (by omega),gt]
    change (a+3) :: chainXs q (a+1) (a+2) (a+2) = _
    rw [chainXs,if_pos (by omega),gc]
    change (a+3) :: (a+2) :: chainXs q (a+1) (a+1) (a+1) = _
    rw [chainXs_stop _ (lt_irrefl _)]
  have last : q[S.length]? = some (oddRow a) := by simp [q]
  change fullcomp q (S.length+1) = _
  simp only [fullcomp,Nat.add_sub_cancel,last]
  change comp q (S.length+1) ((chainXs q (a+1) (a+3) (a+3)).drop 1).dropLast = _
  rw [chain]
  change comp q (S.length+1) [a+2] = _
  simp only [comp,Nat.add_sub_cancel,List.insertionSort,last]
  have tk : q.take S.length = S := by simp [q]
  have dr : q.drop (S.length+1) = [] := by simp [q]
  have len : S.length = a+3 := by simp [S,flatStart]; omega
  change q.take S.length ++ _ ++ _ ++ (q.drop (S.length+1)).map _ = _
  rw [tk,dr,len]
  simp [S,K,longRow,oddRow,List.range',Nat.add_assoc,List.append_assoc]

private theorem case_request {P : Pat} {r : Entry} {q : Pat} (hlen : 2 ≤ P.length)
    (hm : M (P ++ [r]) = some q) (hk : r.1.take 3 ≠ [0,1,2]) :
    Raw.case (P ++ [r]) = .M := by
  have hc : copied (P ++ [r]) ≠ none := by intro h; rw [M,h] at hm; contradiction
  rw [Raw.case,if_neg (by simp; omega),if_neg hc,kind_concat (by omega)]
  simp [hk]

private theorem no_completion {p q : Pat} (h : copied p = some q) (s : Stable q) : M p = some q :=
  M_of_triv h (fun r hr hs => by simpa using s [] r hr hs)

/-- The cut at the shifted foreign row evaluates inside every stable prefix,
with the original index supplied by the prefix length. -/
theorem foreign_moves {R : Pat} {a : ℕ} (ha : (base ++ R).length+1 = a) (hs : Stable (base ++ R)) :
    moves 5 (((base ++ R) ++ flatStart a) ++ [foreign a]) = some ((base ++ R) ++ childBlock a) := by
  let P := base ++ R
  let S := P ++ flatStart a
  have plen : P.length+1 = a := ha
  have pmin : 2 ≤ P.length := by simp [P,base]
  have h3 : 3 ≤ a := by omega
  have smin : 2 ≤ S.length := by simp [S,flatStart]
  have st : Stable S := flat_stable ha hs
  have sk := stable_append_unsuitable st (r := K a) (by simp [K,suitable])
  have c₀ : copied (S ++ [foreign a]) = some (S ++ [short₁ a]) := by
    have H := @single (P ++ [nodeRow 0 a,nodeRow a (a+1)]) [T a] (C a) (foreign a) (short₁ a)
      (by simp) (by change a+2 = _; simp; omega) (by change a+3 = _; simp; omega)
      (by change 4 ≤ 6; decide) (ap_first a h3) rfl
    simpa [S,flatStart,C,T,List.append_assoc] using H
  have m₀ := no_completion c₀ (stable_append_unsuitable st (by simp [short₁,C,suitable]))
  have c₁ : copied (S ++ [short₁ a]) = some (S ++ [oddRow a]) := by
    have H := @single (P ++ [nodeRow 0 a,nodeRow a (a+1),C a]) [] (T a) (short₁ a) (oddRow a)
      (by simp) (by change a+3 = _; simp; omega) (by change a+4 = _; simp; omega)
      (by change 3 ≤ 4; decide) (ap_second a h3) rfl
    simpa [S,flatStart,C,T,List.append_assoc] using H
  have m₁ := complete_last c₁ (by simp [oddRow,suitable]) (odd_completion plen) st
  have c₂ : copied ((S ++ [K a]) ++ [longRow a]) = some ((S ++ [K a]) ++ [short₂ a]) := by
    have H := @single (P ++ [nodeRow 0 a,nodeRow a (a+1)]) [T a,K a] (C a) (longRow a) (short₂ a)
      (by simp) (by change a+2 = _; simp; omega) (by change a+3 = _; simp; omega)
      (by change 5 ≤ 7; decide) (ap_third a h3) rfl
    simpa [S,flatStart,C,T,List.append_assoc] using H
  have m₂ := no_completion c₂ (stable_append_unsuitable sk (by simp [short₂,C,suitable]))
  have c₃ : copied ((S ++ [K a]) ++ [short₂ a]) = some ((S ++ [K a]) ++ [outerK a]) := by
    have H := @single S [] (K a) (short₂ a) (outerK a) smin
      (by change a+4 = _; simp [S,flatStart]; omega) (by change a+5 = _; simp [S,flatStart]; omega)
      (by change 3 ≤ 4; decide) (ap_fourth a h3) rfl
    simpa only [List.append_nil] using H
  have m₃ := no_completion c₃ (stable_append_unsuitable sk (by simp [outerK,suitable]))
  have c₄ : copied ((S ++ [K a]) ++ [outerK a]) =
      some ((S ++ [K a]) ++ [nodeRow (a+4) (a+5)]) := by
    have H := @single (P ++ [nodeRow 0 a]) [C a,T a,K a] (nodeRow a (a+1)) (outerK a)
      (nodeRow (a+4) (a+5)) (by simp; omega) (by change a+1 = _; simp; omega)
      (by change a+2 = _; simp; omega) (by change 5 ≤ 6; decide) (ap_fifth a h3)
      (by simp [nodeRow,show a ≠ 0 by omega])
    simpa [S,flatStart,C,T,List.append_assoc] using H
  have m₄ := no_completion c₄ (stable_append_unsuitable sk (by simp [nodeRow,suitable]))
  have kmin : 2 ≤ (S ++ [K a]).length := by simp; omega
  have e₀ := case_request smin m₀ (by simp [foreign,show a ≠ 0 by omega])
  have e₁ := case_request smin m₁ (by simp [short₁,C])
  have e₂ := case_request kmin m₂ (by simp [longRow,show a ≠ 0 by omega])
  have e₃ := case_request kmin m₃ (by simp [short₂,C])
  have e₄ := case_request kmin m₄ (by simp [outerK,show a ≠ 0 by omega])
  change moves 5 (S ++ [foreign a]) = _
  have m₁' : M (S ++ [short₁ a]) = some ((S ++ [K a]) ++ [longRow a]) := by
    simpa only [List.append_assoc,List.singleton_append] using m₁
  simp only [moves,e₀,m₀,e₁,m₁',e₂,m₂,e₃,m₃,e₄,m₄,if_true,Option.bind_some]
  simp [P,S,childBlock_rows,CopyChild.heads,K,List.append_assoc]

end LogicUnity.Lanes.AstraA3.Foreign

#print axioms LogicUnity.Lanes.AstraA3.Foreign.ap_first
#print axioms LogicUnity.Lanes.AstraA3.Foreign.ap_fifth
#print axioms LogicUnity.Lanes.AstraA3.Foreign.flat_stable

#print axioms LogicUnity.Lanes.AstraA3.Foreign.foreign_moves
