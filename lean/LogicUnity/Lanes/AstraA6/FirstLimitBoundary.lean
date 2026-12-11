import LogicUnity.Lanes.AstraA6.FirstLimitHeader

/-! The two initial moves and the final move around the translated BO trace. -/

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA.Relocation

private theorem paired_shift_eq (n : ℕ) :
    copiedPrefix (2*n+5) (PairMoves.history n) ++ (PairMoves.history n).map (shift (2*n+5)) =
      headerShift (2*n+5) (head n) (paired n) := by
  simp [headerShift,head,paired_history,base,copiedPrefix,anchor,owner,root,child,
    unitRow,shift,nodeRow,List.append_assoc,show 1 + (2*n+5) = 2*n+6 by omega,
    show 0 + (2*n+5) = 2*n+5 by omega,
    Nat.add_comm]

theorem pair_boundary (n : ℕ) :
    let c := 2*n+5
    let x := PairMoves.history n
    let mid := anchor c x ++ [longLast c]
    let translated := headerShift c (head n) (paired n)
    Raw.case (paired (n+1)) = .M ∧ M (paired (n+1)) = some mid ∧
      Raw.case mid = .M ∧ M mid = some translated := by
  simpa only [paired, Nat.add_comm 5 (2*n), paired_shift_eq] using PairMoves.pair_moves n

theorem pair_boundary_copies (n : ℕ) :
    let c := 2*n+5
    let x := PairMoves.history n
    copied (paired (n+1)) = some (owner c x ++ [oddLast c]) ∧
      copied (anchor c x ++ [longLast c]) = some (headerShift c (head n) (paired n)) := by
  obtain ⟨hlen,_,hb⟩ := PairMoves.history_info n
  rw [Nat.add_comm 5 (2*n)] at hlen hb
  have first_eq : paired (n+1) = owner (2*n+5) (PairMoves.history n) ++ [start (2*n+5)] := by
    simp [paired,PairMoves.history,LogicUnity.Lanes.AstraA.Named.prefix4,
      LogicUnity.Lanes.AstraA.Named.pairs,LogicUnity.Lanes.AstraA.Named.pair,owner,root,nodeRow,start,
      List.append_assoc,Nat.add_comm]
  dsimp only
  rw [first_eq,← paired_shift_eq]
  exact ⟨PairMoves.first_copy (by omega) hlen, PairMoves.second_copy (by omega) hlen hb⟩

private theorem final_copy {c a : ℕ} (hc : 3 ≤ c) {pre mid : Pat} (hlen : pre.length = c) :
    let h := ([0,1,2,c,c+1,c+2],3)
    let t := ([c,c+1,c+2,a+c+4,a+c+5,a+c+6],3)
    let out := ([0,1,2,a+c+4,a+c+5,a+c+6],3)
    copied (pre ++ [h] ++ mid ++ [t]) = some (pre ++ [h] ++ mid ++ [out]) := by
  dsimp only
  apply copied_block (by simp) (by simp [hlen,fromEnd]) (by simp [fromEnd])
    (by simp [hlen]; omega)
  have ap_eq : ap [0,1,2,c,c+1,c+2] [c,c+1,c+2,a+c+4,a+c+5,a+c+6] 3 =
      some [0,1,2,a+c+4,a+c+5,a+c+6] := by
    simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
      List.getElem?_cons_zero, show 0<c by omega, show 1<c by omega, show 2<c by omega,
      show a+c+5+(c+2)-(c+1) = a+c+6 by omega]
  simp [optMap,ap_eq]

private theorem case_final {c a : ℕ} (hc : 3 ≤ c) {pre mid : Pat} (hlen : pre.length = c) :
    Raw.case (pre ++ [([0,1,2,c,c+1,c+2],3)] ++ mid ++
      [([c,c+1,c+2,a+c+4,a+c+5,a+c+6],3)]) = .M := by
  have hcopy := final_copy (a := a) (mid := mid) hc hlen
  rw [Raw.case,if_neg (by simp [hlen]; omega),hcopy,if_neg (by simp),
    kind_concat (by simp [hlen]; omega)]
  simp [show c ≠ 0 by omega]

theorem headerShift_firstLimit_rows (n : ℕ) :
    let c := 2*(n+1)+5
    let a := (n+1)*(n+1+4)
    ∃ pre mid : Pat, pre.length = c ∧
      headerShift c (head (n+1)) (L (n+1)) = pre ++ [([0,1,2,c,c+1,c+2],3)] ++ mid ++
        [([c,c+1,c+2,a+c+4,a+c+5,a+c+6],3)] ∧
      L (n+2) = pre ++ [([0,1,2,c,c+1,c+2],3)] ++ mid ++
        [([0,1,2,a+c+4,a+c+5,a+c+6],3)] := by
  let c := 2*(n+1)+5
  let a := (n+1)*(n+1+4)
  obtain ⟨xs,hxs⟩ := L_base_tail n
  rw [lastTwo_eq_tailPair] at hxs
  change L (n+1) = base ++ xs ++ tailPair a at hxs
  let pre := paired (n+1) ++ [nodeRow 0 c]
  let mid := (([([0,1,2,3],1)] ++ xs).map (relRow c false)) ++
    [([a+c,a+c+1,a+c+2,a+c+3,a+c+4,a+c+5],3)]
  have hlen : pre.length = c := by simp [pre,c,paired_length]
  have hh : head (n+1) = pre ++ [([0,1,2,c,c+1,c+2],3)] := by
    simp [head,pre,c,nodeRow,List.append_assoc,Nat.add_assoc]
  have hin : headerShift c (head (n+1)) (L (n+1)) = pre ++ [([0,1,2,c,c+1,c+2],3)] ++ mid ++
      [([c,c+1,c+2,a+c+4,a+c+5,a+c+6],3)] := by
    rw [hh,hxs]
    simp [headerShift,mid,base,tailPair,relRow_false,List.append_assoc,Nat.add_right_comm,
      show 1+c = c+1 by omega, show 2+c = c+2 by omega]
  have hout : L (n+2) = pre ++ [([0,1,2,c,c+1,c+2],3)] ++ mid ++
      [([0,1,2,a+c+4,a+c+5,a+c+6],3)] := by
    rw [L_next,hh,hxs,rel_base_tailPair]
    simp [mid,tailPair,List.append_assoc,c]
  exact ⟨pre,mid,hlen,hin,hout⟩

/-- The final copy restores the original three base entries and produces the next limit. -/
theorem headerShift_firstLimit_copy (n : ℕ) :
    let p := headerShift (2*(n+1)+5) (head (n+1)) (L (n+1))
    Raw.case p = .M ∧ copied p = some (L (n+2)) := by
  dsimp only
  obtain ⟨pre,mid,hlen,hin,hout⟩ := headerShift_firstLimit_rows n
  rw [hin,hout]
  exact ⟨case_final (by omega) hlen, final_copy (by omega) hlen⟩

/-- The translated terminal limit takes exactly one further transient move. -/
theorem moves_headerShift_firstLimit (n : ℕ) :
    moves 1 (headerShift (2*(n+1)+5) (head (n+1)) (L (n+1))) = some (L (n+2)) := by
  obtain ⟨hc, hcopy⟩ := headerShift_firstLimit_copy n
  have hm := M_of_triv hcopy (fun r hr hs => by simpa using L_stable (n+1) [] r hr hs)
  simp only [moves,hc,if_true,hm,Option.bind_some]

end LogicUnity.Lanes.AstraA6
