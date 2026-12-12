import LogicUnity.Lanes.AstraA6.RawReplayFastPath

/-! Slice-backed completion rows use one source and one sorted
chain. Expanding their arrays recovers the literal Raw.comp rows. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

structure PackedCompletionData where
  source : Array ℕ
  sortedChain : Array ℕ
  split : ℕ
  address : ℕ

structure PackedCompletionRow where
  backing : PackedCompletionData
  chainCount : ℕ
  ownCount : ℕ
  step : ℕ

def PackedCompletionRow.expand (r : PackedCompletionRow) : Row × ℕ :=
  (r.backing.source.toList.take r.backing.split ++
    r.backing.sortedChain.toList.take r.chainCount ++
    (r.backing.source.toList.drop r.backing.split).dropLast ++
    List.range' r.backing.address r.ownCount,r.step)

def packedCompletionRows (i l : ℕ) (s T : List ℕ) : List PackedCompletionRow :=
  let T := T.insertionSort (· ≤ ·)
  let d := PackedCompletionData.mk s.toArray T.toArray l (i+1)
  (List.range T.length).map (fun r=>⟨d,r+1,r+1,l+r+1⟩) ++ [⟨d,T.length,T.length+1,l+T.length⟩]

theorem packedCompletionRows_expand (i l : ℕ) (s T : List ℕ) :
    (packedCompletionRows i l s T).map PackedCompletionRow.expand =
      let T := T.insertionSort (· ≤ ·)
      (List.range T.length).map (fun r =>
        (s.take l ++ T.take (r+1) ++ (s.drop l).dropLast ++ List.range' (i+1) (r+1),l+r+1)) ++
      [(s.take l ++ T ++ (s.drop l).dropLast ++ List.range' (i+1) (T.length+1),l+T.length)] := by
  simp [packedCompletionRows,PackedCompletionRow.expand,List.map_map,Function.comp_def]

theorem raw_comp_with_packed_rows {p : Pat} {i l : ℕ} {s T : List ℕ}
    (lookup : p[i-1]?=some (s,l)) (ne : T≠[]) :
    comp p i T = p.take (i-1) ++
      (packedCompletionRows i l s T).map PackedCompletionRow.expand ++
      (p.drop i).map (fun r=>(r.1.map (fun x=>if i<x then x+T.length else x),r.2)) := by
  have L : (T.insertionSort (·≤·)).length=T.length := by simp
  have nz : T.length≠0 := fun e=>ne (List.length_eq_zero_iff.mp e)
  rw [packedCompletionRows_expand]
  simp only [comp,lookup,L,if_neg nz,List.append_assoc]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.raw_comp_with_packed_rows
