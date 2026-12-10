import LogicUnity.Lanes.AstraA2.Suffix

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA

def startBlock (a : ℕ) : Pat :=
  [nodeRow 0 a,nodeRow a (a+1),([a,a+1,a+2,a+3],1)]

def headBlock (a : ℕ) := startBlock a ++ enc5 (markers 1) (a+2) a (a+1) (a+3)
def siblingBlock (a : ℕ) := headBlock a ++ [nodeRow (a+3) (a+5)]
def doubleBlock (a : ℕ) := headBlock a ++ [(Outer.request a (a+1) (a+2) (a+3) (a+5),3)]

theorem graft_placed (P : Pat) (l : U5) (a : ℕ) (ha : P.length+1 = a) :
    graft P (placed l) = (P ++ startBlock a) ++ enc5 l (a+2) a (a+1) (a+3) := by
  subst a
  simp [graft,placed,place5,enc5,size5,startBlock,List.append_assoc]

theorem rank_siblingBlock {R : Pat} {α : O} (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) α)
    {a : ℕ} (ha : (base ++ R).length+1 = a) :
    HasRankRaw ((base ++ R) ++ siblingBlock a) (α+siblingOrdinal) := by
  let P := base ++ R
  have h3 : 3 ≤ a := by simp [base] at ha; omega
  have child (m : ℕ) : E (P ++ siblingBlock a) m = some (graft P (placed (markers (2^m)))) := by
    rw [graft_placed P _ a ha]
    unfold siblingBlock headBlock
    rw [← List.append_assoc, E_concat,fromEnd_nodeRow (by omega),← List.append_assoc,
      Eiter_block5 (pre := P ++ startBlock a) (by simp [startBlock]; exact ha)
        (by omega) (by omega) (by omega) (by omega), double_markers,one_mul]
  let f := fun m : ℕ => action (2^(m+1)) 0
  have sup : (⨆ m, f m) = siblingOrdinal := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n => action n 0) _
    · apply Ordinal.iSup_le
      intro n
      exact ((action_strict 0).monotone (show n ≤ 2^(n+1) by
        exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))).trans
          (Ordinal.le_iSup f n)
  rw [← sup,(isNormal_add_right α).map_iSup Ordinal.bddAbove_of_small]
  apply HasRankRaw.lim _ (fun m => graft P (placed (markers (2^(m+1)))))
  · unfold siblingBlock
    rw [← List.append_assoc,List.append_assoc base R,case_node,if_neg (by omega)]
  · exact fun m => child (m+1)
  · intro m
    have ht := top_placed (wf_markers (2^(m+1)))
    have e := hasRankRaw_unique (raw_theorem_J5 ht) (raw_rank_action (Nat.two_pow_pos (m+1)))
    simpa only [f,← e] using rank_graft hs hr ht

theorem stable_append_unsuitable {P : Pat} (hs : Stable P) {r : Row × ℕ} (hu : suitable r.1 = false) :
    Stable (P ++ [r]) := by
  intro t z hz hsu
  rcases List.mem_append.mp hz with hm | hm
  · rw [List.append_assoc]
    exact hs _ _ hm hsu
  · obtain rfl := List.mem_singleton.mp hm
    simp [hu] at hsu

theorem stable_head {R : Pat} (hs : Stable (base ++ R)) {a : ℕ} (ha : (base ++ R).length+1 = a) :
    Stable ((base ++ R) ++ headBlock a) := by
  rw [headBlock,← List.append_assoc,← graft_placed _ _ a ha]
  exact stable_graft hs (top_placed (wf_markers 1))

theorem stable_double {R : Pat} (hs : Stable (base ++ R)) {a : ℕ} (ha : (base ++ R).length+1 = a) :
    Stable ((base ++ R) ++ doubleBlock a) := by
  rw [doubleBlock,← List.append_assoc]
  exact stable_append_unsuitable (stable_head hs ha) (by simp [Outer.request,suitable])

theorem M_doubleBlock {R : Pat} (hs : Stable (base ++ R)) {a : ℕ} (ha : (base ++ R).length+1 = a) :
    M ((base ++ R) ++ doubleBlock a) = some ((base ++ R) ++ siblingBlock a) := by
  let P := base ++ R
  have h3 : 3 ≤ a := by simp [base] at ha; omega
  let mid : Pat := [([a,a+1,a+2,a+3],1),([a,a+1,a+2,a+3,a+4],2),
    ([a,a+1,a+2,a+3,a+4,a+5],3)]
  have he : P ++ headBlock a = ((P ++ [nodeRow 0 a]) ++ [nodeRow a (a+1)]) ++ mid := by
    simp [headBlock,startBlock,mid,enc5,AstraA.markers,size5,List.append_assoc]
  have cp := Outer.copied_outer (pre := P ++ [nodeRow 0 a]) (block := [nodeRow a (a+1)]) (mid := mid)
    (x := a) (y := a+1) (c := a+2) (a := a+3) (j := a+5)
    (by omega) (by omega) (by omega) (by omega) (by simp; exact ha)
    (by simp) (by simp [mid]) (by simp [nodeRow,show a ≠ 0 by omega]; omega)
  have rename : mapRow (Raw.sub a (a+3) (a+5-(a+1))) (nodeRow a (a+1)) = nodeRow (a+3) (a+5) := by
    simp [mapRow,Raw.sub,nodeRow,show a ≠ 0 by omega,show 1 < a by omega,show 2 < a by omega,
      show 0 < a by omega,show ¬ a+1+1 < a by omega,show a+1+1 ≠ a by omega]
  change M (P ++ doubleBlock a) = some (P ++ siblingBlock a)
  simp only [doubleBlock,siblingBlock,← List.append_assoc]
  apply M_of_triv
  · simpa only [he,List.map_cons,List.map_nil,rename] using cp
  · intro z hz hsu
    have h := stable_append_unsuitable (stable_head hs ha)
      (r := nodeRow (a+3) (a+5)) (by simp [nodeRow,suitable])
    simpa [P] using h [] z hz hsu

theorem rank_doubleBlock {R : Pat} {α : O} (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) α)
    {a : ℕ} (ha : (base ++ R).length+1 = a) :
    HasRankRaw ((base ++ R) ++ doubleBlock a) (α+siblingOrdinal) := by
  have hm := M_doubleBlock hs ha
  apply HasRankRaw.trans _ hm (rank_siblingBlock hs hr ha)
  have cp : copied ((base ++ R) ++ doubleBlock a) ≠ none := by
    intro e; rw [M,e] at hm; contradiction
  rw [Raw.case,if_neg (by simp [base,doubleBlock]),if_neg cp,doubleBlock,← List.append_assoc,
    kind_concat (by simp [base])]
  simp [Outer.request,show a ≠ 0 by omega]

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.rank_siblingBlock
#print axioms LogicUnity.Lanes.AstraA2.M_doubleBlock
#print axioms LogicUnity.Lanes.AstraA2.rank_doubleBlock
