import LogicUnity.Lanes.AstraA.Sibling

namespace LogicUnity.Lanes.AstraA
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- A new ordinary forest after a ranked pattern gives ordinal addition. -/
theorem raw_forest_suffix {R : Pat} {α : O} (h : HasRankRaw (base ++ R) α) (Fst : F) :
    HasRankRaw ((base ++ R) ++ enc Fst 0 ((base ++ R).length+1)) (α + Fst.o) := by
  let p := base ++ R
  let a := p.length+1
  have ha : 3 ≤ a := by simp [a,p,base]
  have aux {x : F} {β : O} (hx : HasRank x β) :
      HasRankRaw (p ++ enc x 0 a) (α+β) := by
    induction hx with
    | nil => simpa [enc] using h
    | @succ i b _ ih =>
      have e : p ++ enc (.snoc i .nil) 0 a = (p ++ enc i 0 a) ++ [nodeRow 0 (a+size i)] := by
        simp [enc,List.append_assoc]
      rw [e,← add_assoc]
      apply HasRankRaw.succ
      · change Raw.case ((base ++ R ++ _) ++ _) = _
        rw [List.append_assoc base R, case_node]; rfl
      · rwa [List.dropLast_concat]
    | @lim i c hc f _ ih =>
      rw [(isNormal_add_right α).map_iSup Ordinal.bddAbove_of_small]
      apply HasRankRaw.lim _ (fun m => p ++ enc (F.E (m+1) (.snoc i c)) 0 a)
      · obtain ⟨X,q,j,hq,he⟩ := enc_last c hc (a+size i) (a+size i+1) (by omega) (by omega)
        have eq : p ++ enc (.snoc i c) 0 a =
            base ++ (R ++ enc i 0 a ++ nodeRow 0 (a+size i) :: X) ++ [nodeRow q j] := by
          simp [p,enc,he,List.append_assoc]
        rw [eq,case_node,if_neg hq.ne']
      · exact fun m => E_enc (m+1) c hc i 0 a p rfl ha (by omega)
      · exact ih
  exact aux (theorem_O Fst)

theorem raw_beyond_sibling (Fst : F) :
    HasRankRaw (sibling ++ enc Fst 0 (sibling.length+1)) (siblingOrdinal + Fst.o) := by
  change HasRankRaw ((base ++ sibling.drop 2) ++ _) _
  exact raw_forest_suffix (R := sibling.drop 2) (by exact raw_rank_sibling) Fst

end LogicUnity.Lanes.AstraA

#print axioms LogicUnity.Lanes.AstraA.raw_forest_suffix
#print axioms LogicUnity.Lanes.AstraA.raw_beyond_sibling
