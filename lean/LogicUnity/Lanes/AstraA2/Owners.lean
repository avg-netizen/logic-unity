import LogicUnity.Lanes.AstraA2.Grow

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA

/-- One child of the common root, with an empty owner, unit, marker and two K siblings. -/
def ownerHead (p j : ℕ) : Pat :=
  [nodeRow p j,([p,j,j+1,j+2],1),([p,j,j+1,j+2,j+3],2),([p,j,j+1,j+2,j+3,j+4],3)]
def ownerBlock (p j : ℕ) := ownerHead p j ++ [(Outer.request p j (j+1) (j+2) (j+4),3)]

private theorem len_owner (p j : ℕ) : (ownerBlock p j).length = 5 := rfl
private theorem bound_owner {p j : ℕ} (hp : 3 ≤ p) (hj : p < j) :
    ∀ r ∈ ownerBlock p j, ∀ v ∈ r.1, v ≤ j+5 := by
  intro r hr v hv
  simp only [ownerBlock,ownerHead,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl|rfl|rfl)|rfl <;> simp [Outer.request,nodeRow,show p ≠ 0 by omega] at hv <;> omega

private theorem owner_map {ψ : ℕ → ℕ} {a d p j : ℕ} (h : Shift ψ a d) (hj : a ≤ j) :
    (ownerBlock p j).map (mapRow ψ) = ownerBlock (ψ p) (j+d) := by
  have H (k : ℕ) : ψ (j+k) = j+d+k := (h.ge _ (by omega)).trans (by omega)
  simp only [ownerBlock,ownerHead,List.map_append,List.map_cons,List.map_nil,mapRow_nodeRow h hj,
    Outer.request]
  simp [mapRow,h.ge j hj,H,Nat.add_assoc]

def ownerLayout (p : ℕ) : Layout where
  floor := max 3 (p+1)
  width := 5
  pos := by decide
  atRow := ownerBlock p
  len j _ := len_owner p j
  bound j h := by
    intro r hr v hv
    simp only [ownerBlock,ownerHead,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    by_cases hp : p = 0 <;> rcases hr with (rfl|rfl|rfl|rfl)|rfl <;> simp [nodeRow,Outer.request,hp] at hv <;> omega
  move a j d h hj := by
    rw [owner_map (shift_sh (by omega : 3 ≤ a)) hj,show sh a d p = p from if_pos (by omega)]

namespace Layout

def withOwner (b : Layout) : Layout where
  floor := max 3 b.floor
  width := b.width+5
  pos := by omega
  atRow a := b.atRow a ++ ownerBlock a (a+b.width)
  len a h := by rw [List.length_append,b.len _ (by omega),len_owner]
  bound a h r hr v hv := by
    rcases List.mem_append.mp hr with h' | h'
    · have := b.bound _ (by omega) r h' v hv; omega
    · have := bound_owner (by omega) (by have := b.pos; omega) r h' v hv; omega
  move a j d h hj := by
    have S := @shift_sh a d (by omega)
    rw [List.map_append,b.move _ _ _ (by omega) hj,owner_map S (by omega),S.ge _ hj,
      show j+b.width+d = j+d+b.width by omega]

private def kForest (n : ℕ) : U5 := .child .nil (.unit .nil (AstraA.markers n))
private theorem kForest_wf (n : ℕ) : Kids5 (kForest n) := .child .nil (.unit .nil (wf_markers n))

private theorem kForest_val {n : ℕ} (hn : 0 < n) : t5 (kForest n) = action n 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (0 : O)+ω^op5 (AstraA.markers (n+1)) 0 = _
  rw [zero_add,op_markers,action,push_zero (calibrates n)]
  exact rung_eps n

private theorem kForest_rows (a j n : ℕ) : enc5 (kForest n) a 0 0 j =
    [nodeRow a j,([a,j,j+1,j+2],1)] ++ enc5 (AstraA.markers n) (j+1) a j (j+2) := by
  simp [kForest,enc5,size5]

private theorem kForest_one (a j : ℕ) : enc5 (kForest 1) a 0 0 j = ownerHead a j := by
  simp [kForest_rows,ownerHead,AstraA.markers,enc5,size5]

private theorem dyadic_action : (⨆ m : ℕ, action (2^(m+1)) 0) = siblingOrdinal := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n => action n 0) _
  · apply Ordinal.iSup_le
    intro n
    exact ((action_strict 0).monotone (show n ≤ 2^(n+1) by
      exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))).trans
        (Ordinal.le_iSup (fun m : ℕ => action (2^(m+1)) 0) n)

theorem adds_withOwner (b : Layout) {δ : O} (hb : b.Adds (ω^δ)) (hf : b.floor ≤ 3) :
    b.withOwner.Adds (ω^(δ+siblingOrdinal)) := by
  intro R α a ha hs hr
  let P := (base ++ R) ++ b.atRow a
  let j := a+b.width
  have h3 : 3 ≤ a := by simp [base] at ha; omega
  have hj : a < j := by dsimp [j]; have := b.pos; omega
  have hlen : P.length+1 = j := by simp [P,j,b.len _ (hf.trans h3)] at *; omega
  have baseRows (n : ℕ) : ((base ++ R) ++ (b.withKids (kForest n)).atRow a) =
      P ++ enc5 (kForest n) a 0 0 j := by simp [P,j,withKids,List.append_assoc]
  have good := ((b.adds_withKids hb hf (kForest_wf 1)) ha hs hr).1
  rw [baseRows,kForest_one] at good
  let request := Outer.request a j (j+1) (j+2) (j+4)
  let image := (P ++ ownerHead a j) ++ [nodeRow (j+2) (j+4)]
  have e : (base ++ R) ++ b.withOwner.atRow a = (P ++ ownerHead a j) ++ [(request,3)] := by
    simp [withOwner,P,request,ownerBlock,j,List.append_assoc]
  rw [e]
  refine ⟨stable_append_unsuitable good (by simp [request,Outer.request,suitable]),?_⟩
  have cp : copied ((P ++ ownerHead a j) ++ [(request,3)]) = some image := by
    let mid : Pat := [([a,j,j+1,j+2],1),([a,j,j+1,j+2,j+3],2),([a,j,j+1,j+2,j+3,j+4],3)]
    have H := Outer.copied_outer (pre := P) (block := [nodeRow a j]) (mid := mid)
      (x := a) (y := j) (c := j+1) (a := j+2) (j := j+4) hj (by omega) (by omega)
      (by omega) hlen (by simp) (by simp [mid]) (by simp [nodeRow,show a ≠ 0 by omega]; omega)
    have map : mapRow (Raw.sub a (j+2) (j+4-j)) (nodeRow a j) = nodeRow (j+2) (j+4) := by
      simp [mapRow,Raw.sub,nodeRow,show a ≠ 0 by omega,show 0 < a by omega,show 1 < a by omega,
        show 2 < a by omega,show ¬ j < a by omega,show j ≠ a by omega,
        show ¬ j+1 < a by omega,show j+1 ≠ a by omega]
    simp only [List.map_cons,List.map_nil,map] at H
    simpa [mid,ownerHead,request,image,List.append_assoc] using H
  have hm := M_of_triv cp (fun r hmem hsu => by
    have H := stable_append_unsuitable good (r := nodeRow (j+2) (j+4)) (by simp [nodeRow,suitable])
    simpa only [List.append_nil] using H [] r hmem hsu)
  have hc : Raw.case ((P ++ ownerHead a j) ++ [(request,3)]) = .M := by
    rw [Raw.case,if_neg (by simp [ownerHead]),cp,if_neg (Option.some_ne_none _),
      kind_concat (by simp [ownerHead])]
    simp [request,Outer.request,show a ≠ 0 by omega]
  apply HasRankRaw.trans hc hm
  · have child (m : ℕ) : E image m = some (P ++ enc5 (kForest (2^m)) a 0 0 j) := by
      change E ((P ++ ownerHead a j) ++ [nodeRow (j+2) (j+4)]) m = _
      rw [← kForest_one,kForest_rows,kForest_rows,E_concat,fromEnd_nodeRow (by omega),← List.append_assoc,
        Eiter_block5 (a0 := j+2) (pre := P ++ [nodeRow a j,([a,j,j+1,j+2],1)])
          (by simp; omega) (by omega) (by omega) (by omega) (by omega),double_markers,one_mul,List.append_assoc]
    rw [← dyadic_action,(isNormal_add_right δ).map_iSup Ordinal.bddAbove_of_small,
      (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
      (isNormal_add_right α).map_iSup Ordinal.bddAbove_of_small]
    apply HasRankRaw.lim _ _ _ (fun m => child (m+1))
    · intro m
      have H := ((b.adds_withKids hb hf (kForest_wf (2^(m+1)))) ha hs hr).2
      rwa [baseRows,kForest_val (Nat.two_pow_pos _)] at H
    · dsimp only [image,P]
      rw [List.append_assoc base R,List.append_assoc base (R ++ _),case_node,if_neg (by omega)]

end Layout
end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.Layout.adds_withOwner
