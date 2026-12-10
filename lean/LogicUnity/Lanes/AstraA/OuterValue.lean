import LogicUnity.Lanes.AstraA.Outer
import LogicUnity.Lanes.AstraA.Pending

namespace LogicUnity.Lanes.AstraA.OuterValue
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5

def leaves (n : ℕ) := rep5 n .nil .nil

def inner (p q : ℕ) : U5 := .unit (leaves q) (.tr .nil (.child .nil (leaves p)))
def result (p q : ℕ) : U5 := place5 (.unit (leaves p) (.tr .nil (.child .nil (inner p q))))

def middle (p q : ℕ) : Pat :=
  let c := 5+size5 (leaves p)
  let t := c+1
  let z := t+1
  let d := z+1+size5 (leaves q)
  [([3,4,c,c+1],1), ([3,4,c,t,t+1],2), nodeRow t z] ++ enc5 (leaves q) z t 0 (z+1) ++
    [([t,z,d,d+1],1), ([t,z,d,d+1,d+2],2)]

/-- The outer and inner owners have p and q earlier leaves respectively.
The terminal request is written on the outer triple. -/
def pattern (p q : ℕ) : Pat :=
  let c := 5+size5 (leaves p)
  let d := c+3+size5 (leaves q)
  (base ++ [nodeRow 0 3]) ++ (nodeRow 3 4 :: enc5 (leaves p) 4 3 0 5) ++ middle p q ++
    [(Outer.request 3 4 c (d+1) (d+2),3)]

private theorem wf_leaves : ∀ n, Wf5 (leaves n)
  | 0 => .nil
  | n+1 => .child (wf_leaves n) .nil

theorem raw_to_result (p q : ℕ) : HasRankRaw (pattern p q) (t5 (result p q)) := by
  let c := 5+size5 (leaves p)
  let d := c+3+size5 (leaves q)
  apply Outer.rank_after_outer (pre := base ++ [nodeRow 0 3]) (mid := middle p q)
    (i := leaves p) (x := 3) (y := 4) (c := c) (a := d+1) (j := d+2)
    (by decide) (by decide) rfl (by dsimp [d]; omega) (by omega) rfl
  · exact .child .nil (.child .nil (.unit (wf_leaves p)
      (.tr .nil (.child .nil (.unit (wf_leaves q) (.tr .nil (.child .nil (wf_leaves p))))))))
  · simp [c,d,middle,result,inner,pat5,place5,enc5,size5,List.append_assoc,Nat.add_assoc]

private theorem t_leaves (n : ℕ) : t5 (leaves n) = (n : O) := by
  rw [leaves,t5_rep5]
  change (0 : O) + ω ^ (0 : O) * n = _
  simp

private theorem dd_finite {i : O} (hl : IsSuccLimit i) (n : ℕ) :
    DD i n = veblen i 0 := by
  have H := (DD_main i).2 hl (n : O)
  rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit hl)] at H
  have small : (n : O) < veblen i 0 := (natCast_lt_omega0 n).trans_le
    ((omega0_le_of_isSuccLimit hl).trans (left_le_veblen i 0))
  refine H.unique ⟨⟨small,fun j hj => veblen_veblen_of_lt hj 0⟩,?_⟩
  rintro z ⟨_,hz⟩
  obtain ⟨a,rfl⟩ := (mem_range_veblen hl.ne_bot).2 hz
  exact veblen_le_veblen_iff_right.2 zero_le

private theorem eps {a : O} (ha : 0 < a) : ω ^ veblen a 0 = veblen a 0 := by
  have e := veblen_veblen_of_lt ha (0 : O)
  rwa [veblen_zero_apply] at e

noncomputable def innerValue (p : ℕ) : O := veblen (ω ^ ω ^ (p : O)) 0

theorem rank_outer_leaves (p q : ℕ) : HasRankRaw (pattern p q) (veblen (innerValue p) 0) := by
  have h := raw_to_result p q
  have c : t5 (inner p q) = innerValue p := by
    change MH (fun t : O => t + ω ^ t) (ω ^ ((0 : O) + ω ^ t5 (leaves p))) (t5 (leaves q)) = _
    rw [zero_add,MH_start,t_leaves,t_leaves]
    exact dd_finite (isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne') q
  have fix : ω ^ innerValue p = innerValue p := eps (opow_pos _ omega0_pos)
  have pos : 0 < innerValue p := veblen_pos
  have lim : IsSuccLimit (innerValue p) := fix ▸ isSuccLimit_opow_left isSuccLimit_omega0 pos.ne'
  unfold result at h
  rw [t5_place5] at h
  change HasRankRaw _ (ω ^ ω ^ MH (fun t : O => t + ω ^ t)
    (ω ^ ((0 : O) + ω ^ t5 (inner p q))) (t5 (leaves p))) at h
  rwa [zero_add,c,fix,fix,MH_start,t_leaves,dd_finite lim,eps pos,eps pos] at h

end LogicUnity.Lanes.AstraA.OuterValue

#print axioms LogicUnity.Lanes.AstraA.OuterValue.rank_outer_leaves
