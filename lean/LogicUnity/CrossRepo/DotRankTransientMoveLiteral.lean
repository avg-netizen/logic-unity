import LogicUnity.CrossRepo.DotRankTransientMoveRows
import LogicUnity.CrossRepo.DotRankTransientMoveCopy

namespace LogicUnity.CrossRepo.DotRankTransientMoveLiteral

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawFrozenSuffixCopy
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.DotRankTransientMoveRows DotRankTransientMoveCopy
open U3

def reloc (q d : ℕ) (r : Row × ℕ) : Row × ℕ :=
  if r.1.take 3 = [0,1,2] ∧ r.1.length = 5 ∧ r.2 = 2 then
    ([0,1,2,q] ++ (r.1.drop 3).map (sh 3 d), 3)
  else mapRow (sh 3 d) r

theorem reloc_form {r : Row × ℕ} (H : Form r) (q d : ℕ) :
    reloc q d r = mapRow (sh 3 d) r := by
  unfold reloc
  rw [if_neg]
  cases H with
  | @upper r U =>
    intro h
    have Z : 0 ∈ r.1.take 3 := by rw [h.1]; simp
    have L := U.1 0 (List.mem_of_mem_take Z)
    omega
  | @link w h H =>
    simp

theorem reloc_root {i q d : ℕ} (I : 3 ≤ i) (Q : 3 ≤ q) :
    reloc q d (nodeRow 0 i) = nodeRow q (i+d) := by
  have N : q ≠ 0 := by omega
  have D : sh 3 d i = i+d := if_neg (by omega)
  have E : sh 3 d (i+1) = i+d+1 := by
    unfold sh
    rw [if_neg (by omega)]
    omega
  simp [reloc,nodeRow,N,D,E]

theorem mid_parent_unused {x : U3} (H : Mid x) (a u v i : ℕ) :
    enc3 x a u 0 i = enc3 x a v 0 i := by
  induction H with
  | nil => rfl
  | @child init k X Y IH => simp only [enc3,IH]

theorem laid_mid {x : U3} (H : Mid x) {a u i : ℕ} (A : 3 ≤ a) (I : a < i) :
    Laid i (enc3 x a u 0 i) := by
  induction H with
  | nil => exact Laid.nil i
  | @child init k X Y IH =>
    have N := laid_node (a:=a) (i:=i+size3 init) A (by omega)
    have B : Laid (i+size3 init+1) (enc3 k (i+size3 init) a 0 (i+size3 init+1)) := by
      apply (laid_enc3 k).1 Y <;> omega
    simpa only [enc3,List.singleton_append,length_enc3,List.length_singleton] using
      IH.append (show Laid (i+(enc3 init a u 0 i).length)
        ([nodeRow a (i+size3 init)]++enc3 k (i+size3 init) a 0 (i+size3 init+1)) from by
        rw [length_enc3]
        exact N.append (by simpa using B))

/-- The relocated encoding is exactly the rowwise root-insertion map:
only root rows receive the extra low entry; every descendant only shifts. -/
theorem reloc_top {x : U3} (H : Top x) {i q d : ℕ} (I : 3 ≤ i) (Q : 3 ≤ q) :
    (enc3 x 0 0 0 i).map (reloc q d) = enc3 x q 0 0 (i+d) := by
  induction H with
  | nil => rfl
  | @child init k Hinit Hk IH =>
    let a := i+size3 init
    have A : 3 ≤ a := by dsimp [a]; omega
    have a1 : 3 ≤ a+1 := by omega
    have K := (laid_mid Hk (u:=0) A (show a < a+1 by omega)).linked
    have E : (enc3 k a 0 0 (a+1)).map (reloc q d) =
        (enc3 k a 0 0 (a+1)).map (mapRow (sh 3 d)) := by
      apply List.map_congr_left
      intro r mem
      exact reloc_form (K r mem) q d
    have AP : sh 3 d a = a+d := if_neg (by omega)
    have Z : sh 3 d 0 = 0 := if_pos (by omega)
    have K' : (enc3 k a 0 0 (a+1)).map (reloc q d) =
        enc3 k (a+d) q 0 (a+d+1) := by
      rw [E,enc3_map (shift_sh (a0:=3) (d:=d) (by omega)) k a 0 0 (a+1) a1,AP,Z]
      rw [show a+1+d = a+d+1 by omega,mid_parent_unused Hk (a+d) 0 q (a+d+1)]
    simp only [enc3,List.map_append,List.map_cons]
    change (enc3 init 0 0 0 i).map (reloc q d) ++
      reloc q d (nodeRow 0 a) :: (enc3 k a 0 0 (a+1)).map (reloc q d) = _
    rw [IH,reloc_root A Q,K']
    rw [show a+d = i+d+size3 init by dsimp [a]; omega]

theorem moved_is_literal {x : U3} (H : Top x) (P : Pat) (q : ℕ)
    (L : 2 ≤ P.length) (Q : 3 ≤ q) :
    moved P q x = P ++ ((pat3 x).drop 2).map (reloc q (P.length-2)) := by
  have A : (pat3 x).drop 2 = enc3 x 0 0 0 3 := by simp [pat3,base]
  rw [A,reloc_top H (by decide) Q]
  unfold moved
  rw [show 3+(P.length-2) = P.length+1 by omega]

#print axioms reloc_top
#print axioms moved_is_literal
end LogicUnity.CrossRepo.DotRankTransientMoveLiteral
