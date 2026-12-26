-- Origin: logic-lineages, module Proofs.N61.FiniteCodeExtensions; 18 of 144 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Order.WellFoundedSet
import OriginalProblems.Patterns
import Proofs.N61.MixedEncode

/-! # FiniteCodeExtensions

4 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`encodeMatrix`, `size_encodeMatrix`, `rel_encodeMatrix`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

def matrixBits (n m : ℕ) (P : ℕ→ℕ→ℕ→Bool) : List ℕ :=
  (List.range n).flatMap fun k => (List.range m).flatMap fun i =>
    ((List.range m).filter (fun j => P (k+1) i j)).map
      (fun j => Nat.pair (k+1) (Nat.pair i j))

def encodeMatrix (n m : ℕ) (P : ℕ→ℕ→ℕ→Bool) : ℕ :=
  Nat.pair m (bitList (matrixBits n m P))

theorem size_encodeMatrix (n m : ℕ) (P : ℕ→ℕ→ℕ→Bool) : size (encodeMatrix n m P)=m := by
  simp [size,encodeMatrix]

theorem rel_encodeMatrix (n m : ℕ) (P : ℕ→ℕ→ℕ→Bool) {k i j : ℕ}
    (hk : 0<k) (hK : k≤n) (hi : i<m) (hj : j<m) :
    rel (encodeMatrix n m P) k i j ↔ P k i j=true := by
  simp only [rel,if_neg hk.ne',encodeMatrix,Nat.unpair_pair,bitList_testBit,matrixBits,List.mem_flatMap,
    List.mem_range,List.mem_map,List.mem_filter,Nat.pair_eq_pair]
  constructor
  · rintro ⟨r,_,p,_,q,⟨_,H⟩,hR,hP,hQ⟩
    rwa [hR,hP,hQ] at H
  · intro H
    exact ⟨k-1,by omega,i,hi,j,⟨hj,by simpa only [show k-1+1=k by omega] using H⟩,by omega,rfl,rfl⟩

end Proofs.N61
