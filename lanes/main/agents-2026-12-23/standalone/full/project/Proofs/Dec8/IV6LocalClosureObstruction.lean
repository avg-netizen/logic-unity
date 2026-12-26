-- Origin: logic-lineages, module Proofs.Dec8.IV6LocalClosureObstruction; 16 of 152 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.IV6LimitClosure

/-! # IV6LocalClosureObstruction

1 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`level_zero_limit_closed`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

theorem level_zero_limit_closed (R : Rows) : LimitClosedOrd (level R 0) := by
  intro z hz h
  letI : Nonempty z.ToType := ⟨Ordinal.ToType.mk ⟨0,hz⟩⟩
  let g (q : z.ToType) := (h q.toOrd.val q.toOrd.property).choose
  have hG (q : z.ToType) := (h q.toOrd.val q.toOrd.property).choose_spec
  have hSup : (⨆ q, g q)=z := by
    apply le_antisymm (Ordinal.iSup_le fun q => (hG q).1.le)
    by_contra! hZ
    let q := Ordinal.ToType.mk (o := z) ⟨(⨆ q, g q),hZ⟩
    have hEq : q.toOrd.val=(⨆ q, g q) :=
      congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply (⟨(⨆ q, g q),hZ⟩ : Set.Iio z))
    exact ((hEq ▸ (hG q).2.1 : (⨆ q, g q)<g q).not_ge (Ordinal.le_iSup g q))
  change (ω : Ord)^z=z
  rw [← hSup, Order.IsNormal.map_iSup (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
    (show BddAbove (Set.range g) from ⟨z,fun _ ⟨q,hq⟩ => hq ▸ (hG q).1.le⟩)]
  exact congrArg iSup (funext fun q => (hG q).2.2)

end Proofs.Dec8
