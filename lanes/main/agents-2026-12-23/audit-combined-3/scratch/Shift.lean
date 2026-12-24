import LogicUnity.CrossRepo.RoadCrossRootMainBenchSheArith

/-! Tests for `Cut` and `Le1`; what `arith` calls addition. -/
namespace LogicUnity.CrossRepo.MainBench
open Set Ordinal FirstOrder Cardinal MainMeasShe
universe u v

/-- From the empty order nothing nonempty is reached. -/
theorem cut_empty {J : Type v} [LinearOrder J] (j : J) : ¬ Cut (fun a : PEmpty.{v+1} => (a.elim : J)) := fun C => by
  rcases C j fun x => x.elim with ⟨⟨a, _⟩, _⟩ | ⟨⟨a, _⟩, _⟩ <;> exact a.elim

/-- The case "from above" occurs: the positive rationals inside the nonnegative ones; the new index 0 has no old index below it. -/
theorem cut_above (σ : Ioi (0:ℚ) → Ici (0:ℚ)) (hσ : ∀ a, (σ a).1 = a.1) : Cut σ := fun y hy => by
  have y0 : y.1 = 0 := by
    by_contra n
    exact hy ⟨y.1, lt_of_le_of_ne y.2 (Ne.symm n)⟩ (Subtype.ext (hσ _))
  have key (a : Ioi (0:ℚ)) : y < σ a := Subtype.coe_lt_coe.mp (by rw [hσ, y0]; exact a.2)
  exact .inr ⟨⟨⟨1, mem_Ioi.mpr one_pos⟩, key _⟩, fun a _ => ⟨⟨a.1/2, mem_Ioi.mpr (half_pos (mem_Ioi.mp a.2))⟩, Subtype.coe_lt_coe.mp (half_lt_self (mem_Ioi.mp a.2)), key _⟩⟩

#print axioms cut_empty
#print axioms cut_above
#print axioms she_iff
#print axioms ex_level
#print axioms tup_iff
#print axioms le1_iff
#print axioms le1T_iff
#print axioms arith
end LogicUnity.CrossRepo.MainBench
