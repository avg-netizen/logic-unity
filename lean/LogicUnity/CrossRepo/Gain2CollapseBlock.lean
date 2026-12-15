import LogicUnity.CrossRepo.Gain2CollapseLim
import LogicUnity.CrossRepo.DeepRequestsChecks

/-! Where the collapse reading stops (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-COLLAPSE-draft.md`, §5).

* `no_total_unitLeaf`: **no** collapse can satisfy the `unitLeaf` inequality for every
  argument. If `ψ(L + Ω, I) ≥ ψ(L, ψ(L, I))` for all `L`, then `β ↦ ψ(Ω·β, 0)` is strictly
  increasing with values below `Ω`, which is impossible. This is A-R1041's remark on
  strictly increasing collapses, now a theorem: some side condition on the argument
  (Buchholz's `C(α)` / `GenForests`) is forced.
* `V_blockRoot`: the explicit value of `block` in the collapse reading,
  `ω^(ω^ψ_0(L_b, 0))`, with the forest value `L_b` written out; `L_b < Ω_2`.
* `blockTerm_gap`: the forest of `block` contains the level-1 unit `K'` whose own collapse
  argument `L_K'` lies **above** `L_b + ω^Ω_1`. So at a `unitLeaf` redex over this forest
  the naive argument does not satisfy Buchholz's normal-form condition: `GenForests` cannot
  be obtained from "every inner argument is below the outer one", and the collapse argument
  has to carry the arguments of inner high-level units (draft §5). -/
namespace LogicUnity.CrossRepo.Gain2Collapse
open Ordinal
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA3 (Zone)

/-- **No collapse satisfies `unitLeaf` for every argument.** -/
theorem no_total_unitLeaf (Ω : O) (ψ : O → O → O)
    (hmono : ∀ {α α' : O} (I : O), α ≤ α' → ψ α I ≤ ψ α' I)
    (hgt : ∀ α I, I < ψ α I) (hlt : ∀ α I, I < Ω → ψ α I < Ω) (hΩ : 0 < Ω)
    (hleaf : ∀ L I, I < Ω → ψ L (ψ L I) ≤ ψ (L + Ω) I) : False := by
  let g : O → O := fun β => ψ (Ω * β) 0
  have hsucc : ∀ β, g β < g (β + 1) := by
    intro β
    have h1 : ψ (Ω * β) 0 < Ω := hlt _ _ hΩ
    calc g β < ψ (Ω * β) (ψ (Ω * β) 0) := hgt _ _
      _ ≤ ψ (Ω * β + Ω) 0 := hleaf _ _ hΩ
      _ = g (β + 1) := by simp only [g, mul_add_one]
  have hmono' : Monotone g := fun β β' h => hmono 0 (by gcongr)
  have hsm : StrictMono g := by
    intro β β' h
    exact lt_of_lt_of_le (hsucc β) (hmono' (Order.add_one_le_of_lt h))
  have := hsm.le_apply (x := Ω)
  exact absurd (hlt (Ω * Ω) 0 hΩ) (not_lt.mpr this)

variable (S : CollapseSys)

theorem lev_zero : S.lev 0 = 0 := Nat.le_zero.mp (S.lev_le (S.Om_pos 0))

/-- The collapse argument of `block`'s inner unit `K'` (level 1, own symbol `Ω_2`). -/
noncomputable def LK : O :=
  0 + ω ^ (S.Om 2 * 2) * ω ^ (ω ^ (S.Om 2 + (0 + ω ^ (0 : O))))

/-- The forest value of `block`'s outer unit (level 0, own symbol `Ω_1`). -/
noncomputable def Lb : O :=
  (0 + ω ^ (S.Om 1 * 2) * ω ^ (ω ^ (S.Om 1 + S.Om 1))) +
    ω ^ (S.Om 1 * 2) * ω ^ (ω ^ (S.Om 1 + S.psi 1 (LK S) 0))

theorem lvl1 : lvl S [1] (some 0) (val S (Term.nil : Items) [1] (some 0)) = 1 := by
  change max 1 (S.lev 0) = 1; rw [lev_zero]; rfl

theorem lvl0 : lvl S [] none (val S (Term.nil : Items) [] none) = 0 := by
  change max 0 (S.lev 0) = 0; rw [lev_zero]; rfl

theorem val_K' : val S DeepRequests.Checks.K' [1] (some 0) = S.psi 1 (LK S) 0 := by
  change S.psi (lvl S [1] (some 0) (val S (Term.nil : Items) [1] (some 0))) (val S
    (Term.mark .nil (.copy .nil (.node .nil .nil)) : Forest)
    ([1] ++ [lvl S [1] (some 0) (val S (Term.nil : Items) [1] (some 0)) + 1]) (some 0)) 0 = _
  rw [lvl1]; rfl

theorem val_blockTerm :
    val S DeepRequests.Checks.blockTerm [] none = S.psi 0 (Lb S) 0 := by
  change S.psi (lvl S [] none (val S (Term.nil : Items) [] none)) (val S
    (Term.mark .kf (.copy .nil DeepRequests.Checks.K') : Forest)
    ([] ++ [lvl S [] none (val S (Term.nil : Items) [] none) + 1]) none) 0 = _
  rw [lvl0]
  change S.psi 0 (val S (Term.kf : Forest) [1] none +
    val S (Term.copy .nil DeepRequests.Checks.K' : Body) [1] none) 0 = _
  change S.psi 0 ((0 + ω ^ (S.Om 1 * 2) * ω ^ (ω ^ (S.Om 1 + S.Om 1))) +
    ω ^ (S.Om 1 * 2) * ω ^ (ω ^ (S.Om 1 + val S DeepRequests.Checks.K' [1] (some 0)))) 0 = _
  rw [val_K']; rfl

/-- **The value of `block` in the collapse reading.** -/
theorem V_blockRoot : V S DeepRequests.Block.blockRoot = 0 + ω ^ (0 + ω ^ (S.psi 0 (Lb S) 0)) := by
  change 0 + ω ^ (0 + ω ^ (val S DeepRequests.Checks.blockTerm [] none)) = _
  rw [val_blockTerm]

/-- **Conditional explicit bound**: under the bookkeeping hypothesis,
`gain 2 ≤ ω^(ω^ψ_0(L_b, 0))`. -/
theorem gain_two_le_explicit (hG : GenForests S) :
    BOCutSeries.gain 2 ≤ 0 + ω ^ (0 + ω ^ (S.psi 0 (Lb S) 0)) :=
  V_blockRoot S ▸ gain_two_le S hG

theorem opow_mul_opow (a b : O) : ω ^ a * ω ^ b = ω ^ (a + b) := (opow_add _ _ _).symm

theorem Lb_lt : Lb S < S.Om 2 := by
  have h12 : S.Om 1 < S.Om (1+1) := S.Om_lt_succ 1
  have hK : S.psi 1 (LK S) 0 < S.Om (1+1) := S.psi_lt (S.Om_pos 1)
  have add := S.Om_add 1
  have opw := S.Om_opow 1
  unfold Lb
  rw [opow_mul_opow, opow_mul_opow, mul_two', zero_add]
  exact add _ _ (opw _ (add _ _ (add _ _ h12 h12) (opw _ (add _ _ h12 h12))))
    (opw _ (add _ _ (add _ _ h12 h12) (opw _ (add _ _ h12 hK))))

theorem Om_le_LK : S.Om 2 ≤ LK S := by
  unfold LK
  rw [zero_add, opow_mul_opow]
  calc S.Om 2 ≤ S.Om 2 * 2 := by rw [mul_two']; exact le_self_add
    _ ≤ ω ^ (S.Om 2 * 2) := right_le_opow _ one_lt_omega0
    _ ≤ ω ^ (S.Om 2 * 2 + ω ^ (S.Om 2 + (0 + ω ^ (0 : O)))) :=
      opow_le_opow_right omega0_pos le_self_add

/-- **The naive argument violates the normal-form condition at `block`'s forest.** The
level-1 unit `K'` inside the forest has collapse argument above `L_b + ω^Ω_1`, the argument
of a `unitLeaf` parent over that forest. -/
theorem blockTerm_gap : Lb S + ω ^ (S.Om 1 + 0) < LK S := by
  refine lt_of_lt_of_le ?_ (Om_le_LK S)
  have h12 : S.Om 1 < S.Om (1+1) := S.Om_lt_succ 1
  rw [add_zero]
  exact S.Om_add 1 _ _ (Lb_lt S) (S.Om_opow 1 _ h12)

end LogicUnity.CrossRepo.Gain2Collapse

#print axioms LogicUnity.CrossRepo.Gain2Collapse.no_total_unitLeaf
#print axioms LogicUnity.CrossRepo.Gain2Collapse.V_blockRoot
#print axioms LogicUnity.CrossRepo.Gain2Collapse.gain_two_le_explicit
#print axioms LogicUnity.CrossRepo.Gain2Collapse.blockTerm_gap
