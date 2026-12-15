import LogicUnity.CrossRepo.Gain2KPrimePath
import LogicUnity.CrossRepo.Gain2CollapseBlock

/-! **The exact obstruction at the `K′` descendant** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-HEADER-draft.md`, §3).

`Gain2KPrimePath.desc_KP` reaches `KPRoot`, a `unitLeaf` redex `unit nil (node Lx nil)` at
block's top frame with `Lx = mark kf (copy nil P1)`, `P1 = unit nil (mark nil nil)`. In the
collapse reading of `Gain2CollapseSem`, for **every** collapsing system `S`:

* `val_P1`: `P1` is a level-1 unit, `⟦P1⟧ = ψ_1(L_P, 0)` with `L_P = ω^(Ω_2·2)`;
* `val_Lx`: the forest value `L_x` is block's `L_b` with `ψ_1(L_K, 0)` replaced by
  `ψ_1(L_P, 0)`; `Lx_lt`: `L_x < Ω_2`;
* `KP_gap`: `L_x + ω^Ω_1 < L_P` — the parent argument is below `P1`'s argument;
* `KP_out_base`: the parent value `γ = ψ_0(L_x + ω^Ω_1, 0)` lies below `⟦P1⟧`;
* `gen_of_P1`: the `GenForests` instance at this redex (`GenKP`) follows from
  `⟦P1⟧ ∈ Hull_0(α, γ)`; and `GenForests` implies `GenKP` (`genKP_of`).

So the only generator of `L_x` not supplied by the hull axioms is `⟦P1⟧`, and neither
`hull_base` (`γ < ⟦P1⟧`) nor `hull_psi` (`L_P ≥ α`) produces it. The `unitLeaf` law at this
Step0-descendant of block is exactly the bookkeeping question. -/
namespace LogicUnity.CrossRepo.Gain2KPrimeGap
open Ordinal
open LogicUnity.CrossRepo.Gain2Collapse
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Form)
open LogicUnity.CrossRepo.Gain2KPrimePath (P1 M Lx KPRoot)

variable (S : CollapseSys)

/-- `P1`'s collapse argument. -/
noncomputable def LP : O := 0 + ω ^ (S.Om 2 * 2)

/-- The forest value at the redex. -/
noncomputable def Lxv : O :=
  (0 + ω ^ (S.Om 1 * 2) * ω ^ (ω ^ (S.Om 1 + S.Om 1))) +
    ω ^ (S.Om 1 * 2) * ω ^ (ω ^ (S.Om 1 + S.psi 1 (LP S) 0))

/-- The parent argument at the redex. -/
noncomputable def αKP : O := Lxv S + ω ^ (S.Om (0+1) + 0)

theorem val_P1 : val S P1 [1] (some 0) = S.psi 1 (LP S) 0 := by
  change S.psi (lvl S [1] (some 0) (val S (Term.nil : Items) [1] (some 0)))
    (val S M ([1] ++ [lvl S [1] (some 0) (val S (Term.nil : Items) [1] (some 0)) + 1]) (some 0))
    0 = _
  rw [lvl1]; rfl

theorem val_Lx : val S Lx [1] none = Lxv S := by
  change val S (Term.kf : Forest) [1] none +
    ω ^ (S.Om 1 * 2) * ω ^ (ω ^ (S.Om 1 + val S P1 [1] (some 0))) = _
  rw [val_P1]; rfl

theorem Lx_lt : Lxv S < S.Om 2 := by
  have h12 : S.Om 1 < S.Om (1+1) := S.Om_lt_succ 1
  have hK : S.psi 1 (LP S) 0 < S.Om (1+1) := S.psi_lt (S.Om_pos 1)
  have add := S.Om_add 1
  have opw := S.Om_opow 1
  unfold Lxv
  rw [opow_mul_opow, opow_mul_opow, mul_two', zero_add]
  exact add _ _ (opw _ (add _ _ (add _ _ h12 h12) (opw _ (add _ _ h12 h12))))
    (opw _ (add _ _ (add _ _ h12 h12) (opw _ (add _ _ h12 hK))))

theorem Om_le_LP : S.Om 2 ≤ LP S := by
  unfold LP
  rw [zero_add]
  calc S.Om 2 ≤ S.Om 2 * 2 := by rw [mul_two']; exact le_self_add
    _ ≤ ω ^ (S.Om 2 * 2) := right_le_opow _ one_lt_omega0

/-- **The gap**: the parent argument lies below `P1`'s argument. -/
theorem KP_gap : αKP S < LP S := by
  refine lt_of_lt_of_le ?_ (Om_le_LP S)
  have h12 : S.Om 1 < S.Om (1+1) := S.Om_lt_succ 1
  unfold αKP
  rw [add_zero, zero_add]
  exact S.Om_add 1 _ _ (Lx_lt S) (S.Om_opow 1 _ h12)

/-- The parent value. -/
noncomputable def γKP : O := S.psi 0 (αKP S) 0

/-- **`P1` is outside the base of the parent hull.** -/
theorem KP_out_base : γKP S < S.psi 1 (LP S) 0 :=
  S.psi_lt_psi_of_lt (Nat.zero_lt_one) (S.Om_pos 0)

/-- The `GenForests` instance at the redex of `KPRoot`. -/
def GenKP : Prop := Lxv S ∈ S.Hull 0 (αKP S) (γKP S)

theorem KP_redex_val : val S (Term.unit (.nil : Items) (.node Lx .nil) : Items) [] none =
    γKP S := by
  have hl : lvl S [] none (val S (Term.nil : Items) [] none) = 0 := lvl0 S
  change S.psi (lvl S [] none (val S (Term.nil : Items) [] none))
    (val S Lx ([] ++ [lvl S [] none (val S (Term.nil : Items) [] none) + 1]) none +
      ω ^ (top S ([] ++ [lvl S [] none (val S (Term.nil : Items) [] none) + 1]) +
        val S (Term.nil : Items) ([] ++ [lvl S [] none (val S (Term.nil : Items) [] none) + 1])
          none)) 0 = _
  rw [hl]
  change S.psi 0 (val S Lx [1] none + ω ^ (S.Om 1 + 0)) 0 = _
  rw [val_Lx]; rfl

/-- `GenForests` gives the instance (it is its value at `E = []`, `i = nil`, `l = Lx`). -/
theorem genKP_of (hG : GenForests S) : GenKP S := by
  have h := hG [] none .nil Lx
  have hl : lvl S [] none (val S (Term.nil : Items) [] none) = 0 := lvl0 S
  simp only [hl] at h
  change val S Lx [1] none ∈ S.Hull 0 (val S Lx [1] none + ω ^ (S.Om (0+1) + 0))
    (S.psi 0 (val S Lx [1] none + ω ^ (S.Om (0+1) + 0)) 0) at h
  rw [val_Lx] at h
  exact h

/-- **The only missing generator is `⟦P1⟧`.** -/
theorem gen_of_P1 (h : S.psi 1 (LP S) 0 ∈ S.Hull 0 (αKP S) (γKP S)) : GenKP S := by
  have om : ∀ k, S.Om k ∈ S.Hull 0 (αKP S) (γKP S) := fun k => S.hull_om k
  have zero : (0 : O) ∈ S.Hull 0 (αKP S) (γKP S) :=
    S.hull_base (lt_of_le_of_lt zero_le (S.Om_lt_psi 0 _ 0))
  have two : (2 : O) ∈ S.Hull 0 (αKP S) (γKP S) := by
    have one : (1 : O) ∈ S.Hull 0 (αKP S) (γKP S) := by
      have := S.hull_opow zero; rwa [opow_zero] at this
    have := S.hull_add one one; rwa [one_add_one_eq_two] at this
  unfold GenKP Lxv
  refine S.hull_add (S.hull_add zero (S.hull_mul (S.hull_opow (S.hull_mul (om 1) two))
    (S.hull_opow (S.hull_opow (S.hull_add (om 1) (om 1)))))) ?_
  exact S.hull_mul (S.hull_opow (S.hull_mul (om 1) two))
    (S.hull_opow (S.hull_opow (S.hull_add (om 1) h)))

/-- The parent hull's `psi` axiom does not apply to `P1`: its argument is not below `α`. -/
theorem P1_not_psi_closed : ¬ LP S < αKP S := (KP_gap S).not_gt

end LogicUnity.CrossRepo.Gain2KPrimeGap

#print axioms LogicUnity.CrossRepo.Gain2KPrimeGap.KP_gap
#print axioms LogicUnity.CrossRepo.Gain2KPrimeGap.KP_out_base
#print axioms LogicUnity.CrossRepo.Gain2KPrimeGap.genKP_of
#print axioms LogicUnity.CrossRepo.Gain2KPrimeGap.gen_of_P1
#print axioms LogicUnity.CrossRepo.Gain2KPrimeGap.KP_redex_val
