import Mathlib.SetTheory.Ordinal.Exponential

namespace LogicUnity.CrossRepo.DotRelativeFirstPairIndex
open Ordinal
open scoped Ordinal
abbrev O := Ordinal.{0}

noncomputable def majorant (ρ i : O) : O := ρ*(ω:O)^i

theorem majorant_mono (ρ : O) : Monotone (majorant ρ) :=
  fun _ _ h => mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone h) _

theorem majorant_pos {ρ : O} (p : 0<ρ) (i : O) : 0<majorant ρ i :=
  mul_pos p (opow_pos _ omega0_pos)

theorem majorant_succ (ρ i : O) : majorant ρ (i+1)=majorant ρ i*ω := by
  simp [majorant,Ordinal.opow_add_one,mul_assoc]

/-- An explicit majorant for the ordinal root, not just the index. The
recurrences are stated as input; the whole transfinite arithmetic induction
is internal. K is the root function; H is the row-one wall function. -/
theorem majorant_of_short_recursion {ρ L : O} (p : 0<ρ) {K H : O→O} (zero : K 0=0)
    (step : ∀ i≤L, i=0 ∨ (∃ j < i, i=j+1 ∧ K i=H j+1) ∨
      K i=⨆ j : Set.Iio i,K j)
    (wall : ∀ i < L, H i=K i ∨ ∃ j < i,H i=K i+H j) :
    ∀ i≤L, K i≤majorant ρ i ∧ (i<L → H i<majorant ρ (i+1)) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro il
    have Kbound : K i≤majorant ρ i := by
      rcases step i il with rfl|⟨j,ji,ji',k⟩|k
      · rw [zero]; exact zero_le
      · rw [k,ji']
        exact Order.add_one_le_of_lt ((ih j ji (ji.le.trans il)).2 (ji.trans_le il))
      · rw [k]
        exact Ordinal.iSup_le (fun j=>(ih j j.2 (j.2.le.trans il)).1.trans
          (majorant_mono ρ j.2.le))
    refine ⟨Kbound,fun li=>?_⟩
    have m0 := majorant_pos p i
    have big : majorant ρ i*(2:O)<majorant ρ (i+1) := by
      rw [majorant_succ]
      exact ((Ordinal.isNormal_mul_right m0).strictMono.lt_iff_lt).2 (by
        exact Ordinal.lt_omega0.2 ⟨2,by simp⟩)
    have two : (2:O)=1+1 := by simpa using (Nat.cast_add (R:=O) 1 1)
    have twice : majorant ρ i+majorant ρ i=majorant ρ i*2 := by rw [two,mul_add,mul_one]
    rcases wall i li with e|⟨j,ji,e⟩
    · exact (e.trans_le Kbound).trans_lt ((le_self_add).trans_lt (twice.trans_lt big))
    · have hj := (ih j ji (ji.trans li).le).2 (ji.trans li)
      have sub := (Order.add_one_le_of_lt ji)
      have Hlt := hj.trans_le (majorant_mono ρ sub)
      rw [e]
      exact ((add_lt_add_iff_left _).2 Hlt).trans_le
        ((add_le_add_left Kbound _).trans (twice.trans_le big.le))

theorem fixed_root_at_cut {ρ L : O} (p : 0<ρ) {K H : O→O} (zero : K 0=0)
    (step : ∀ i≤L, i=0 ∨ (∃ j < i, i=j+1 ∧ K i=H j+1) ∨ K i=⨆ j : Set.Iio i,K j)
    (wall : ∀ i < L, H i=K i ∨ ∃ j < i,H i=K i+H j)
    (lim : majorant ρ L=L) (lower : L≤K L) : K L=L :=
  ((majorant_of_short_recursion p zero step wall L le_rfl).1.trans_eq lim).antisymm lower

#print axioms fixed_root_at_cut
#print axioms majorant_of_short_recursion
end LogicUnity.CrossRepo.DotRelativeFirstPairIndex
