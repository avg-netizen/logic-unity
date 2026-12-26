-- Origin: logic-lineages, module Proofs.N61.StrictRows; 50 of 135 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.AdditiveDivision
import Proofs.N61.TwoBlockReflection

/-! # StrictRows

4 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`presented_row_le`, `presented_row_down`, `strict_row_source_isLimit`, `strict_higher_row_target_isLimit`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem presented_row_le {R : Rows} {A : ℕ → Prop} {b : Bool} (hR : presents A b R)
    {j : ℕ} (hj : A j) {a c : Ord} (h : R j a c) : a≤c := by
  rcases Nat.eq_zero_or_pos j with rfl|hJ
  · exact (hR.1 _ _).mp h
  · exact ((hR.2 _ hJ hj _ _).mp h).1

theorem presented_row_down {R : Rows} {A : ℕ → Prop} {b : Bool} (hR : presents A b R)
    {i j : ℕ} (hi : A i) (hj : A j) (hij : i≤j) {a c : Ord} (h : R j a c) : R i a c := by
  rcases Nat.eq_zero_or_pos i with rfl|hI
  · exact (hR.1 _ _).mpr (presented_row_le hR hj h)
  · have hJ := hI.trans_le hij
    have H := (hR.2 j hJ hj a c).mp h
    exact (hR.2 i hI hi a c).mpr ⟨H.1,fun ks hk => H.2 ks (hk.trans hij)⟩

theorem strict_row_source_isLimit {R : Rows} {A : ℕ → Prop} {b : Bool} (hR : presents A b R)
    {j : ℕ} (hj : 0<j) (hA : A j) {a c : Ord} (hac : a<c) (h : R j a c) : Order.IsSuccLimit a := by
  have hPos : 0 < a := by
    by_contra! ha
    have he : a = 0 := le_antisymm ha zero_le
    subst a
    exact zero_row_strict_impossible hR hj hA hac h
  apply limit_of_cofinal_above hPos
  intro p hp
  let ψ : Matrix := .le 0 1
  let v : ℕ → Ord := fun _ => p
  have hψ : ψ.inScope ([1].sum+1) := by simp [ψ,Matrix.inScope]
  have hs : sigma R A b c ψ [1] v := ⟨fun _ => a,fun _ => hac,by
    simpa [ψ,Matrix.eval,sigma,v] using hp.not_ge⟩
  obtain ⟨w,hw,hW⟩ := ((hR.2 j hj hA a c).mp h).2 [1] (by simpa using Nat.succ_le_of_lt hj) 1
    ψ hψ v (fun _ _ => hp) |>.mpr hs
  exact ⟨w 0,hw 0,by simpa [ψ,v,sigma,Matrix.eval,not_le] using hW⟩

theorem strict_higher_row_target_isLimit {R : Rows} {A : ℕ → Prop} {b : Bool} (hR : presents A b R)
    {j : ℕ} (hj : 2≤j) (hA : A j) {a c : Ord} (hac : a<c) (h : R j a c) : Order.IsSuccLimit c := by
  have hJ : 0<j := Nat.zero_lt_of_lt hj
  have ha := strict_row_source_isLimit hR hJ hA hac h
  rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl|⟨d,rfl⟩|hc
  · exact False.elim (not_lt_of_ge zero_le hac)
  · let ψ : Matrix := .le 0 1
    let v : ℕ → Ord := fun _ => 0
    have hp : ψ.inScope ([1,1].sum+0) := by simp [ψ,Matrix.inScope]
    have hT : sigma R A b (Order.succ d) ψ [1,1] v := sigma_two.mpr
      ⟨fun _ => d,fun _ => Order.lt_succ d,fun u hu => by
        simpa [ψ,Matrix.eval,push] using Order.lt_succ_iff.mp (hu 0)⟩
    have hF := ((hR.2 j hJ hA a (Order.succ d)).mp h).2 [1,1]
      (by simpa using hj) 0 ψ hp v (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) |>.mpr hT
    obtain ⟨w,hw,hW⟩ := sigma_two.mp hF
    let t : Ord := Order.succ (w 0)
    have ht : t<a := ha.isSuccPrelimit.succ_lt (hw 0)
    have he := hW (fun _ => t) (fun _ => ht)
    have hle : t≤w 0 := by simpa [ψ,Matrix.eval,push] using he
    exact False.elim ((Order.lt_succ (w 0)).not_ge hle)
  · exact hc

end Proofs.N61
