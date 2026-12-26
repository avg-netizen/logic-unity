-- Origin: logic-lineages, module Proofs.N61.ExpandedAdditive; 82 of 123 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.AdditiveDivision

/-! # ExpandedAdditive

3 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`additive_succ_necessary_general`, `additive_short_necessary_general`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem shortCofinal_necessary_general {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (hA : A 1) {a l : Ord}
    (hl : 0 < l) (hla : l < a) (h : R 1 a (Order.succ (a+l))) :
    ShortCofinal R a l := by
  intro m hm
  let p := max m l
  have hp : p < a := max_lt hm hla
  let ψ : Matrix := .neg (.conj (.neg (.le 0 2)) (.conj (.add 0 3 1) (.row 1 0 1)))
  let env : ℕ → Ord := fun i => if i=0 then p else l
  have hScope : ψ.inScope ([2].sum+2) := by simp [ψ,Matrix.inScope]
  have hEnv : ∀ i < 2, env i < a := by
    intro i _
    unfold env
    split <;> assumption
  have hRow := rowOne_between hR hA le_self_add (Order.le_succ _) h
  let w : Fin 2 → Ord := fun i => if i.val = 0 then a else a+l
  have hs : sigma R A true (Order.succ (a+l)) ψ [2] env := by
    refine ⟨w,fun i => ?_,?_⟩
    · apply Order.lt_succ_iff.mpr
      unfold w
      split
      · exact le_self_add
      · rfl
    · simp [ψ,Matrix.eval,sigma,w,env,hp.not_ge,hA,hRow]
  obtain ⟨v,hv,hV⟩ := ((hR.2 1 Nat.one_pos hA a _).mp h).2 [2] (by simp) 2 ψ hScope env hEnv |>.mpr hs
  have hV' : p < v 0 ∧ v 0 + l = v 1 ∧ R 1 (v 0) (v 1) := by
    simpa [ψ,Matrix.eval,sigma,env,not_le,hA] using hV
  have hStrict : v 0 < v 1 := by rw [← hV'.2.1]; exact lt_add_of_pos_right _ hl
  refine ⟨v 0,hv 0,(le_max_left _ _).trans_lt hV'.1,(le_max_right _ _).trans_lt hV'.1,
    rowOne_strict_principal hR hA hStrict hV'.2.2,?_⟩
  exact hV'.2.1.symm ▸ hV'.2.2

theorem additive_succ_necessary_general {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (hA : A 1) {a : Ord} (h : R 1 a (a+1)) : ShortReach a 1 := by
  have hlt : a < a+1 := Order.succ_eq_add_one a ▸ Order.lt_succ a
  have h0 := positive_of_strict_rowOne hR hA hlt h
  have hP := rowOne_strict_principal hR hA hlt h
  have hC := principalCofinal_iff_absorb.mpr (rowOne_strict_absorbs hR hA hlt h)
  obtain ⟨y,rfl⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp hP).resolve_left h0.ne'
  have hy := cofinal_principal_opow.mp hC
  exact ⟨y,hy.bot_lt,rfl,by simpa only [opow_one] using isSuccPrelimit_iff_omega0_dvd.mp hy.isSuccPrelimit⟩

theorem additive_short_necessary_general {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (hA : A 1) (a l : Ord) (h0 : 0<l) (hLa : l<a) (h : R 1 a (a+l)) : ShortReach a l := by
  revert l
  induction a using WellFoundedLT.induction with
  | ind a outer =>
    intro l
    induction l using WellFoundedLT.induction with
    | ind l inner =>
      intro h0 hLa h
      rcases Ordinal.zero_or_succ_or_isSuccLimit l with rfl|⟨q,rfl⟩|hl
      · exact False.elim (lt_irrefl _ h0)
      · by_cases he : q=0
        · subst q
          simpa only [Order.succ_eq_add_one,zero_add] using
            additive_succ_necessary_general hR hA (by simpa only [Order.succ_eq_add_one,zero_add] using h)
        · have hq := pos_of_ne_zero he
          have hLt := Order.lt_succ q
          have hqa := hLt.trans hLa
          have he' : a + Order.succ q = Order.succ (a+q) := by simp [Order.succ_eq_add_one,add_assoc]
          rw [he'] at h
          have hPre := rowOne_between hR hA le_self_add (Order.le_succ _) h
          obtain ⟨y,hy,hAy,hD⟩ := inner q hLt hq hqa hPre
          have hC := shortCofinal_necessary_general hR hA hq hqa h
          have hM : CofinalMultiples (ω^q) y := by
            intro x hx
            have hpx : (ω : Ord)^x < a := hAy.symm ▸ (isNormal_opow one_lt_omega0).strictMono hx
            obtain ⟨d,hd,hxd,hqd,_,hDq⟩ := hC (ω^x) hpx
            obtain ⟨z,_,hDz,t,ht⟩ := outer d hd q hq hqd hDq
            have hh : (ω : Ord)^x < (ω : Ord)^z := hDz ▸ hxd
            have hzz : (ω : Ord)^z < (ω : Ord)^y := hDz ▸ (hAy ▸ hd)
            have lz := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp hh
            have hz := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp hzz
            exact ⟨t,ht ▸ lz,ht ▸ hz⟩
          refine ⟨y,hy,hAy,?_⟩
          rw [Order.succ_eq_add_one,opow_add,opow_one]
          exact (cofinalMultiples_iff (opow_pos _ omega0_pos) hy).mp hM
      · have h1 : 1<l := Ordinal.one_lt_of_isSuccLimit hl
        have hR₁ := rowOne_between hR hA le_self_add ((isNormal_add_right a).monotone h1.le) h
        obtain ⟨y,hy,hAy,_⟩ := additive_succ_necessary_general hR hA hR₁
        refine ⟨y,hy,hAy,(limit_power_dvd hl).mpr (fun z hz hz0 => ?_)⟩
        have hRz := rowOne_between hR hA le_self_add ((isNormal_add_right a).monotone hz.le) h
        exact exponent_dvd_of_reach hAy (inner z hz hz0 (hz.trans hLa) hRz)

end Proofs.N61
