-- Origin: logic-lineages, module Proofs.N61.ScaleIndex; 76 of 89 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.HigherIncoming
import Proofs.N61.InitialConservativity
import Proofs.N61.ScaleWitness

/-! # ScaleIndex

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`fixed_of_scale_successor`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open scoped Ordinal

theorem scale_index_for_reach {R : Rows} {A : ℕ → Prop} (hR : presents A true R) (h1 : A 1)
    (G : Ord → Ord) (hG : Order.IsNormal G) (s : AddScale)
    (hBase : ∀ x : Ord, 0 < x → R 1 x (s.value x) → x ∈ Set.range G)
    (a l : Ord) (hLa : l < a) (h : R 1 a (s.value a+l)) :
    ∃ y : Ord, G y=a ∧ (0 < l → 0 < y) ∧ (ω^l : Ord)∣y := by
  revert l
  induction a using WellFoundedLT.induction with
  | ind a outer =>
    intro l
    induction l using WellFoundedLT.induction with
    | ind l inner =>
      intro hLa h
      have h0 : 0 < a := (zero_le : 0 ≤ l).trans_lt hLa
      have hA : a ≤ s.value a := s.value_ge a
      rcases Ordinal.zero_or_succ_or_isSuccLimit l with rfl|⟨q,rfl⟩|hL
      · have hR0 : R 1 a (s.value a) := by simpa only [add_zero] using h
        obtain ⟨y,hy⟩ := hBase a h0 hR0
        exact ⟨y,hy,fun h => False.elim (lt_irrefl _ h),by simpa only [opow_zero] using one_dvd y⟩
      · have hQ := Order.lt_succ q
        have hQa := hQ.trans hLa
        have hPre : R 1 a (s.value a+q) :=
          rowOne_between hR h1 (hA.trans le_self_add)
            ((isNormal_add_right _).monotone hQ.le) h
        obtain ⟨y,hy,_,hD⟩ := inner q hQ hQa hPre
        have he : s.value a+Order.succ q = Order.succ (s.value a+q) := by
          rw [Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc]
        rw [he] at h
        have hC := rowOne_scale_shortening hR h1 s hQa h
        have hPos : 0 < y := by
          apply pos_of_ne_zero
          intro hZ
          rw [hZ] at hy
          obtain ⟨d,hd,_,hqD,hr⟩ := hC 0 h0
          obtain ⟨z,hz,_,_⟩ := outer d hd q hqD hr
          exact (hG.monotone (zero_le : 0 ≤ z)).not_gt ((hz.trans_lt hd).trans_eq hy.symm)
        have hM : CofinalMultiples (ω^q) y := by
          intro z hz
          have hzA : G z < a := (hG.strictMono hz).trans_eq hy
          obtain ⟨d,hd,hZd,hqd,hR'⟩ := hC (G z) hzA
          obtain ⟨w,hw,_,s,hs⟩ := outer d hd q hqd hR'
          have hzw : z < w := hG.strictMono.lt_iff_lt.mp (hZd.trans_eq hw.symm)
          have hwy : w < y := hG.strictMono.lt_iff_lt.mp ((hw.trans_lt hd).trans_eq hy.symm)
          exact ⟨s,hs ▸ hzw,hs ▸ hwy⟩
        refine ⟨y,hy,fun _ => hPos,?_⟩
        rw [Order.succ_eq_add_one,opow_add,opow_one]
        exact (cofinalMultiples_iff (opow_pos _ omega0_pos) hPos).mp hM
      · have h1L : (1 : Ord) < l := Ordinal.one_lt_of_isSuccLimit hL
        obtain ⟨y,hy,hPos,_⟩ := inner 1 h1L (h1L.trans hLa)
          (rowOne_between hR h1 (hA.trans le_self_add) ((isNormal_add_right _).monotone h1L.le) h)
        refine ⟨y,hy,fun _ => hPos zero_lt_one,(limit_power_dvd hL).mpr (fun z hz _ => ?_)⟩
        obtain ⟨w,hw,_,hDw⟩ := inner z hz (hz.trans hLa)
          (rowOne_between hR h1 (hA.trans le_self_add) ((isNormal_add_right _).monotone hz.le) h)
        have ez : y=w := hG.strictMono.injective (hy.trans hw.symm)
        simpa only [ez] using hDw

theorem fixed_of_scale_successor {R : Rows} {A : ℕ → Prop} (hR : presents A true R) (h1 : A 1)
    (G : Ord → Ord) (hG : Order.IsNormal G) (s : AddScale)
    (hBase : ∀ x : Ord, 0 < x → R 1 x (s.value x) → x ∈ Set.range G)
    {a : Ord} (ha : 0 < a) (hAA : a+a ≤ s.value a)
    (h : R 1 a (s.value a+a)) : G a=a := by
  have hA : a ≤ s.value a := s.value_ge a
  have hRow0 := rowOne_between hR h1 hA le_self_add h
  have hRowAA := rowOne_between hR h1 le_self_add hAA hRow0
  have hE := additive_double_necessary_general hR h1 ha hRowAA
  have hL : Order.IsSuccLimit a := strict_row_source_isLimit hR Nat.one_pos h1
    (lt_add_of_pos_right _ ha |>.trans_le' hA) h
  have hS (l : Ord) (hl : l < a) : R 1 a (s.value a+l) :=
    rowOne_between hR h1 (hA.trans le_self_add) ((isNormal_add_right _).monotone hl.le) h
  have hOne := Ordinal.one_lt_of_isSuccLimit hL
  obtain ⟨y,hy,hPos,_⟩ := scale_index_for_reach hR h1 G hG s hBase a 1 hOne (hS 1 hOne)
  have hd : ((ω : Ord)^a)∣y := (limit_power_dvd hL).mpr (fun l hl _ => by
    obtain ⟨z,hz,_,hD⟩ := scale_index_for_reach hR h1 G hG s hBase a l hl (hS l hl)
    have he : y=z := hG.strictMono.injective (hy.trans hz.symm)
    simpa only [he] using hD)
  have hAY : a ≤ y := hE ▸ positive_dvd_le (hPos zero_lt_one) hd
  have hYA : y ≤ a := hy ▸ Ordinal.IsNormal.le_apply hG
  exact (le_antisymm hAY hYA).symm ▸ hy

end Proofs.N61
