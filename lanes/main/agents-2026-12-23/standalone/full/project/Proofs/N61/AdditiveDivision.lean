-- Origin: logic-lineages, module Proofs.N61.AdditiveDivision; 189 of 210 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.AdditiveShort

/-! # AdditiveDivision

11 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`CofinalMultiples`, `limit_of_cofinal_above`, `cofinalMultiples_iff`, `cofinal_principal_opow`,
`power_dvd_power`, `limit_power_dvd`, `ShortReach`, `shortReach_one_iff`, `exponent_dvd_of_reach`,
`additive_short_by_division`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

def CofinalMultiples (c y : Ord) : Prop :=
  ∀ x < y, ∃ q, x < c*q ∧ c*q < y

theorem limit_of_cofinal_above {a : Ord} (h0 : 0 < a)
    (h : ∀ x < a, ∃ y < a, x < y) : Order.IsSuccLimit a := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit a with hA|⟨p,rfl⟩|hA
  · exact False.elim (h0.ne' hA)
  · obtain ⟨y,hy,hyp⟩ := h p (Order.lt_succ p)
    exact False.elim (hyp.not_ge (Order.lt_succ_iff.mp hy))
  · exact hA

theorem cofinalMultiples_iff {c y : Ord} (hc : 0 < c) (hy : 0 < y) :
    CofinalMultiples c y ↔ c*ω ∣ y := by
  constructor
  · intro h
    let q := y / c
    have hQ : c*q = y := by
      apply le_antisymm (mul_div_le _ _)
      by_contra! hSmall
      obtain ⟨z,hz,hZY⟩ := h (c*q) hSmall
      exact hz.not_ge ((isNormal_mul_right hc).monotone ((mul_le_iff_le_div hc.ne').mp hZY.le))
    have hq0 : 0 < q := by
      by_contra! hZero
      have eq : q = 0 := le_antisymm hZero zero_le
      have y0 : y = 0 := by simpa only [eq,mul_zero] using hQ.symm
      exact hy.ne' y0
    have hq : Order.IsSuccLimit q := limit_of_cofinal_above hq0 (by
      intro p hp
      obtain ⟨z,hz,hzy⟩ := h (c*p) ((isNormal_mul_right hc).strictMono hp |>.trans_eq hQ)
      rw [← hQ] at hzy
      exact ⟨z,(isNormal_mul_right hc).strictMono.lt_iff_lt.mp hzy,
        (isNormal_mul_right hc).strictMono.lt_iff_lt.mp hz⟩)
    obtain ⟨t,ht⟩ := isSuccPrelimit_iff_omega0_dvd.mp hq.isSuccPrelimit
    exact ⟨t,by rw [mul_assoc,← ht,hQ]⟩
  · rintro ⟨t,ht⟩
    let q : Ord := ω*t
    have hQ : c*q = y := by rw [ht,mul_assoc]
    have hq0 : 0 < t := by
      apply pos_of_ne_zero
      intro h0
      rw [h0,mul_zero] at ht
      exact hy.ne' ht
    have hLim := Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hq0
    intro x hx
    rw [← hQ] at hx
    obtain ⟨p,hp,hep⟩ := ((isNormal_mul_right hc).lt_iff_exists_lt hLim).mp hx
    exact ⟨p,hep,((isNormal_mul_right hc).strictMono hp).trans_eq hQ⟩

theorem cofinal_principal_opow {y : Ord} :
    PrincipalCofinal (ω^y) ↔ Order.IsSuccLimit y := by
  let f := fun z : Ord => (ω : Ord)^z
  have hf : Order.IsNormal f := isNormal_opow one_lt_omega0
  constructor
  · intro h
    have hy : 0 < y := by
      apply pos_of_ne_zero
      intro h0
      rw [h0,opow_zero] at h
      obtain ⟨d,hd,hPos,_⟩ := h 0 zero_lt_one
      exact hPos.ne' (Order.lt_one_iff.mp hd)
    refine limit_of_cofinal_above hy (fun z hz => ?_)
    obtain ⟨d,hd,hd0,hdP⟩ := h (f z) (hf.strictMono hz)
    have hdPos : 0 < d := (zero_le : 0 ≤ f z).trans_lt hd0
    obtain ⟨v,rfl⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp hdP).resolve_left hdPos.ne'
    exact ⟨v,hf.strictMono.lt_iff_lt.mp hd,hf.strictMono.lt_iff_lt.mp hd0⟩
  · intro h x hx
    obtain ⟨d,hd,hxd⟩ := (hf.lt_iff_exists_lt h).mp hx
    exact ⟨f d,hf.strictMono hd,hxd,isPrincipal_add_omega0_opow _⟩

theorem power_dvd_power {a b : Ord} (h : a ≤ b) : ((ω : Ord)^a) ∣ (ω^b) :=
  ⟨ω^(b-a),by rw [← opow_add,Ordinal.add_sub_cancel_of_le h]⟩

theorem limit_power_dvd {l y : Ord} (hl : Order.IsSuccLimit l) :
    ((ω : Ord)^l) ∣ y ↔ ∀ z < l, 0 < z → (ω^z : Ord) ∣ y := by
  refine ⟨fun h z hz _ => (power_dvd_power hz.le).trans h,?_⟩
  intro h
  rw [Ordinal.dvd_iff_mod_eq_zero]
  let r : Ord := y % ω^l
  by_contra hr
  have hrlt : r < (ω : Ord)^l := Ordinal.mod_lt _ (Ordinal.opow_ne_zero _ omega0_ne_zero)
  obtain ⟨z,hz,hR⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt hl).mp hrlt
  let z' := max z 1
  have hz' : z' < l := max_lt hz (Ordinal.one_lt_of_isSuccLimit hl)
  have hrlt' : r < (ω : Ord)^z' := hR.trans_le ((isNormal_opow one_lt_omega0).monotone (le_max_left _ _))
  have hd := h z' hz' (zero_lt_one.trans_le (le_max_right _ _))
  have hh := Ordinal.mod_mod_of_dvd y (power_dvd_power hz'.le)
  rw [Ordinal.mod_eq_zero_of_dvd hd] at hh
  exact hr ((Ordinal.mod_eq_of_lt hrlt').symm.trans hh)

def ShortReach (a l : Ord) : Prop := ∃ y : Ord, 0 < y ∧ a = ω^y ∧ (ω^l : Ord) ∣ y

theorem shortReach_one_iff {R : Rows} (hR : presents (· ≤ 1) true R) (a : Ord) :
    R 1 a (a+1) ↔ ShortReach a 1 := by
  rw [← Order.succ_eq_add_one,rowOne_succ_iff_principal hR]
  constructor
  · rintro ⟨h0,hP,hC⟩
    obtain ⟨y,rfl⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp hP).resolve_left h0.ne'
    have hy := cofinal_principal_opow.mp hC
    refine ⟨y,hy.bot_lt,rfl,?_⟩
    simpa only [opow_one] using (isSuccPrelimit_iff_omega0_dvd.mp hy.isSuccPrelimit)
  · rintro ⟨y,hy,rfl,hD⟩
    have hw : ω ∣ y := by simpa only [opow_one] using hD
    have hl := (isSuccPrelimit_iff_omega0_dvd.mpr hw).isSuccLimit_of_not_isMin
      (fun h => hy.not_ge (h (zero_le : 0 ≤ y)))
    exact ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _,cofinal_principal_opow.mpr hl⟩

theorem shortReach_down {a p q : Ord} (h : p ≤ q) (hq : ShortReach a q) : ShortReach a p := by
  obtain ⟨s,hs,ha,hd⟩ := hq
  exact ⟨s,hs,ha,(power_dvd_power h).trans hd⟩

theorem exponent_dvd_of_reach {a l y : Ord} (ha : a = ω^y) (h : ShortReach a l) :
    ((ω : Ord)^l) ∣ y := by
  obtain ⟨z,hz,hAz,hd⟩ := h
  have he : y = z := (isNormal_opow one_lt_omega0).strictMono.injective (ha.symm.trans hAz)
  simpa only [he] using hd

theorem additive_short_by_division {R : Rows} (hR : presents (· ≤ 1) true R) (a l : Ord)
    (h0 : 0 < l) (hLa : l < a) :
    R 1 a (a+l) ↔ ShortReach a l := by
  revert l
  induction a using WellFoundedLT.induction with
  | ind a outer =>
    intro l
    induction l using WellFoundedLT.induction with
    | ind l inner =>
      intro h0 hLa
      rcases Ordinal.zero_or_succ_or_isSuccLimit l with rfl|⟨q,rfl⟩|hl
      · exact False.elim (lt_irrefl _ h0)
      · by_cases hq0 : q=0
        · subst q
          simpa only [Order.succ_eq_add_one,zero_add] using shortReach_one_iff hR a
        · have hq := pos_of_ne_zero hq0
          have hLt := Order.lt_succ q
          have hqa := hLt.trans hLa
          have he : a + Order.succ q = Order.succ (a+q) := by simp [Order.succ_eq_add_one,add_assoc]
          rw [he,rowOne_additive_short_succ_iff hR hq hqa]
          constructor
          · rintro ⟨hP,hRaq,hC⟩
            obtain ⟨y,hy,hAy,hD⟩ := (inner q hLt hq hqa).mp hRaq
            have hM : CofinalMultiples (ω^q) y := by
              intro x hx
              have hpx : (ω : Ord)^x < a := hAy.symm ▸ (isNormal_opow one_lt_omega0).strictMono hx
              obtain ⟨d,hd,hxd,hqd,_,hDq⟩ := hC (ω^x) hpx
              obtain ⟨z,_,hDz,t,ht⟩ := (outer d hd q hq hqd).mp hDq
              have hh : (ω : Ord)^x < (ω : Ord)^z := hDz ▸ hxd
              have hzz : (ω : Ord)^z < (ω : Ord)^y := hDz ▸ (hAy ▸ hd)
              have lz := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp hh
              have hz := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp hzz
              exact ⟨t,ht ▸ lz,ht ▸ hz⟩
            refine ⟨y,hy,hAy,?_⟩
            rw [Order.succ_eq_add_one,opow_add,opow_one]
            exact (cofinalMultiples_iff (opow_pos _ omega0_pos) hy).mp hM
          · rintro ⟨y,hy,hAy,hD⟩
            have hrq : ShortReach a q :=
              ⟨y,hy,hAy,(power_dvd_power hLt.le).trans hD⟩
            have hP : IsPrincipal (· + ·) a := hAy.symm ▸ isPrincipal_add_omega0_opow y
            refine ⟨hP,(inner q hLt hq hqa).mpr hrq,?_⟩
            have hm : CofinalMultiples ((ω : Ord)^q) y := by
              apply (cofinalMultiples_iff (opow_pos _ omega0_pos) hy).mpr
              simpa only [Order.succ_eq_add_one,opow_add,opow_one] using hD
            have hLim : Order.IsSuccLimit y := limit_of_cofinal_above hy (fun v hv => by
              obtain ⟨w,hw,hw'⟩ := hm v hv
              exact ⟨_,hw',hw⟩)
            intro p hp
            have hpq : max p q < (ω : Ord)^y := hAy ▸ max_lt hp hqa
            obtain ⟨z,hz,hpqz⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt hLim).mp hpq
            obtain ⟨t,ht,hty⟩ := hm z hz
            let j : Ord := ω^q*t
            let d : Ord := ω^j
            have hda : d < a := hAy.symm ▸ (isNormal_opow one_lt_omega0).strictMono hty
            have big : max p q < d := hpqz.trans ((isNormal_opow one_lt_omega0).strictMono ht)
            have hqd : q < d := (le_max_right _ _).trans_lt big
            refine ⟨d,hda,(le_max_left _ _).trans_lt big,hqd,isPrincipal_add_omega0_opow _,?_⟩
            exact (outer d hda q hq hqd).mpr ⟨j,(zero_le : 0 ≤ z).trans_lt ht,rfl,⟨t,rfl⟩⟩
      · have h1 : 1 < l := Ordinal.one_lt_of_isSuccLimit hl
        have hPos : a < a+l := lt_add_of_pos_right _ h0
        constructor
        · intro h
          have hR₁ := rowOne_between hR le_rfl le_self_add
            ((isNormal_add_right a).monotone h1.le) h
          obtain ⟨y,hy,hAy,_⟩ := (shortReach_one_iff hR a).mp hR₁
          refine ⟨y,hy,hAy,(limit_power_dvd hl).mpr (fun z hz hz0 => ?_)⟩
          have hRz := rowOne_between hR le_rfl le_self_add
            ((isNormal_add_right a).monotone hz.le) h
          exact exponent_dvd_of_reach hAy ((inner z hz hz0 (hz.trans hLa)).mp hRz)
        · intro h
          have hLim := isSuccLimit_add a hl
          apply rowOne_right_at_limit hR le_rfl hPos
            (fun p hp => hLim.isSuccPrelimit.lt_iff_exists_lt.mp hp)
          intro b hab hb
          let z := b-a
          have he : a+z = b := Ordinal.add_sub_cancel_of_le hab
          have hz : z < l := (isNormal_add_right a).strictMono.lt_iff_lt.mp (by simpa only [he] using hb)
          rcases eq_or_ne z 0 with hZ|hZ
          · have hB : a = b := by simpa only [hZ,add_zero] using he
            rw [← hB]
            exact row_reflexive hR Nat.one_pos le_rfl _
          · rw [← he]
            exact (inner z hz (pos_of_ne_zero hZ) (hz.trans hLa)).mpr (shortReach_down hz.le h)

end Proofs.N61
