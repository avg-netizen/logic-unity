import LogicUnity.Lanes.OpusA4.Generic
import LogicUnity.Lanes.OpusA4.ThirdRank

/-! The level-d joint-fixed-point hierarchy behind P₃ = B₃(g₀)(0).

`jcal f a = lev f (ω·a) 0` is a normal function whose fixed points are exactly the
f-joint points (`jcal_fixed_iff`). Starting from f₀ = ω^· and iterating
f_{n+1} = jcal f_n, the pair (f_n, h_n) is calibrated for every n, where
h_n = (B₂)ⁿ(g₀) (`cal`). Consequences:

* `second_least_fam`: secondOrdinal is the least fixed point of f₁;
* `h_succ_zero`: h_{n+1}(0) = lev f_n ω 0 (the "F_ω(0)" of the n-th hierarchy;
  n = 0 is P₂ = Λ = F_ω(0));
* `P3_least_common`: P₃ = B₃(g₀)(0) is the least ordinal fixed by every f_{n+1},
  i.e. the least z that is an f_n-joint point for every n — the analogue one level
  up of `sibling_least` (Λ = least common fixed point of the `scale n`). -/
namespace LogicUnity.Lanes.OpusA4

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5
open LogicUnity.Lanes.AstraA3.Domination

variable {f g : Op}

theorem lev_zero_mono (c : Calibrates f g) {j a : O} (h : j ≤ a) : lev f j 0 ≤ lev f a 0 := by
  induction a using Ordinal.limitRecOn generalizing j with
  | zero => rw [le_zero_iff.1 h]
  | add_one a ih =>
    rcases h.lt_or_eq with hlt | rfl
    · rw [lev_succ]
      change _ ≤ veblenWith (lev f a) 0 0
      rw [veblenWith_zero]
      exact ih (Order.lt_add_one_iff.1 hlt)
    · exact le_rfl
  | limit l hl _ =>
    rcases h.lt_or_eq with hlt | rfl
    · have fix := (range_lev_limit c hl).1 ⟨0,rfl⟩ j hlt
      exact ((lev_properties c j).1.monotone zero_le).trans fix.le
    · exact le_rfl

theorem lev_limit_le (c : Calibrates f g) {l z : O} (hl : IsSuccLimit l)
    (hz : ∀ j < l, lev f j z = z) : lev f l 0 ≤ z := by
  obtain ⟨b,rfl⟩ := (range_lev_limit c hl).2 hz
  exact (lev_properties c l).1.monotone zero_le

/-- The joint calibrator a ↦ F_{ω·a}(0) over the base f. -/
noncomputable def jcal (f : Op) (a : O) : O := lev f (ω*a) 0

theorem jcal_zero : jcal f 0 = f 0 := by rw [jcal,mul_zero,lev_zero]

theorem jcal_lt_succ (c : Calibrates f g) (a : O) : jcal f a < jcal f (a+1) := by
  have hl : IsSuccLimit (ω*a+ω) := isSuccLimit_add _ isSuccLimit_omega0
  have e : ω*(a+1) = ω*a+ω := mul_add_one ω a
  rw [jcal,jcal,e]
  have lt : ω*a < ω*a+ω := (lt_add_iff_pos_right _).2 omega0_pos
  have le := lev_zero_mono c lt.le (f := f)
  refine lt_of_le_of_ne le fun eq => ?_
  have fix := (range_lev_limit c hl).1 ⟨0,rfl⟩ (ω*a) lt
  rw [← eq] at fix
  have := (lev_properties c (ω*a)).1.strictMono.injective fix
  exact (lev_properties c (ω*a)).2.ne' this

theorem jcal_strict (c : Calibrates f g) : StrictMono (jcal f) := by
  intro a b hab
  exact (jcal_lt_succ c a).trans_le (lev_zero_mono c
    ((isNormal_mul_right omega0_pos).strictMono.monotone (Order.add_one_le_of_lt hab)))

theorem jcal_normal (c : Calibrates f g) : IsNormal (jcal f) := by
  refine isNormal_iff.2 ⟨jcal_strict c,fun o ho x hx => ?_⟩
  haveI : Nonempty (Set.Iio o) := ⟨⟨0,pos_iff_ne_zero.2 ho.ne_bot⟩⟩
  let s := ⨆ b : Set.Iio o, jcal f b.1
  have hlo : IsSuccLimit (ω*o) := isSuccLimit_mul_right omega0_pos ho
  have fixed : ∀ j < ω*o, lev f j s = s := by
    intro j hj
    obtain ⟨b0,hb0,hj0⟩ := (lt_mul_iff_of_isSuccLimit ho).1 hj
    have hn := (lev_properties c j).1
    apply le_antisymm _ hn.strictMono.le_apply
    rw [hn.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro b
    let m := max b.1 b0 + 1
    have hm : m < o := ho.add_one_lt (max_lt b.2 hb0)
    have hlm : IsSuccLimit (ω*m) := by
      rw [show ω*m = ω*(max b.1 b0)+ω from mul_add_one ω _]
      exact isSuccLimit_add _ isSuccLimit_omega0
    have jm : j < ω*m := hj0.trans_le ((isNormal_mul_right omega0_pos).strictMono.monotone
      ((le_max_right b.1 b0).trans (lt_add_one _).le))
    have fx := (range_lev_limit c hlm).1 ⟨0,rfl⟩ j jm
    exact (hn.monotone ((jcal_strict c).monotone ((le_max_left b.1 b0).trans (lt_add_one _).le))).trans
      (fx.le.trans (Ordinal.le_iSup (fun b : Set.Iio o => jcal f b.1) ⟨m,hm⟩))
  exact (lev_limit_le c hlo fixed).trans (Ordinal.iSup_le fun b => hx b.1 b.2)

theorem jcal_pos (c : Calibrates f g) : 0 < jcal f 0 := by rw [jcal_zero]; exact c.positive

theorem jcal_fixed_iff (c : Calibrates f g) (z : O) : jcal f z = z ↔ JointW f z := by
  constructor
  · intro e
    have hz : 0 < z := (jcal_pos c).trans_le (((jcal_strict c).monotone zero_le).trans e.le)
    have hl : IsSuccLimit (ω*z) := isSuccLimit_mul_left isSuccLimit_omega0 hz
    have fix := (range_lev_limit c hl).1 ⟨0,e⟩
    exact ⟨hz,fun j hj => fix j (hj.trans_le (isNormal_mul_right omega0_pos).strictMono.le_apply)⟩
  · intro hz
    have eps : ω^z = z := lev_epsilon c (hz.2 0 hz.1)
    have big := large_of_epsilon hz.1 eps
    have hw : ω ≤ z := by
      have : ω ≤ ω^(2 : O) := by
        nth_rw 1 [← opow_one ω]
        exact opow_le_opow_right omega0_pos (by norm_num)
      exact this.trans big.2.le
    have mz : ω*z = z := by
      nth_rw 2 [← eps]; nth_rw 1 [← eps]
      rw [← opow_one_add,one_add_of_omega0_le hw]
    have hl : IsSuccLimit z := eps ▸ isSuccLimit_opow_left isSuccLimit_omega0 hz.1.ne'
    apply le_antisymm
    · rw [jcal,mz]; exact lev_limit_le c hl hz.2
    · exact (jcal_strict c).le_apply

/-- f₀ = ω^·, f_{n+1} = jcal f_n. -/
noncomputable def fam : ℕ → Op
  | 0 => scale 0
  | n+1 => jcal (fam n)

theorem cal : ∀ n, Calibrates (fam n) (h n)
  | 0 => calibrates 0
  | n+1 => by
    rw [h_succ]
    have c := cal n
    exact recalibrate c (jcal_normal c) (jcal_pos c) (jcal_fixed_iff c)

theorem fam_fixed_iff (n : ℕ) (z : O) : fam (n+1) z = z ↔ JointW (fam n) z :=
  jcal_fixed_iff (cal n) z

theorem jointW_base (z : O) : JointW (fam 0) z ↔ Joint z := by
  change JointW (scale 0) z ↔ Joint z
  unfold JointW Joint; rw [lev_base]

/-- The second gadget is the least fixed point of f₁. -/
theorem second_least_fam : IsLeast {z : O | fam 1 z = z} secondOrdinal := by
  refine ⟨(fam_fixed_iff 0 _).2 ((jointW_base _).2 second_least.1),fun z hz => ?_⟩
  exact second_least.2 ((jointW_base _).1 ((fam_fixed_iff 0 z).1 hz))

/-- h_{n+1}(0) is the F_ω(0) of the n-th hierarchy. -/
theorem h_succ_zero (n : ℕ) : h (n+1) 0 = lev (fam n) ω 0 := by
  rw [h_succ]; exact B2_zero (cal n)

theorem jointW_iSup (c : Calibrates f g) {u : ℕ → O} (mono : Monotone u)
    (hu : ∀ n, JointW f (u n)) : JointW f (⨆ n, u n) := by
  refine ⟨(hu 0).1.trans_le (Ordinal.le_iSup u 0),?_⟩
  intro j hj
  obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.1 hj
  have hn := (lev_properties c j).1
  apply le_antisymm _ hn.strictMono.le_apply
  rw [hn.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  have fixed := (hu (max n k)).2 j (hk.trans_le (mono (le_max_right n k)))
  exact (hn.monotone (mono (le_max_left n k))).trans
    (fixed.le.trans (Ordinal.le_iSup u (max n k)))

theorem hier_le_next {n m : ℕ} (hnm : n ≤ m) : Hier (h (n+1)) 1 (h (m+1) 0) ≤ h (m+2) 0 := by
  let g := h (m+1)
  have below : ∀ x, h (n+1) x ≤ g x := fun x =>
    (h_strict_index x).monotone (by omega : n+1 ≤ m+1)
  have iter (k : ℕ) : (h (n+1))^[k] (g 0) ≤ g^[k+1] 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' g (k+1)]
      exact ((h_mono (n+1)) ih).trans (below _)
  have hier : Hier g 1 0 ≤ B 2 g 0 := by
    have e : B 0 g 0 = Hier g 1 0 := by
      change Hier g (ω^(0 : O)) 0 = _; rw [opow_zero]
    rw [← e]
    exact (strict_B (h_exp (m+1)) 0).monotone (by decide : 0 ≤ 2)
  change Hier (h (n+1)) 1 (g 0) ≤ h (m+1+1) 0
  rw [h_succ (m+1),Hier_one]
  apply Ordinal.iSup_le
  intro k
  refine (iter k).trans (le_trans ?_ hier)
  rw [Hier_one]
  exact Ordinal.le_iSup (fun n : ℕ => g^[n] (0 : O)) (k+1)

theorem P3_jointW (n : ℕ) : JointW (fam n) (B 3 (action 0) 0) := by
  let v := fun k : ℕ => Hier (h (n+1)) 1 (h (n+k+1) 0)
  have least (k : ℕ) := B2_hier_least (cal n) (h (n+k+1) 0)
  rw [← h_succ] at least
  have lo (k : ℕ) : h (n+k+1) 0 < v k := (least k).1.1
  have hi (k : ℕ) : v k ≤ h (n+k+2) 0 := hier_le_next (by omega)
  have eq : B 3 (action 0) 0 = ⨆ k, v k := by
    apply le_antisymm
    · rw [P3_eq_iSup]
      exact Ordinal.iSup_le fun k => ((h_strict_index 0).monotone (by omega : k ≤ n+k+1)).trans
        ((lo k).le.trans (Ordinal.le_iSup v k))
    · exact Ordinal.iSup_le fun k => (hi k).trans (h_lt_P3 (n+k+2)).le
  rw [eq]
  apply jointW_iSup (cal n)
  · apply monotone_nat_of_le_succ
    intro k
    exact (hi k).trans ((show n+k+2 = n+(k+1)+1 by omega) ▸ (lo (k+1)).le)
  · exact fun k => (least k).1.2

/-- (Main) P₃ = B₃(g₀)(0) is the least common fixed point of f₁, f₂, f₃, … -/
theorem P3_least_common :
    IsLeast {z : O | ∀ n : ℕ, fam (n+1) z = z} (B 3 (action 0) 0) := by
  refine ⟨fun n => (fam_fixed_iff n _).2 (P3_jointW n),?_⟩
  intro z hz
  have hj (n : ℕ) : JointW (fam n) z := (fam_fixed_iff n z).1 (hz n)
  have closed : ∀ n : ℕ, ∀ x < z, h n x < z := by
    intro n
    cases n with
    | zero =>
      intro x hx
      have eps : ω^z = z := lev_epsilon (cal 0) ((hj 0).2 0 (hj 0).1)
      have princ : IsPrincipal (· + ·) z := by rw [← eps]; exact isPrincipal_add_omega0_opow _
      exact princ hx (((isNormal_opow one_lt_omega0).strictMono hx).trans_eq eps)
    | succ n =>
      intro x hx
      rw [h_succ]
      exact B2_below (cal n) (hj n) hx
  rw [P3_eq_iSup]
  exact Ordinal.iSup_le fun n => (closed n 0 (hj 0).1).le

theorem P3_least_jointW :
    IsLeast {z : O | ∀ n : ℕ, JointW (fam n) z} (B 3 (action 0) 0) :=
  ⟨P3_jointW,fun z hz => P3_least_common.2 fun n => (fam_fixed_iff n z).2 (hz n)⟩

end LogicUnity.Lanes.OpusA4

#print axioms LogicUnity.Lanes.OpusA4.jcal_normal
#print axioms LogicUnity.Lanes.OpusA4.jcal_fixed_iff
#print axioms LogicUnity.Lanes.OpusA4.cal
#print axioms LogicUnity.Lanes.OpusA4.second_least_fam
#print axioms LogicUnity.Lanes.OpusA4.h_succ_zero
#print axioms LogicUnity.Lanes.OpusA4.P3_jointW
#print axioms LogicUnity.Lanes.OpusA4.P3_least_common
#print axioms LogicUnity.Lanes.OpusA4.P3_least_jointW
