import LogicUnity.Lanes.AstraA2.Endpoint
import LogicUnity.Lanes.AstraA.LimitAction

namespace LogicUnity.Lanes.AstraA2.Operators
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA

abbrev Op := O → O

/-- Transfinite iteration at operator type, using pointwise suprema at limits. -/
noncomputable def it (T : Op → Op) (i : O) (g : Op) : Op :=
  Ordinal.limitRecOn i g (fun _ h => T h) (fun l _ ih s => ⨆ j : Set.Iio l, ih j.1 j.2 s)

noncomputable def B : ℕ → Op → Op
  | 0 => Delta
  | d+1 => fun g s => it (B d) (ω^ω^s) g s

theorem one_eq : B 1 = push := rfl

private theorem it_zero (T : Op → Op) (g : Op) : it T 0 g = g := by
  unfold it; rw [limitRecOn_zero]
private theorem it_succ (T : Op → Op) (g : Op) (i : O) : it T (i+1) g = T (it T i g) := by
  unfold it; rw [limitRecOn_add_one]
private theorem it_lim (T : Op → Op) (g : Op) {i : O} (hi : IsSuccLimit i) (s : O) :
    it T i g s = ⨆ j : Set.Iio i, it T j.1 g s := by
  unfold it; rw [limitRecOn_limit _ _ _ _ hi]

def Exp (g : Op) := ∀ s, s < g s
def Raises (T : Op → Op) := ∀ g, Exp g → ∀ s, g s < T g s

theorem it_exp {T : Op → Op} (ht : Raises T) {g : Op} (hg : Exp g) (i : O) : Exp (it T i g) := by
  induction i using Ordinal.limitRecOn with
  | zero => rwa [it_zero]
  | add_one i ih => rw [it_succ]; exact fun s => (ih s).trans (ht _ ih s)
  | limit i hi ih =>
    intro s
    have h0 : (0 : O) < i := pos_iff_ne_zero.2 hi.ne_bot
    rw [it_lim _ _ hi]
    exact (ih 0 h0 s).trans_le (Ordinal.le_iSup (fun k : Set.Iio i => it T k.1 g s) ⟨0,h0⟩)

theorem it_strict {T : Op → Op} (ht : Raises T) {g : Op} (hg : Exp g) (s : O) :
    StrictMono (fun i => it T i g s) := by
  intro a b
  induction b using Ordinal.limitRecOn with
  | zero => intro h; exact (not_lt_bot h).elim
  | add_one b ih =>
    intro h
    have inc : it T b g s < it T (b+1) g s := by rw [it_succ]; exact ht _ (it_exp ht hg b) s
    rcases (Order.lt_add_one_iff.1 h).lt_or_eq with h | rfl
    · exact (ih h).trans inc
    · exact inc
  | limit b hb ih =>
    intro h
    have h' := hb.succ_lt h
    rw [Order.succ_eq_add_one] at h'
    exact (ih _ h' (lt_add_one a)).trans_le (by
      change it T (a+1) g s ≤ it T b g s
      rw [it_lim _ _ hb]; exact Ordinal.le_iSup (fun k : Set.Iio b => it T k.1 g s) ⟨a+1,h'⟩)

theorem raises_B : ∀ d, Raises (B d)
  | 0 => by
    intro g hg s
    change g s < Hier g (ω^s) s
    have H := Hier_strict hg s (opow_pos s omega0_pos)
    rwa [Hier_zero] at H
  | d+1 => by
    intro g hg s
    have H := it_strict (raises_B d) hg s (opow_pos (ω^s) omega0_pos)
    change it (B d) 0 g s < it (B d) _ g s at H
    rwa [it_zero] at H

theorem strict_B {g : Op} (hg : Exp g) (s : O) : StrictMono (fun d => B d g s) := by
  apply strictMono_nat_of_lt_succ
  intro d
  have h := it_strict (raises_B d) hg s
  have big : (1 : O) < ω^ω^s := one_lt_opow.2 ⟨one_lt_omega0,(opow_pos s omega0_pos).ne'⟩
  have one : it (B d) 1 g = B d g := by
    have H := it_succ (B d) g 0
    simpa only [zero_add,it_zero] using H
  exact one ▸ h big

theorem it_finite (n : ℕ) : it (B 1) n (action 0) = action n := by
  induction n with
  | zero => exact it_zero _ _
  | succ n ih => rw [Nat.cast_succ,it_succ,ih,one_eq]; rfl

theorem it_omega (s : O) : it (B 1) ω (action 0) s = limitAction s := by
  rw [it_lim _ _ isSuccLimit_omega0,limitAction]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro k
    obtain ⟨n,e⟩ := lt_omega0.1 k.2
    rw [e,it_finite]
    exact Ordinal.le_iSup (fun n => action n s) n
  · apply Ordinal.iSup_le
    intro n
    rw [← it_finite]
    exact Ordinal.le_iSup (fun k : Set.Iio ω => it (B 1) k.1 (action 0) s) ⟨n,natCast_lt_omega0 n⟩

theorem two_zero : B 2 (action 0) 0 = siblingOrdinal := by
  change it (B 1) (ω^ω^(0 : O)) (action 0) 0 = _
  rw [opow_zero,opow_one,it_omega]; rfl

theorem two_positive {s : O} (hs : 0 < s) : siblingOrdinal < B 2 (action 0) s := by
  have h : ω < ω^ω^s := by
    nth_rw 1 [← opow_one ω]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (one_lt_opow.2 ⟨one_lt_omega0,hs.ne'⟩)
  have H := it_strict (raises_B 1) (calibrates 0).expansive s h
  dsimp only at H
  rw [it_omega] at H
  exact (sibling_least.2 (limitAction_next s).1.2).trans_lt H

/-- A genuine scale test at the third iterate: the candidate already reaches
the next common fixed point strictly above Λ. -/
theorem three_lower : limitAction siblingOrdinal ≤ B 3 (action 0) 0 := by
  let g := B 2 (action 0)
  have hg : Exp g := fun s => ((calibrates 0).expansive s).trans (raises_B 2 _ (calibrates 0).expansive s)
  have hl : 0 < siblingOrdinal := zero_le.trans_lt gamma_one_lt_sibling
  have hidx : ω ≤ ω^ω^siblingOrdinal := by
    nth_rw 1 [← opow_one ω]
    exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos))
  have hlo := (it_strict (raises_B 1) (calibrates 0).expansive siblingOrdinal).monotone hidx
  change it (B 1) ω (action 0) siblingOrdinal ≤ g siblingOrdinal at hlo
  rw [it_omega] at hlo
  have two : g (g 0) ≤ B 0 g 0 := by
    change _ ≤ Hier g (ω^(0 : O)) 0
    rw [opow_zero,Hier_one]
    exact Ordinal.le_iSup (fun n : ℕ => g^[n] (0 : O)) 2
  have g0 : g 0 = siblingOrdinal := two_zero
  rw [g0] at two
  have twoSteps : it (B 2) (2 : O) (action 0) = B 2 g := by
    rw [show (2 : O) = (0+1)+1 by norm_num,it_succ,it_succ,it_zero]
  have upper := (it_strict (raises_B 2) (calibrates 0).expansive 0).monotone
    (natCast_lt_omega0 2).le
  change it (B 2) 2 (action 0) 0 ≤ it (B 2) ω (action 0) 0 at upper
  rw [twoSteps] at upper
  change _ ≤ it (B 2) (ω^ω^(0 : O)) (action 0) 0
  rw [opow_zero,opow_one]
  exact hlo.trans (two.trans (((strict_B hg 0).monotone (by decide : 0 ≤ 2)).trans upper))

theorem four_scale_test : ownerLimit*2 < B 4 (action 0) 0 := by
  let θ := limitAction siblingOrdinal
  have above : siblingOrdinal < θ := (limitAction_next _).1.1
  have fix : ω^θ = θ := (limitAction_next _).1.2 0
  have hpos : 0 < θ := zero_le.trans_lt above
  have hone : 1 < θ := (one_lt_opow.2 ⟨one_lt_omega0,hpos.ne'⟩).trans_eq fix
  have homega : ω < θ := by
    have H := ((isNormal_opow one_lt_omega0).strictMono hone).trans_eq fix
    simpa using H
  have princ : IsPrincipal (· * ·) θ := by
    have H := isPrincipal_mul_omega0_opow_opow θ
    rwa [fix,fix] at H
  have hΘ : ownerLimit < θ := ((isNormal_opow one_lt_omega0).strictMono (princ above homega)).trans_eq fix
  have h2 : (2 : O) < θ := (show (2 : O) < ω by exact_mod_cast natCast_lt_omega0 2).trans homega
  exact ((princ hΘ h2).trans_le three_lower).trans ((strict_B (calibrates 0).expansive 0) (by decide : 3 < 4))

/-- Intrinsic candidate. The link to rows requires the flat-family hypothesis below. -/
noncomputable def predicted (d : ℕ) : O := ω^ω^(B d (action 0) 0)
noncomputable def candidate : O := ⨆ d, predicted d

theorem child_of_flat (H : ∀ m : ℕ, HasRankRaw (CopyChild.flat (2^(m+1))) (predicted (2^(m+1)))) :
    HasRankRaw copyWithChild candidate := by
  have mon : Monotone predicted := fun i j hij => opow_le_opow_right omega0_pos
    (opow_le_opow_right omega0_pos ((strict_B (calibrates 0).expansive 0).monotone hij))
  have e : (⨆ m : ℕ, predicted (2^(m+1))) = candidate := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => Ordinal.le_iSup predicted _
    · apply Ordinal.iSup_le
      intro n
      exact (mon (show n ≤ 2^(n+1) by
        exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))).trans
          (Ordinal.le_iSup (fun m : ℕ => predicted (2^(m+1))) n)
  rw [← e]
  exact .lim _ _ (by decide) (fun m => CopyChild.E_child (m+1)) H

end LogicUnity.Lanes.AstraA2.Operators

#print axioms LogicUnity.Lanes.AstraA2.Operators.strict_B
#print axioms LogicUnity.Lanes.AstraA2.Operators.two_zero
#print axioms LogicUnity.Lanes.AstraA2.Operators.two_positive
#print axioms LogicUnity.Lanes.AstraA2.Operators.child_of_flat

#print axioms LogicUnity.Lanes.AstraA2.Operators.three_lower
#print axioms LogicUnity.Lanes.AstraA2.Operators.four_scale_test
