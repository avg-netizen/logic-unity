import LogicUnity.Lanes.AstraA5.SecondGadget
import LogicUnity.Lanes.AstraA5.Sequences
import LogicUnity.Lanes.AstraA3.Domination

/-! Calibrating the third operator rank P₃ = B₃(g₀)(0) against the base hierarchy
F_a = `level a` and the second gadget `secondOrdinal`.

* P₂ = Λ = F_ω(0).
* P₃ = sup_n h_n(0) with h_n = (B₂)ⁿ(g₀).
* P₃ is itself a joint point (F_j(P₃) = P₃ for all j < P₃) and a limit of joint
  points; in particular secondOrdinal (the least joint point) is strictly below it. -/
namespace LogicUnity.Lanes.OpusA4

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5
open LogicUnity.Lanes.AstraA3.Domination

/-- (1) P₂ = Λ = F_ω(0). -/
theorem P2_eq_level_omega : B 2 (action 0) 0 = siblingOrdinal ∧ level ω 0 = siblingOrdinal := by
  refine ⟨two_zero,?_⟩
  rw [level_omega,lambda_zero]

/-- The finite B₂-iterates of g₀. `h 1 = doubleAction`. -/
noncomputable def h (n : ℕ) : Op := (B 2)^[n] (action 0)

theorem h_succ (n : ℕ) : h (n+1) = B 2 (h n) := Function.iterate_succ_apply' ..

theorem h_one : h 1 = doubleAction := rfl

theorem h_exp : ∀ n, Exp (h n)
  | 0 => (calibrates 0).expansive
  | n+1 => by rw [h_succ]; exact fun s => (h_exp n s).trans (raises_B 2 _ (h_exp n) s)

theorem h_mono : ∀ n, Monotone (h n)
  | 0 => fun _ _ e => base_rel 0 e zero_le
  | n+1 => by
    rw [h_succ]
    have r : Rel 0 (h n) (h n) := fun _ _ e _ => h_mono n e
    exact fun _ _ e => B_over 2 (le_refl 0) r (h_exp n) e zero_le

theorem h_strict_index (s : O) : StrictMono (fun n => h n s) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [h_succ]; exact raises_B 2 _ (h_exp n) s

/-- (2a) P₃ is the supremum of the finite B₂-iterates at 0. -/
theorem P3_eq_iSup : B 3 (action 0) 0 = ⨆ n : ℕ, h n 0 := by
  have finite (n : ℕ) : it (B 2) n (action 0) = h n := by
    induction n with
    | zero => exact iter_zero ..
    | succ n ih => rw [Nat.cast_succ,iter_succ,ih,h_succ]
  change it (B 2) (ω^ω^(0 : O)) (action 0) 0 = _
  rw [opow_zero,opow_one,iter_limit _ _ isSuccLimit_omega0]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro k
    obtain ⟨n,e⟩ := lt_omega0.1 k.2
    rw [e,finite]
    exact Ordinal.le_iSup (fun n => h n 0) n
  · apply Ordinal.iSup_le
    intro n
    rw [← finite]
    exact Ordinal.le_iSup (fun k : Set.Iio ω => it (B 2) k.1 (action 0) 0) ⟨n,natCast_lt_omega0 n⟩

theorem h_lt_P3 (n : ℕ) : h n 0 < B 3 (action 0) 0 := by
  rw [P3_eq_iSup]
  exact (h_strict_index 0 (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup (fun n => h n 0) (n+1))

/-- Joint points are closed under increasing ω-sups. -/
theorem joint_iSup {u : ℕ → O} (mono : Monotone u) (hu : ∀ n, Joint (u n)) :
    Joint (⨆ n, u n) := by
  refine ⟨(hu 0).1.trans_le (Ordinal.le_iSup u 0),?_⟩
  intro j hj
  obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.1 hj
  have hn := (level_properties j).1
  apply le_antisymm _ hn.strictMono.le_apply
  rw [hn.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  have fixed := (hu (max n k)).2 j (hk.trans_le (mono (le_max_right n k)))
  exact (hn.monotone (mono (le_max_left n k))).trans
    (fixed.le.trans (Ordinal.le_iSup u (max n k)))

/-- One B₂-step past h_{m+1}(0) already contains the next joint point above it. -/
theorem jointAbove_le_next (m : ℕ) : jointAbove (h (m+1) 0) ≤ h (m+2) 0 := by
  let g := h (m+1)
  have below : ∀ x, doubleAction x ≤ g x := fun x => by
    rw [← h_one]
    exact (h_strict_index x).monotone (by omega : 1 ≤ m+1)
  have iter (k : ℕ) : doubleAction^[k] (g 0) ≤ g^[k+1] 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' g (k+1)]
      exact ((h_mono 1) ih).trans (below _)
  have hier : Hier g 1 0 ≤ B 2 g 0 := by
    have e : B 0 g 0 = Hier g 1 0 := by
      change Hier g (ω^(0 : O)) 0 = _; rw [opow_zero]
    rw [← e]
    exact (strict_B (h_exp (m+1)) 0).monotone (by decide : 0 ≤ 2)
  change Hier doubleAction 1 (g 0) ≤ h (m+1+1) 0
  rw [h_succ,Hier_one]
  apply Ordinal.iSup_le
  intro k
  refine (iter k).trans (le_trans ?_ hier)
  rw [Hier_one]
  exact Ordinal.le_iSup (fun n : ℕ => g^[n] (0 : O)) (k+1)

/-- The joint points v n = jointAbove(h_{n+1}(0)) interleave with the iterates. -/
theorem interleave (n : ℕ) :
    h (n+1) 0 < jointAbove (h (n+1) 0) ∧ jointAbove (h (n+1) 0) ≤ h (n+2) 0 :=
  ⟨(jointAbove_least _).1.1,jointAbove_le_next n⟩

theorem P3_eq_iSup_joint : B 3 (action 0) 0 = ⨆ n : ℕ, jointAbove (h (n+1) 0) := by
  apply le_antisymm
  · rw [P3_eq_iSup]
    apply Ordinal.iSup_le
    intro n
    exact ((h_strict_index 0).monotone (Nat.le_succ n)).trans ((interleave n).1.le.trans
      (Ordinal.le_iSup (fun n : ℕ => jointAbove (h (n+1) 0)) n))
  · exact Ordinal.iSup_le fun n => (interleave n).2.trans (h_lt_P3 (n+2)).le

/-- (2b) P₃ is a joint point: F_j(P₃) = P₃ for every j < P₃. -/
theorem P3_joint : Joint (B 3 (action 0) 0) := by
  rw [P3_eq_iSup_joint]
  apply joint_iSup
  · apply monotone_nat_of_le_succ
    intro n
    exact (interleave n).2.trans (interleave (n+1)).1.le
  · exact fun n => (jointAbove_least _).1.2

/-- (2c) P₃ is a limit of joint points. -/
theorem P3_limit_joint {x : O} (hx : x < B 3 (action 0) 0) :
    ∃ z, Joint z ∧ x < z ∧ z < B 3 (action 0) 0 := by
  rw [P3_eq_iSup] at hx
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 hx
  refine ⟨jointAbove (h (n+1) 0),(jointAbove_least _).1.2,?_,?_⟩
  · exact (hn.trans ((h_strict_index 0) (Nat.lt_succ_self n))).trans (interleave n).1
  · exact (interleave n).2.trans_lt (h_lt_P3 (n+2))

/-- (2d) The exact position of the second gadget: least joint point, strictly below P₃,
and P₃ is not the least joint point above any smaller ordinal. -/
theorem second_lt_P3 : secondOrdinal < B 3 (action 0) 0 := by
  obtain ⟨z,hz,_,hlt⟩ := P3_limit_joint (x := 0) (zero_le.trans_lt P3_joint.1)
  exact (second_least.2 hz).trans_lt hlt

theorem P3_ne_jointAbove {x : O} (hx : x < B 3 (action 0) 0) :
    jointAbove x ≠ B 3 (action 0) 0 := by
  intro e
  obtain ⟨z,hz,hxz,hlt⟩ := P3_limit_joint hx
  exact (((jointAbove_least x).2 ⟨hxz,hz⟩).trans_lt hlt).ne e

theorem P3_ne_second : secondOrdinal ≠ B 3 (action 0) 0 := second_lt_P3.ne


/-- (2e) P₃ is closed under every B₂-iterate h_n. -/
theorem P3_closed (n : ℕ) {x : O} (hx : x < B 3 (action 0) 0) : h n x < B 3 (action 0) 0 := by
  rw [P3_eq_iSup] at hx
  obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.1 hx
  let M := max n k
  have h1 : h n x ≤ h M (h M 0) :=
    ((h_strict_index x).monotone (le_max_left n k)).trans
      (h_mono M (hk.le.trans ((h_strict_index 0).monotone (le_max_right n k))))
  have h2 : h M (h M 0) ≤ h (M+1) 0 := by
    have e : B 0 (h M) 0 = Hier (h M) 1 0 := by
      change Hier (h M) (ω^(0 : O)) 0 = _; rw [opow_zero]
    have two : h M (h M 0) ≤ Hier (h M) 1 0 := by
      rw [Hier_one]; exact Ordinal.le_iSup (fun n : ℕ => (h M)^[n] (0 : O)) 2
    rw [h_succ,← e] at *
    exact two.trans ((strict_B (h_exp M) 0).monotone (by decide : 0 ≤ 2))
  exact (h1.trans h2).trans_lt (h_lt_P3 (M+1))

/-- (2f) Intrinsic characterization on the operator side: P₃ is the least positive
ordinal closed under every finite B₂-iterate of g₀ (the analogue of Λ = sup_n action n 0). -/
theorem P3_least_closed :
    IsLeast {z : O | 0 < z ∧ ∀ n : ℕ, ∀ x < z, h n x < z} (B 3 (action 0) 0) := by
  refine ⟨⟨P3_joint.1,fun n _ hx => P3_closed n hx⟩,?_⟩
  rintro z ⟨hz,hc⟩
  rw [P3_eq_iSup]
  exact Ordinal.iSup_le fun n => (hc n 0 hz).le

/-- (2g) The transfinite iterates of the joint-successor stay below P₃: for a < P₃,
Hier doubleAction a 0 (Hier doubleAction 1 = jointAbove) is below P₃. -/
theorem hier_joint_lt_P3 {a : O} (ha : a < B 3 (action 0) 0) :
    Hier doubleAction a 0 < B 3 (action 0) 0 := by
  have mono : Monotone (Hier (h 1) (ω^a)) := by
    have r : Rel 0 (h 1) (h 1) := fun _ _ e _ => h_mono 1 e
    exact fun _ _ e => rel_hier r (h_exp 1) (ω^a) e zero_le
  have s1 : Hier (h 1) a 0 ≤ Hier (h 1) (ω^a) a :=
    (Hier_idx_mono (h_exp 1) 0 (right_le_opow a one_lt_omega0)).trans (mono zero_le)
  have s2 : Hier (h 1) (ω^a) a ≤ h 2 a := by
    change B 0 (h 1) a ≤ B 2 (h 1) a
    exact (strict_B (h_exp 1) a).monotone (by decide : 0 ≤ 2)
  exact (s1.trans s2).trans_lt (P3_closed 2 ha)

end LogicUnity.Lanes.OpusA4

#print axioms LogicUnity.Lanes.OpusA4.P2_eq_level_omega
#print axioms LogicUnity.Lanes.OpusA4.P3_eq_iSup
#print axioms LogicUnity.Lanes.OpusA4.P3_eq_iSup_joint
#print axioms LogicUnity.Lanes.OpusA4.P3_joint
#print axioms LogicUnity.Lanes.OpusA4.P3_limit_joint
#print axioms LogicUnity.Lanes.OpusA4.second_lt_P3
#print axioms LogicUnity.Lanes.OpusA4.P3_ne_jointAbove
#print axioms LogicUnity.Lanes.OpusA4.P3_closed
#print axioms LogicUnity.Lanes.OpusA4.P3_least_closed
#print axioms LogicUnity.Lanes.OpusA4.hier_joint_lt_P3
