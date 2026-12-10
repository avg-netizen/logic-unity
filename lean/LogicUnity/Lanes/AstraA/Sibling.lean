import LogicUnity.Lanes.AstraA.Pending

namespace LogicUnity.Lanes.AstraA
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5

theorem action_strict (x : O) : StrictMono fun n => action n x := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := MH_strict (calibrates n).expansive x (opow_pos (ω ^ x) omega0_pos)
  rwa [MH_zero] at h

/-- The common supremum of the finite diagonal rungs. -/
noncomputable def siblingOrdinal : O := ⨆ n : ℕ, action n 0

theorem sibling_formula : siblingOrdinal = ⨆ n : ℕ, scale (n+1) ω := by
  have hs (n : ℕ) : action (n+1) 0 = scale (n+1) ω := push_zero (calibrates n)
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact ((action_strict 0 (Nat.lt_succ_self n)).le.trans (hs n).le).trans
      (Ordinal.le_iSup (fun k : ℕ => scale (k+1) ω) n)
  · apply Ordinal.iSup_le
    intro n
    rw [← hs]
    exact Ordinal.le_iSup (fun k : ℕ => action k 0) (n+1)

def beforeMarker : Pat := base ++ [nodeRow 0 3, nodeRow 3 4, ([3,4,5,6], 1)]

/-- N(0) N(3) C(3,4) T(3,4,5) K(3,4,5,6) N(6). -/
def sibling : Pat :=
  (beforeMarker ++ enc5 (markers 1) 5 3 4 6) ++ [nodeRow 6 8]

theorem append_markers (j : ℕ) : ∀ k, app5 (markers j) (markers k) = markers (j+k)
  | 0 => rfl
  | k+1 => by
    change U5.trc (app5 (markers j) (markers k)) .nil = U5.trc (markers (j+k)) .nil
    rw [append_markers j k]

theorem double_markers : ∀ m k, dbl5 m (markers k) = markers (k * 2^m)
  | 0, k => by simp [dbl5]
  | m+1, k => by
    rw [dbl5, append_markers, double_markers]
    congr 1
    ring

theorem E_sibling (m : ℕ) : E sibling m = some (pat5 (placed (markers (2^m)))) := by
  unfold sibling
  rw [E_concat]
  change Eiter 6 m (beforeMarker ++ enc5 (markers 1) 5 3 4 6) = _
  rw [Eiter_block5 (pre := beforeMarker) (a0 := 6) (a := 5) (u := 3) (v := 4) rfl (by decide) (by decide) (by decide) (by decide),
    double_markers, one_mul]
  rfl

theorem raw_rank_action {n : ℕ} (hn : 0 < n) :
    HasRankRaw (pat5 (placed (markers n))) (action n 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [action, push_zero (calibrates k)]
  exact raw_rank_rung k

theorem raw_rank_sibling : HasRankRaw sibling siblingOrdinal := by
  let f := fun m : ℕ => action (2^(m+1)) 0
  have H := HasRankRaw.lim f (fun m => pat5 (placed (markers (2^(m+1)))))
    (by decide : case sibling = .limit) (fun m => E_sibling (m+1))
    (fun m => raw_rank_action (Nat.two_pow_pos _))
  have e : (⨆ m, f m) = siblingOrdinal := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun k => action k 0) (2^(m+1))
    · apply Ordinal.iSup_le
      intro n
      have bound : n ≤ 2^(n+1) := Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
      exact ((action_strict 0).monotone bound).trans (Ordinal.le_iSup f n)
  rwa [e] at H

theorem scale_one : scale 1 = fun a => veblen a 0 := rfl

theorem gamma_is_level_one : veblenWith (scale 1) 1 = gamma := by
  rw [veblenWith_one (calibrates 1).normal, scale_one]
  rfl

theorem gamma_one_lt_sibling : gamma 1 < siblingOrdinal := by
  let θ := scale 2 ω
  have fix : gamma θ = θ := by
    rw [← gamma_is_level_one]
    exact veblenWith_veblenWith_of_lt (calibrates 1).normal one_lt_omega0 0
  have hθ : 1 < θ :=
    one_lt_omega0.trans_le (left_le_veblenWith (calibrates 1).normal (calibrates 1).positive ω 0)
  rw [sibling_formula]
  exact ((strictMono_gamma hθ).trans_eq fix).trans_le
    (Ordinal.le_iSup (fun n : ℕ => scale (n+1) ω) 1)

/-- n successive units on the same node, each with a pending marker and a leaf limit row. -/
def gammaItems (n : ℕ) := repUnit5 n .nil (.child pendMarker .nil)

theorem gamma_step (a : O) : Hier (action 1) 1 (gamma a) = gamma (a+1) := by
  have h := (calibrates 1).nextFixed (gamma a)
  refine h.unique ⟨⟨strictMono_gamma (lt_add_one a), veblen_gamma_zero _⟩, ?_⟩
  rintro θ ⟨hl, hθ⟩
  obtain ⟨β, rfl⟩ := mem_range_gamma.2 hθ
  exact gamma_le_gamma.2 (Order.add_one_le_of_lt (gamma_lt_gamma.1 hl))

theorem value_gamma_items : ∀ n : ℕ, t5 (gammaItems (n+1)) = gamma n
  | 0 => t5_gammaUnit
  | n+1 => by
    change Hier (op5 (markers 1)) (ω ^ (0 : O)) (t5 (gammaItems (n+1))) = _
    rw [op_markers, opow_zero, value_gamma_items n, gamma_step, Nat.cast_succ]

theorem raw_rank_gamma_nat (n : ℕ) :
    HasRankRaw (pat5 (place5 (gammaItems (n+1)))) (gamma n) := by
  have hw : ∀ k, Wf5 (gammaItems k) := by
    intro k
    induction k with
    | zero => exact .nil
    | succ k ih => exact .unit ih (.root (wf_markers 1) .nil)
  have h := raw_theorem_J5 (Top5.child .nil (Kids5.child .nil (hw (n+1))))
  change HasRankRaw (pat5 (place5 (gammaItems (n+1)))) (t5 (place5 (gammaItems (n+1)))) at h
  have ep : ω ^ gamma (n : O) = gamma n := by
    have e := veblenWith_veblenWith_of_lt (calibrates 1).normal (zero_lt_one : (0 : O) < 1) (n : O)
    rw [veblenWith_zero, gamma_is_level_one] at e
    exact (calibrates 1).epsilon _ e
  rwa [t5_place5, value_gamma_items, ep, ep] at h

end LogicUnity.Lanes.AstraA

#print axioms LogicUnity.Lanes.AstraA.raw_rank_sibling
#print axioms LogicUnity.Lanes.AstraA.sibling_formula
#print axioms LogicUnity.Lanes.AstraA.gamma_one_lt_sibling
#print axioms LogicUnity.Lanes.AstraA.raw_rank_gamma_nat
