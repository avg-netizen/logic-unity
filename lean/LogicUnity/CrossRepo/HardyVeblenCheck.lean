import LogicUnity.CrossRepo.HardyVeblenDom

/-! # Hardy visibility to `φ(ω, 0)`: checks on the Veblen system

* `iSup_fs` — the sequences converge: `⨆ n, α[n] = α` for every limit `α < φ(ω, 0)`.
* `fs_eq_std` — below `ε₁` the system is the standard one of `HardyVisibilityStd.lean`;
  `hardy_eq_std`: the Hardy functions agree there (all inputs).
* `dom_fails_at_one` — at `m = 1` domination by the term rule fails for this system:
  `x = unit nil (child nil (child nil nil))` has value `ε_(ω^ω)`, the system gives
  `ε_(ω^ω)[1] = ε_(ω²)`, the term rule gives `ε_ω`.
-/

namespace LogicUnity.CrossRepo.HardyVisibility.Veblen

open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.U3
open LogicUnity.CrossRepo.HardyVisibility.Std (Canon exists_canon canon_ne_zero_of_limit canon_le)

noncomputable section

/-! ### Convergence -/

theorem prin_unbounded {c : Ordinal.{0}} (_hc0 : c ≠ 0) (hΦ : ω ^ c < Φ)
    (ih : IsSuccLimit (invVeblen₂ c) → ⨆ n, fs (invVeblen₂ c) n = invVeblen₂ c) :
    ∀ γ, γ < ω ^ c → ∃ n, γ < prin c n := by
  intro γ hγ
  unfold prin
  obtain ⟨e1, e2⟩ := nf c
  set K := invVeblen₁ c
  set β := invVeblen₂ c
  rw [← e1] at hγ
  by_cases hl : IsSuccLimit β
  · obtain ⟨β'', hβ'', hγ'⟩ := ((isNormal_veblen K).lt_iff_exists_lt hl).1 hγ
    rw [← ih hl] at hβ''
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ''
    exact ⟨n, by rw [pv_limit hl]; exact hγ'.trans (veblen_lt_veblen_iff_right.2 hn)⟩
  by_cases hK : K = 0
  · rcases arg_cases β with h0 | ⟨d, hd⟩ | h
    · rw [h0, hK, veblen_zero_apply, opow_zero] at hγ
      -- `γ < 1`; any term works
      exact ⟨0, lt_of_lt_of_le (lt_of_lt_of_le hγ (le_of_eq rfl)) (Order.one_le_iff_pos.2
        (by rw [h0, hK]; exact pv_pos 0 0 0))⟩
    · rw [hK, hd, veblen_zero_apply, opow_add, opow_one] at hγ
      have hd0 : ω ^ d ≠ 0 := (opow_pos d omega0_pos).ne'
      have hq : γ / ω ^ d < ω := (Ordinal.div_lt hd0).2 hγ
      obtain ⟨k, hk⟩ := lt_omega0.1 hq
      refine ⟨k, ?_⟩
      rw [hK, hd, pv_zero_succ]
      have := Ordinal.lt_mul_div_add γ hd0
      rw [hk] at this; rw [mul_add_one]; exact this
    · exact absurd h hl
  · have hKω : K < ω := lt_omega_of_lt_Phi (e1 ▸ hΦ)
    have hK1 := pred_add_one_of_lt_omega hKω hK
    by_contra hcon
    push_neg at hcon
    simp only [pv_tail hK hl] at hcon
    set K₁ := Ordinal.pred K
    set p := prev K β
    have hX : nfp (veblen K₁) (p + 1) ≤ γ := nfp_le hcon
    have hfix : veblen K₁ (nfp (veblen K₁) (p + 1)) = nfp (veblen K₁) (p + 1) :=
      nfp_fp (isNormal_veblen K₁) _
    have hp : p < nfp (veblen K₁) (p + 1) := lt_of_lt_of_le (lt_add_one p) (le_nfp _ _)
    rw [← hK1] at hγ
    have hp' : prev (K₁ + 1) β < nfp (veblen K₁) (p + 1) := by rw [hK1]; exact hp
    exact no_fix_between hl hfix hp' (lt_of_le_of_lt hX hγ)

/-- **Convergence.** For every limit `α < φ(ω, 0)`, `⨆ n, α[n] = α`. -/
theorem iSup_fs : ∀ α : Ordinal.{0}, α < Φ → IsSuccLimit α → ⨆ n, fs α n = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    have hcα : ω ^ c ≤ α := canon_le hcan
    have hβα : invVeblen₂ c < α := lt_of_lt_of_le (invVeblen₂_lt c) hcα
    apply le_antisymm
    · exact Ordinal.iSup_le fun n => ((lt_mono α hα hl).1 n).le
    · apply le_of_forall_lt
      intro γ hγ
      rw [Ordinal.lt_iSup_iff]
      rcases lt_or_ge γ ζ with h | h
      · exact ⟨0, by rw [fs_canon hcan hc0]; exact lt_of_lt_of_le h le_self_add⟩
      · set γ' := γ - ζ
        have eγ : ζ + γ' = γ := Ordinal.add_sub_cancel_of_le h
        have hγ' : γ' < ω ^ c := by
          rw [← eγ, hcan.1] at hγ; exact (add_lt_add_iff_left ζ).1 hγ
        obtain ⟨n, hn⟩ := prin_unbounded hc0 (lt_of_le_of_lt hcα hα)
          (fun hβl => ih _ hβα (hβα.trans hα) hβl) γ' hγ'
        exact ⟨n, by rw [fs_canon hcan hc0, ← eγ]; exact (add_lt_add_iff_left ζ).2 hn⟩

/-! ### Agreement with the system below `ε₁` -/

theorem fs_eq_std : ∀ α : Ordinal.{0}, α < Std.eps1 → IsSuccLimit α → ∀ n, fs α n = Std.fs α n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl n
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    rw [fs_canon hcan hc0, Std.fs_canon hcan hc0]
    congr 1
    rcases Std.prin_cases hc0 n with ⟨d, rfl, e⟩ | ⟨_, hf, e⟩ | ⟨hcl, hf, e⟩
    · rw [e, prin_succ]
    · have hcε : c = ε₀ :=
        Std.fixed_eq_eps0 hf (lt_of_le_of_lt ((right_le_opow c one_lt_omega0).trans (canon_le hcan)) hα)
      rw [e, hcε]
      have h1 : (0 : Ordinal.{0}) < veblen 1 0 := veblen_pos
      have hε : (ε₀ : Ordinal.{0}) = veblen 1 0 := rfl
      rw [hε, prin_of_nf (opow_veblen one_ne_zero 0) h1, pv_tail one_ne_zero (fun h : IsSuccLimit (0 : Ordinal.{0}) => h.ne_bot Ordinal.bot_eq_zero.symm),
        prev_zero, zero_add, show (1 : Ordinal.{0}) = 0 + 1 by rw [zero_add], Ordinal.pred_add_one,
        veblen_zero]
      unfold Std.T
      rw [Function.iterate_succ_apply, opow_zero, zero_add]
    · have hlt : c < ω ^ c := lt_of_le_of_ne (right_le_opow c one_lt_omega0) (Ne.symm hf)
      have hcα : c < α := Std.c_lt_of_canon hcan hf
      unfold prin
      rw [e, (nf_of_lt_opow hlt).1, (nf_of_lt_opow hlt).2, pv_limit hcl, veblen_zero_apply,
        ih c hcα (hcα.trans hα) hcl n]

theorem hardy_congr_below {f g : Ordinal.{0} → ℕ → Ordinal.{0}} {B : Ordinal.{0}}
    (h : ∀ l, l < B → IsSuccLimit l → ∀ n, f l n = g l n) :
    ∀ α, α < B → ∀ m, hardy f α m = hardy g α m := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => intro _ m; rw [hardy_zero, hardy_zero]
  | add_one β ih =>
    intro hB m; rw [hardy_succ, hardy_succ]
    exact ih ((lt_add_one β).trans hB) (m + 1)
  | limit l hl ih =>
    intro hB m
    rw [hardy_limit' f hl, hardy_limit' g hl, h l hB hl m]
    split_ifs with hlt
    · exact ih _ hlt (hlt.trans hB) m
    · rfl

/-- **The new hierarchy extends the one of `HardyVisibilityStd.lean`.** -/
theorem hardy_eq_std {α : Ordinal.{0}} (hα : α < Std.eps1) (m : ℕ) :
    hardy fs α m = hardy Std.fs α m :=
  hardy_congr_below (fun l hl hll n => fs_eq_std l hl hll n) α hα m

/-! ### The exact failure at `m = 1` -/

/-- `ε_(ω^ω)` as a unit: one empty init, a limit forest `child nil (child nil nil)`. -/
def x₀ : U3 := .unit .nil (.child .nil (.child .nil .nil))

theorem hier_D0_zero (e : Ordinal.{0}) (he : e ≠ 0) : Hier (D 0) (1 + e) 0 = veblen 1 (ω ^ e) := by
  rw [← Hier_add (lt_D 0) 1 e]
  have hS : Hier (D 0) 1 = S 0 := rfl
  rw [hS, ← Hier_absorb (lt_S 0) e (Order.one_le_iff_ne_zero.2 he) 0, S_zero 0]
  have := Hier_closed (S 0) (isNormal_veblen _) (S_veblen (S_isLeast 0)) e 0
  rw [zero_add] at this
  simpa using this

theorem omega_opow_omega_lt_eps0 : ω ^ ω < (ε₀ : Ordinal.{0}) := by
  have h3 : Std.T 3 = ω ^ ω := by
    simp [Std.T_succ, show Std.T 0 = 0 from rfl]
  rw [← h3]; exact Std.T_lt_eps0 3

/-- **Domination fails at `m = 1`.** The limit term `x₀` has value `ε_(ω^ω)`; the system gives
`ε_(ω^ω)[1] = ε_(ω²)`, the term rule only `ε_ω`. -/
theorem dom_fails_at_one :
    Ok x₀ ∧ Lim3 x₀ ∧ t3 x₀ < Φ ∧ t3 (E3 1 x₀) < fs (t3 x₀) 1 := by
  have hv : t3 x₀ = veblen 1 (ω ^ ω) := by
    show Hier (D 0) (ω ^ ((0 : Ordinal.{0}) + ω ^ (0 : Ordinal.{0}))) 0 = _
    rw [opow_zero, zero_add, opow_one, ← one_add_of_omega0_le le_rfl,
      hier_D0_zero ω omega0_ne_zero, one_add_of_omega0_le le_rfl]
  have he : t3 (E3 1 x₀) = veblen 1 ω := by
    show op3 (rep3 (2 ^ 1) .nil .nil) 0 = _
    rw [op3_rep3]
    show Hier (D 0) (ω ^ (0 : Ordinal.{0}) * ((2 ^ 1 : ℕ) : Ordinal.{0})) 0 = _
    rw [opow_zero, one_mul, show ((2 ^ 1 : ℕ) : Ordinal.{0}) = 1 + 1 by norm_num,
      hier_D0_zero 1 one_ne_zero, opow_one]
  have hlow : ω ^ ω < veblen 1 (ω ^ ω) :=
    omega_opow_omega_lt_eps0.trans_le (veblen_le_veblen_iff_right.2 zero_le)
  have hfω : fs ω 1 = 2 := by
    have hcan : Canon ω 0 1 := ⟨by rw [zero_add, opow_one], dvd_zero _⟩
    rw [fs_canon hcan one_ne_zero, zero_add, show (1 : Ordinal.{0}) = 0 + 1 by rw [zero_add],
      prin_succ, opow_zero, one_mul]
    norm_num
  have hfωω : fs (ω ^ ω) 1 = ω ^ (2 : Ordinal.{0}) := by
    have hcan : Canon (ω ^ ω) 0 ω := ⟨by rw [zero_add], dvd_zero _⟩
    have hlt : ω < ω ^ ω := by
      have := (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
      rwa [opow_one] at this
    rw [fs_canon hcan omega0_ne_zero, zero_add]
    unfold prin
    rw [(nf_of_lt_opow hlt).1, (nf_of_lt_opow hlt).2, pv_limit isSuccLimit_omega0,
      veblen_zero_apply, hfω]
  refine ⟨Ok.unit Ok.nil (OkF.root OkF.nil (Ok.child Ok.nil Ok.nil)),
    ⟨fun h => (by cases h), rfl⟩, ?_, ?_⟩
  · rw [hv]
    exact veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨one_lt_omega0,
      omega_opow_omega_lt_eps0.trans (veblen_zero_lt_veblen_zero.2 one_lt_omega0)⟩))
  · rw [hv, he, fs_fixed (opow_veblen one_ne_zero _), prin_of_nf (opow_veblen one_ne_zero _) hlow,
      pv_limit (isSuccLimit_opow omega0_ne_zero), hfωω]
    apply veblen_lt_veblen_iff_right.2
    have := (opow_lt_opow_iff_right one_lt_omega0).2 (show (1 : Ordinal.{0}) < 2 by norm_num)
    rwa [opow_one] at this

end

end LogicUnity.CrossRepo.HardyVisibility.Veblen

#print axioms LogicUnity.CrossRepo.HardyVisibility.Veblen.iSup_fs
#print axioms LogicUnity.CrossRepo.HardyVisibility.Veblen.hardy_eq_std
#print axioms LogicUnity.CrossRepo.HardyVisibility.Veblen.dom_fails_at_one
