import LogicUnity.TrackA.RankOp

/-!
# LogicUnity.TrackA.TransferValues

The values of the operator valuation along the transfer family (notes A-R23).

`D k` is the operator of the limit forest consisting of `k` transfer markers;
`S k t = ⨆ n, (D k)^[n] t` is that forest followed by one leaf limit row.

* `S_isLeast` — `S k t` is the least fixed point of `φ(k, ·)` above `t`, for every `k`.
* `S_zero` — in particular `S k 0 = φ(k+1, 0)`.
* `rank_theta` — `Θ_{k+1}` (Qi's `p_ep` with `k` transfer rows before its limit row) has
  rank `φ(k+1, 0)`, for every `k`.
* `rank_sigma` — the end pattern of `Σ_{k+2}` (`k+1` leaf roots before the same
  configuration) has rank `φ(k+1, 0)`, for every `k`.
-/

namespace LogicUnity.TrackA

open Ordinal Order U3

/-! ### Two more facts about hierarchies -/

theorem Hier_one (g : Ordinal.{0} → Ordinal.{0}) (x : Ordinal.{0}) :
    Hier g 1 x = ⨆ n : ℕ, g^[n] x := by
  have := Hier_add_one g 0 x
  rwa [zero_add, Hier_zero] at this

/-- From index 1 on, one more application of the step at the start is absorbed. -/
theorem Hier_absorb {g : Ordinal.{0} → Ordinal.{0}} (hg : ∀ x, x < g x) :
    ∀ c : Ordinal.{0}, 1 ≤ c → ∀ x, Hier g c (g x) = Hier g c x := by
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => intro h; exact absurd h (by norm_num)
  | add_one c ih =>
    intro _ x
    rw [Hier_add_one, Hier_add_one]
    by_cases hc : c = 0
    · subst hc
      rw [Hier_zero]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro n
        rw [← Function.iterate_succ_apply]
        exact Ordinal.le_iSup (fun n : ℕ => g^[n] x) (n + 1)
      · apply Ordinal.iSup_le
        intro n
        have h1 : g^[n] x ≤ g^[n] (g x) := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
          exact (hg _).le
        exact h1.trans (Ordinal.le_iSup (fun n : ℕ => g^[n] (g x)) n)
    · have h1 : (1 : Ordinal.{0}) ≤ c := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hc)
      have e := ih h1
      have key : ∀ n : ℕ, (Hier g c)^[n + 1] (g x) = (Hier g c)^[n + 1] x := fun n => by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro n
        cases n with
        | zero =>
          have h0 : g x ≤ Hier g c x := by
            have := Hier_idx_mono hg x (zero_le : (0 : Ordinal.{0}) ≤ c)
            rwa [Hier_zero] at this
          exact h0.trans (Ordinal.le_iSup (fun n : ℕ => (Hier g c)^[n] x) 1)
        | succ n => rw [key n]; exact Ordinal.le_iSup (fun n : ℕ => (Hier g c)^[n] x) (n + 1)
      · apply Ordinal.iSup_le
        intro n
        cases n with
        | zero => exact (hg x).le.trans (Ordinal.le_iSup (fun n : ℕ => (Hier g c)^[n] (g x)) 0)
        | succ n =>
          rw [← key n]; exact Ordinal.le_iSup (fun n : ℕ => (Hier g c)^[n] (g x)) (n + 1)
  | limit c hl ih =>
    intro _ x
    have h1c : (1 : Ordinal.{0}) < c :=
      lt_of_lt_of_le one_lt_omega0 (omega0_le_of_isSuccLimit hl)
    have h0c : (0 : Ordinal.{0}) < c := pos_iff_ne_zero.2 hl.ne_bot
    rw [Hier_limit g hl, Hier_limit g hl]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro μ
      by_cases hμ : μ.1 = 0
      · have e1 : Hier g μ.1 (g x) = g (g x) := by rw [hμ, Hier_zero]
        have e2 : g (g x) ≤ Hier g 1 (g x) := by
          rw [Hier_one]
          exact Ordinal.le_iSup (fun n : ℕ => g^[n] (g x)) 1
        rw [e1]
        refine e2.trans ?_
        rw [ih 1 h1c le_rfl x]
        exact Ordinal.le_iSup (fun ν : Set.Iio c => Hier g ν.1 x) ⟨1, h1c⟩
      · rw [ih μ.1 μ.2 (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hμ)) x]
        exact Ordinal.le_iSup (fun ν : Set.Iio c => Hier g ν.1 x) μ
    · apply Ordinal.iSup_le
      intro μ
      by_cases hμ : μ.1 = 0
      · have e1 : Hier g μ.1 x = g x := by rw [hμ, Hier_zero]
        have e2 : g x ≤ Hier g 0 (g x) := by rw [Hier_zero]; exact (hg _).le
        rw [e1]
        exact e2.trans (Ordinal.le_iSup (fun ν : Set.Iio c => Hier g ν.1 (g x)) ⟨0, h0c⟩)
      · rw [← ih μ.1 μ.2 (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hμ)) x]
        exact Ordinal.le_iSup (fun ν : Set.Iio c => Hier g ν.1 (g x)) μ

/-! ### The operators of `k` transfer markers -/

/-- The operator of a limit forest of `k` transfer markers. -/
noncomputable def D : ℕ → Ordinal.{0} → Ordinal.{0}
  | 0 => fun t => t + ω ^ t
  | k + 1 => fun t => Hier (D k) (ω ^ t) t

theorem lt_D : ∀ (k : ℕ) (t : Ordinal.{0}), t < D k t
  | 0, t => lt_add_of_pos_right t (opow_pos t omega0_pos)
  | k + 1, t => lt_Hier (lt_D k) _ t

/-- `k` markers followed by one leaf limit row. -/
noncomputable def S (k : ℕ) (t : Ordinal.{0}) : Ordinal.{0} := Hier (D k) 1 t

theorem S_eq (k : ℕ) (t : Ordinal.{0}) : S k t = ⨆ n : ℕ, (D k)^[n] t := Hier_one _ _

theorem lt_S (k : ℕ) (t : Ordinal.{0}) : t < S k t := lt_Hier (lt_D k) 1 t

theorem iter_le_S (k : ℕ) (t : Ordinal.{0}) (n : ℕ) : (D k)^[n] t ≤ S k t := by
  rw [S_eq]; exact Ordinal.le_iSup (fun n : ℕ => (D k)^[n] t) n

theorem iter_D_mono (k : ℕ) (t : Ordinal.{0}) : Monotone fun n : ℕ => (D k)^[n] t :=
  monotone_nat_of_le_succ fun n => by
    show (D k)^[n] t ≤ (D k)^[n + 1] t
    rw [Function.iterate_succ_apply']; exact (lt_D k _).le

/-- The fixed points of `φ(k, ·)` above `t`. -/
def FPset (k : ℕ) (t : Ordinal.{0}) : Set Ordinal.{0} :=
  {α | t < α ∧ veblen (k : Ordinal.{0}) α = α}

theorem fp_opow' {k : ℕ} {θ : Ordinal.{0}} (h : veblen (k : Ordinal.{0}) θ = θ) : ω ^ θ = θ := by
  have := veblen_eq_self_of_le (zero_le : (0 : Ordinal.{0}) ≤ k) h
  rwa [veblen_zero_apply] at this

/-- A fixed point of `φ(k, ·)` is a value of `φ(k+1, ·)`. -/
theorem fp_range_succ {k : ℕ} {α : Ordinal.{0}} (h : veblen (k : Ordinal.{0}) α = α) :
    α ∈ Set.range (veblen ((k : Ordinal.{0}) + 1)) :=
  (mem_range_veblen (by simp)).2 fun b hb =>
    veblen_eq_self_of_le (Order.lt_add_one_iff.1 hb) h

section step

variable {k : ℕ} (hQ : ∀ t, IsLeast (FPset k t) (S k t))

include hQ

theorem S_veblen (β : Ordinal.{0}) :
    S k (veblen ((k : Ordinal.{0}) + 1) β) = veblen ((k : Ordinal.{0}) + 1) (β + 1) := by
  refine (hQ _).unique ⟨⟨veblen_lt_veblen_iff_right.2 (lt_add_one β),
    veblen_veblen_of_lt (lt_add_one _) _⟩, ?_⟩
  rintro σ ⟨hl, hσ⟩
  obtain ⟨z, rfl⟩ := fp_range_succ hσ
  exact veblen_le_veblen_iff_right.2 (Order.add_one_le_of_lt (veblen_lt_veblen_iff_right.1 hl))

theorem S_zero' : S k 0 = veblen ((k : Ordinal.{0}) + 1) 0 := by
  refine (hQ _).unique ⟨⟨veblen_pos, veblen_veblen_of_lt (lt_add_one _) _⟩, ?_⟩
  rintro σ ⟨_, hσ⟩
  obtain ⟨z, rfl⟩ := fp_range_succ hσ
  exact veblen_le_veblen_iff_right.2 zero_le

theorem S_le (x : Ordinal.{0}) : S k x ≤ veblen ((k : Ordinal.{0}) + 1) (x + 1) :=
  (hQ x).2 ⟨lt_of_lt_of_le (lt_add_one x) (right_le_veblen _ _),
    veblen_veblen_of_lt (lt_add_one _) _⟩

/-- Closed form of one more marker, away from 0. -/
theorem D_succ_eq {x : Ordinal.{0}} (hx : 1 ≤ x) :
    ∃ β, β ≤ x + 1 ∧ D (k + 1) x = veblen ((k : Ordinal.{0}) + 1) (β + ω ^ ω ^ x) := by
  obtain ⟨β, hβ⟩ := fp_range_succ (hQ x).1.2
  refine ⟨β, veblen_le_veblen_iff_right.1 (hβ ▸ S_le hQ x), ?_⟩
  have hω : ω ≤ ω ^ x := by
    have := opow_le_opow_right omega0_pos hx
    simpa using this
  have h1 : (1 : Ordinal.{0}) ≤ ω ^ x := one_lt_omega0.le.trans hω
  have e1 : D (k + 1) x = Hier (D k) (1 + ω ^ x) x := by
    rw [one_add_of_omega0_le hω]; rfl
  have e2 : Hier (D k) (1 + ω ^ x) x = Hier (S k) (ω ^ x) x := (Hier_add (lt_D k) 1 _ x).symm
  have e3 : Hier (S k) (ω ^ x) x = Hier (S k) (ω ^ x) (S k x) :=
    (Hier_absorb (lt_S k) _ h1 x).symm
  rw [e1, e2, e3, ← hβ]
  exact Hier_closed (S k) (isNormal_veblen _) (S_veblen hQ) _ β

end step

/-- **`S k t` is the least fixed point of `φ(k, ·)` above `t`.** -/
theorem S_isLeast : ∀ (k : ℕ) (t : Ordinal.{0}), IsLeast (FPset k t) (S k t) := by
  intro k
  induction k with
  | zero =>
    intro t
    refine ⟨⟨lt_S 0 t, ?_⟩, ?_⟩
    · -- ω ^ σ ≤ σ
      rw [Nat.cast_zero, veblen_zero_apply]
      apply le_antisymm _ (right_le_opow _ one_lt_omega0)
      rw [S_eq, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le
      intro n
      have h : ω ^ (D 0)^[n] t ≤ (D 0)^[n + 1] t := by
        rw [Function.iterate_succ_apply']; exact le_add_self
      exact h.trans (Ordinal.le_iSup (fun n : ℕ => (D 0)^[n] t) (n + 1))
    · rintro θ ⟨ht, hθ⟩
      have hpow : ω ^ θ = θ := fp_opow' hθ
      have hprin : IsPrincipal (· + ·) θ := by rw [← hpow]; exact isPrincipal_add_omega0_opow θ
      rw [S_eq]
      apply Ordinal.iSup_le
      intro n
      have : (D 0)^[n] t < θ := by
        induction n with
        | zero => exact ht
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          have h2 : ω ^ (D 0)^[n] t < θ := by
            have := (opow_lt_opow_iff_right one_lt_omega0).2 ih
            rwa [hpow] at this
          exact hprin ih h2
      exact this.le
  | succ k ihk =>
    intro t
    have key1 : ∀ x : Ordinal.{0}, 1 ≤ x → veblen ((k : Ordinal.{0}) + 1) x ≤ D (k + 1) x := by
      intro x hx
      obtain ⟨β, _, hD⟩ := D_succ_eq ihk hx
      rw [hD]
      refine veblen_le_veblen_iff_right.2 (le_trans ?_ le_add_self)
      exact (right_le_opow x one_lt_omega0).trans (right_le_opow _ one_lt_omega0)
    refine ⟨⟨lt_S (k + 1) t, ?_⟩, ?_⟩
    · rw [Nat.cast_succ]
      apply le_antisymm _ (right_le_veblen _ _)
      rw [S_eq, (isNormal_veblen _).map_iSup Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le
      intro n
      have hpos : (1 : Ordinal.{0}) ≤ (D (k + 1))^[n + 1] t := by
        rw [Function.iterate_succ_apply']
        exact Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le (lt_D _ _))
      have h1 : veblen ((k : Ordinal.{0}) + 1) ((D (k + 1))^[n] t) ≤
          veblen ((k : Ordinal.{0}) + 1) ((D (k + 1))^[n + 1] t) :=
        veblen_le_veblen_iff_right.2 (iter_D_mono (k + 1) t (Nat.le_succ n))
      have h2 : veblen ((k : Ordinal.{0}) + 1) ((D (k + 1))^[n + 1] t) ≤ (D (k + 1))^[n + 2] t := by
        rw [Function.iterate_succ_apply' (D (k + 1)) (n + 1)]
        exact key1 _ hpos
      exact (h1.trans h2).trans (Ordinal.le_iSup (fun n : ℕ => (D (k + 1))^[n] t) (n + 2))
    · rintro θ ⟨ht, hθ⟩
      rw [Nat.cast_succ] at hθ
      have hpow : ω ^ θ = θ := by
        have := veblen_eq_self_of_le (zero_le : (0 : Ordinal.{0}) ≤ (k : Ordinal.{0}) + 1) hθ
        rwa [veblen_zero_apply] at this
      have hprin : IsPrincipal (· + ·) θ := by rw [← hpow]; exact isPrincipal_add_omega0_opow θ
      have hopow : ∀ {y : Ordinal.{0}}, y < θ → ω ^ y < θ := fun {y} hy => by
        have := (opow_lt_opow_iff_right one_lt_omega0).2 hy
        rwa [hpow] at this
      have hθpos : (0 : Ordinal.{0}) < θ := lt_of_le_of_lt zero_le ht
      have h1θ : (1 : Ordinal.{0}) < θ := by
        have := hopow hθpos
        simpa using this
      have hstep : ∀ x : Ordinal.{0}, x < θ → D (k + 1) x < θ := by
        intro x hx
        rcases eq_or_ne x 0 with h0 | h0
        · subst h0
          have e : D (k + 1) 0 = S k 0 := by
            show Hier (D k) (ω ^ (0 : Ordinal.{0})) 0 = _
            rw [opow_zero]; rfl
          rw [e, S_zero' ihk]
          exact lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 hθpos) hθ
        · have hx1 : (1 : Ordinal.{0}) ≤ x := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0)
          obtain ⟨β, hβ, hD⟩ := D_succ_eq ihk hx1
          rw [hD]
          have hβθ : β < θ := lt_of_le_of_lt hβ (hprin hx h1θ)
          have hidx : β + ω ^ ω ^ x < θ := hprin hβθ (hopow (hopow hx))
          exact lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 hidx) hθ
      rw [S_eq]
      apply Ordinal.iSup_le
      intro n
      have : (D (k + 1))^[n] t < θ := by
        induction n with
        | zero => exact ht
        | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
      exact this.le

/-- `k` markers and a leaf limit row at an empty node give `φ(k+1, 0)`. -/
theorem S_zero (k : ℕ) : S k 0 = veblen ((k : Ordinal.{0}) + 1) 0 := S_zero' (S_isLeast k)

/-! ### The families `Θ` and `Σ` -/

/-- `k` transfer markers. -/
def trs : ℕ → U3
  | 0 => .nil
  | k + 1 => .tr (trs k)

theorem okF_trs : ∀ k, OkF (trs k)
  | 0 => OkF.nil
  | k + 1 => OkF.tr (okF_trs k)

theorem op3_trs : ∀ k, op3 (trs k) = D k
  | 0 => rfl
  | k + 1 => by
    show (fun t => Hier (op3 (trs k)) (ω ^ t) t) = _
    rw [op3_trs k]; rfl

/-- The unit of the families: limit forest `k` markers and one leaf limit row. -/
def unitK (k : ℕ) : U3 := .unit .nil (.child (trs k) .nil)

theorem t3_unitK (k : ℕ) : t3 (unitK k) = veblen ((k : Ordinal.{0}) + 1) 0 := by
  show Hier (op3 (trs k)) (ω ^ (0 : Ordinal.{0})) 0 = _
  rw [opow_zero, op3_trs]
  exact S_zero k

theorem opow_veblen_succ (k : ℕ) :
    ω ^ veblen ((k : Ordinal.{0}) + 1) 0 = veblen ((k : Ordinal.{0}) + 1) 0 := by
  have := veblen_veblen_of_lt (o₁ := 0) (o₂ := (k : Ordinal.{0}) + 1)
    (Order.lt_add_one_iff.2 zero_le) (0 : Ordinal.{0})
  rwa [veblen_zero_apply] at this

/-- `Θ_{k+1}`: Qi's `p_ep` with `k` transfer rows before its limit row. -/
def theta (k : ℕ) : U3 := .child .nil (.child .nil (unitK k))

theorem ok_theta (k : ℕ) : Ok (theta k) :=
  Ok.child Ok.nil (Ok.child Ok.nil (Ok.unit Ok.nil (OkF.root (okF_trs k) Ok.nil)))

theorem t3_theta (k : ℕ) : t3 (theta k) = veblen ((k : Ordinal.{0}) + 1) 0 := by
  show (0 : Ordinal.{0}) + ω ^ ((0 : Ordinal.{0}) + ω ^ t3 (unitK k)) = _
  rw [t3_unitK, zero_add, zero_add, opow_veblen_succ, opow_veblen_succ]

/-- **`Θ_{k+1}` has rank `φ(k+1, 0)`, for every `k`.** -/
theorem rank_theta (k : ℕ) : HasRankU3 (theta k) (veblen ((k : Ordinal.{0}) + 1) 0) := by
  rw [← t3_theta]; exact theorem_J3 (ok_theta k)

/-- The end pattern of `Σ_{k+2}`: `k+1` leaf roots, then a root whose child carries the
unit. -/
def sigmaEnd (k : ℕ) : U3 := .child (rep3 (k + 1) .nil .nil) (.child .nil (unitK k))

theorem ok_sigmaEnd (k : ℕ) : Ok (sigmaEnd k) :=
  Ok.child (ok_rep3 Ok.nil Ok.nil _) (Ok.child Ok.nil (Ok.unit Ok.nil (OkF.root (okF_trs k) Ok.nil)))

theorem t3_sigmaEnd (k : ℕ) : t3 (sigmaEnd k) = veblen ((k : Ordinal.{0}) + 1) 0 := by
  show t3 (rep3 (k + 1) U3.nil U3.nil) + ω ^ ((0 : Ordinal.{0}) + ω ^ t3 (unitK k)) = _
  rw [t3_unitK, zero_add, opow_veblen_succ, opow_veblen_succ, t3_rep3]
  have h0 : t3 U3.nil = 0 := rfl
  rw [h0, zero_add, opow_zero, one_mul]
  -- a natural number is absorbed by an epsilon number
  have hω : ω ^ (1 : Ordinal.{0}) ≤ veblen ((k : Ordinal.{0}) + 1) 0 := by
    rw [← opow_veblen_succ]
    exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 veblen_pos)
  exact add_of_omega0_opow_le (by rw [opow_one]; exact natCast_lt_omega0 _) hω

/-- **The end pattern of `Σ_{k+2}` has rank `φ(k+1, 0)`, for every `k`.** -/
theorem rank_sigma (k : ℕ) : HasRankU3 (sigmaEnd k) (veblen ((k : Ordinal.{0}) + 1) 0) := by
  rw [← t3_sigmaEnd]; exact theorem_J3 (ok_sigmaEnd k)

/-! ### Cofinality in `φ(ω, 0)` -/

/-- The ranks `φ(k+1, 0)` of the family have supremum `φ(ω, 0)`. -/
theorem iSup_veblen_succ : ⨆ k : ℕ, veblen ((k : Ordinal.{0}) + 1) 0 = veblen ω 0 := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro k
    refine veblen_zero_le_veblen_zero.2 ?_
    have : ((k + 1 : ℕ) : Ordinal.{0}) < ω := natCast_lt_omega0 _
    rw [Nat.cast_succ] at this
    exact this.le
  · have h : veblen (⨆ n : ℕ, (n : Ordinal.{0})) 0 = ⨆ n : ℕ, veblen (n : Ordinal.{0}) 0 :=
      isNormal_veblen_zero.map_iSup Ordinal.bddAbove_of_small
    rw [← iSup_natCast, h]
    apply Ordinal.iSup_le
    intro n
    exact (veblen_zero_le_veblen_zero.2 le_self_add).trans
      (Ordinal.le_iSup (fun k : ℕ => veblen ((k : Ordinal.{0}) + 1) 0) n)

/-- **The ranks of patterns with transfer rows are cofinal in `φ(ω, 0)`.** -/
theorem transfer_ranks_cofinal {α : Ordinal.{0}} (h : α < veblen ω 0) :
    ∃ x : U3, Ok x ∧ ∃ β, α < β ∧ HasRankU3 x β := by
  rw [← iSup_veblen_succ] at h
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 h
  exact ⟨theta k, ok_theta k, _, hk, rank_theta k⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.S_isLeast
#print axioms LogicUnity.TrackA.rank_theta
#print axioms LogicUnity.TrackA.rank_sigma
#print axioms LogicUnity.TrackA.transfer_ranks_cofinal
