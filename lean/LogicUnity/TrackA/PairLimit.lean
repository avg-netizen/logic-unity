import LogicUnity.TrackA.Phi20Limit

/-!
# LogicUnity.TrackA.PairLimit

The ordinal content of a *pair limit* (notes A-R15): a limit row over the pair "limit row,
generator row".  If the limit forest of a unit has value `l₀` and the repeated limit row
has value `a` before its generator row, the fundamental sequence adds, one after another,
limit rows carrying a unit whose limit forest is everything so far:

    gseq 0 = l₀,   gseq (j+1) = gseq j + ω ^ J (gseq j) a.

Kernel-checked here:

* `J_mono_right` — `J l` is monotone in its argument;
* `gseq_isLeast` — for `a ≤ l₀` the supremum is the least fixed point of `ε` above `l₀`;
* `pairLimit_veblen` — from `l₀ = φ(2,β)` the supremum is `φ(2,β+1)`; from any
  `l₀ < φ(2,0)` it is `φ(2,0)` (`pairLimit_zero`);
* `pl_succ`, `iSup_pl` — `k+1` successive pair limits give `φ(2,k)`, and their supremum is
  `φ(2,ω)`.

That Qi's rank of the corresponding patterns is given by these values is Theorem Φ for
one pair limit (A-R14) and a conjecture beyond it (LU-A-C6).
-/

namespace LogicUnity.TrackA

open Ordinal Order

theorem J_mono_right : ∀ l : Ordinal.{0}, Monotone (J l) := by
  intro l
  induction l using Ordinal.limitRecOn with
  | zero =>
    intro a b h
    rw [J_zero, J_zero]
    exact add_le_add h (opow_le_opow_right omega0_pos h)
  | add_one l ih =>
    intro a b h
    show J (l + 1) a ≤ J (l + 1) b
    rw [J_add_one, J_add_one]
    apply Ordinal.iSup_le
    intro n
    exact (ih.iterate n h).trans (Ordinal.le_iSup (fun n : ℕ => (J l)^[n] b) n)
  | limit l hl ih =>
    intro a b h
    show J l a ≤ J l b
    rw [J_limit hl, J_limit hl]
    apply Ordinal.iSup_le
    intro μ
    exact (ih μ.1 μ.2 h).trans (Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 b) μ)

/-- The fundamental sequence of a pair limit, on values. -/
noncomputable def gseq (l₀ a : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => l₀
  | j + 1 => gseq l₀ a j + ω ^ J (gseq l₀ a j) a

theorem gseq_mono (l₀ a : Ordinal.{0}) : Monotone (gseq l₀ a) :=
  monotone_nat_of_le_succ fun _ => le_self_add

theorem omega_le_gseq (l₀ a : Ordinal.{0}) (j : ℕ) : ω ≤ gseq l₀ a (j + 1) := by
  show ω ≤ gseq l₀ a j + ω ^ J (gseq l₀ a j) a
  have h1 : (1 : Ordinal.{0}) ≤ J (gseq l₀ a j) a :=
    Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le (lt_J _ a))
  have h2 : (ω : Ordinal.{0}) ≤ ω ^ J (gseq l₀ a j) a := by
    have := opow_le_opow_right omega0_pos h1
    simpa using this
  exact h2.trans le_add_self

theorem eps_gseq_le (l₀ a : Ordinal.{0}) (j : ℕ) : ε_ (gseq l₀ a (j + 1)) ≤ gseq l₀ a (j + 2) := by
  show _ ≤ gseq l₀ a (j + 1) + ω ^ J (gseq l₀ a (j + 1)) a
  have h0 : J (gseq l₀ a (j + 1)) 0 ≤ J (gseq l₀ a (j + 1)) a := J_mono_right _ zero_le
  rw [J_zero_of_omega_le (omega_le_gseq l₀ a j)] at h0
  calc ε_ (gseq l₀ a (j + 1)) ≤ ε_ (ω ^ gseq l₀ a (j + 1)) := eps_mono (right_le_opow _ one_lt_omega0)
    _ ≤ J (gseq l₀ a (j + 1)) a := h0
    _ ≤ ω ^ J (gseq l₀ a (j + 1)) a := right_le_opow _ one_lt_omega0
    _ ≤ _ := le_add_self

theorem eps_iSup_gseq (l₀ a : Ordinal.{0}) : ε_ (⨆ j, gseq l₀ a j) = ⨆ j, gseq l₀ a j := by
  apply le_antisymm
  · have hsup : ε_ (⨆ j, gseq l₀ a j) = ⨆ j, ε_ (gseq l₀ a j) :=
      (isNormal_veblen 1).map_iSup Ordinal.bddAbove_of_small
    rw [hsup]
    apply Ordinal.iSup_le
    intro j
    cases j with
    | zero =>
      exact ((eps_mono (gseq_mono l₀ a (Nat.zero_le 1))).trans (eps_gseq_le l₀ a 0)).trans
        (Ordinal.le_iSup (gseq l₀ a) 2)
    | succ j => exact (eps_gseq_le l₀ a j).trans (Ordinal.le_iSup (gseq l₀ a) (j + 2))
  · exact right_le_veblen 1 _

/-- Below a fixed point of `ε` the sequence stays below it. -/
theorem gseq_lt_fp {l₀ a σ : Ordinal.{0}} (ha : a ≤ l₀) (hl : l₀ < σ) (hσ : ε_ σ = σ) :
    ∀ j, gseq l₀ a j < σ := by
  have hpow : ω ^ σ = σ := by rw [← hσ]; exact omega0_opow_epsilon σ
  have hprin : IsPrincipal (· + ·) σ := by rw [← hpow]; exact isPrincipal_add_omega0_opow σ
  have hopow : ∀ {y : Ordinal.{0}}, y < σ → ω ^ y < σ := fun {y} hy => by
    have := (opow_lt_opow_iff_right one_lt_omega0).2 hy
    rwa [hpow] at this
  have hσpos : (0 : Ordinal.{0}) < σ := lt_of_le_of_lt zero_le hl
  have h1 : (1 : Ordinal.{0}) < σ := by
    have := hopow hσpos
    simpa using this
  intro j
  induction j with
  | zero => exact hl
  | succ j ih =>
    show gseq l₀ a j + ω ^ J (gseq l₀ a j) a < σ
    have haσ : a < σ := lt_of_le_of_lt ha hl
    have hac : a < ε_ (a + 1) :=
      lt_of_le_of_lt (right_le_veblen 1 a) (veblen_lt_veblen_iff_right.2 (lt_add_one a))
    have hJ : J (gseq l₀ a j) a ≤ ε_ (a + 1 + ω ^ (1 + gseq l₀ a j)) := J_le_eps _ _ _ hac
    have hidx : a + 1 + ω ^ (1 + gseq l₀ a j) < σ :=
      hprin (hprin haσ h1) (hopow (hprin h1 ih))
    have hJσ : J (gseq l₀ a j) a < σ :=
      lt_of_le_of_lt hJ (lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 hidx) hσ)
    exact hprin ih (hopow hJσ)

/-- **A pair limit passes to the next fixed point of `ε`.** -/
theorem gseq_isLeast {l₀ a : Ordinal.{0}} (ha : a ≤ l₀) :
    IsLeast {σ : Ordinal.{0} | l₀ < σ ∧ ε_ σ = σ} (⨆ j, gseq l₀ a j) := by
  refine ⟨⟨?_, eps_iSup_gseq l₀ a⟩, ?_⟩
  · have h1 : l₀ < gseq l₀ a 1 := by
      show l₀ < l₀ + ω ^ J l₀ a
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    exact lt_of_lt_of_le h1 (Ordinal.le_iSup (gseq l₀ a) 1)
  · rintro σ ⟨hl, hσ⟩
    exact Ordinal.iSup_le fun j => (gseq_lt_fp ha hl hσ j).le

theorem fp_mem_range {σ : Ordinal.{0}} (hσ : ε_ σ = σ) : σ ∈ Set.range (veblen 2) :=
  (mem_range_veblen two_ne_zero).2 (fun b hb => by
    have h2 : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
    rw [h2] at hb
    exact veblen_eq_self_of_le (Order.lt_add_one_iff.1 hb) hσ)

theorem eps_veblen_two (β : Ordinal.{0}) : ε_ (veblen 2 β) = veblen 2 β :=
  veblen_veblen_of_lt (by norm_num) β

/-- The fixed points of `ε` are the values of `φ(2,·)`: the next one after `φ(2,β)`. -/
theorem isLeast_veblen_succ (β : Ordinal.{0}) :
    IsLeast {σ : Ordinal.{0} | veblen 2 β < σ ∧ ε_ σ = σ} (veblen 2 (β + 1)) := by
  refine ⟨⟨veblen_lt_veblen_iff_right.2 (lt_add_one β), eps_veblen_two _⟩, ?_⟩
  rintro σ ⟨hl, hσ⟩
  obtain ⟨z, rfl⟩ := fp_mem_range hσ
  have hz : β < z := veblen_lt_veblen_iff_right.1 hl
  exact veblen_le_veblen_iff_right.2 (Order.add_one_le_of_lt hz)

theorem isLeast_veblen_zero {l₀ : Ordinal.{0}} (h : l₀ < veblen 2 0) :
    IsLeast {σ : Ordinal.{0} | l₀ < σ ∧ ε_ σ = σ} (veblen 2 0) := by
  refine ⟨⟨h, eps_veblen_two 0⟩, ?_⟩
  rintro σ ⟨_, hσ⟩
  obtain ⟨z, rfl⟩ := fp_mem_range hσ
  exact veblen_le_veblen_iff_right.2 zero_le

/-- A pair limit over a limit forest of value `φ(2,β)` gives `φ(2,β+1)`. -/
theorem pairLimit_veblen {a β : Ordinal.{0}} (ha : a ≤ veblen 2 β) :
    ⨆ j, gseq (veblen 2 β) a j = veblen 2 (β + 1) :=
  (gseq_isLeast ha).unique (isLeast_veblen_succ β)

/-- A pair limit over a limit forest of value below `φ(2,0)` gives `φ(2,0)`. -/
theorem pairLimit_zero {l₀ a : Ordinal.{0}} (ha : a ≤ l₀) (h : l₀ < veblen 2 0) :
    ⨆ j, gseq l₀ a j = veblen 2 0 :=
  (gseq_isLeast ha).unique (isLeast_veblen_zero h)

/-- `k` successive pair limits, starting from the empty limit forest. -/
noncomputable def pl : ℕ → Ordinal.{0}
  | 0 => 0
  | k + 1 => ⨆ j, gseq (pl k) 0 j

theorem pl_succ (k : ℕ) : pl (k + 1) = veblen 2 (k : Ordinal.{0}) := by
  induction k with
  | zero =>
    show ⨆ j, gseq 0 0 j = veblen 2 ((0 : ℕ) : Ordinal.{0})
    rw [Nat.cast_zero]
    exact pairLimit_zero le_rfl veblen_pos
  | succ k ih =>
    show ⨆ j, gseq (pl (k + 1)) 0 j = veblen 2 ((k + 1 : ℕ) : Ordinal.{0})
    rw [ih, Nat.cast_succ]
    exact pairLimit_veblen zero_le

/-- The supremum of the successive pair limits is `φ(2,ω)`. -/
theorem iSup_pl : ⨆ k : ℕ, pl (k + 1) = veblen 2 ω := by
  simp only [pl_succ]
  rw [← iSup_natCast, (isNormal_veblen 2).map_iSup Ordinal.bddAbove_of_small]

/-! ### The ladder: one hierarchy scheme for every level -/

/-- The iteration hierarchy over a step function `g`: `Hier g 0 = g`, successor = supremum
of the finite iterates, limit = supremum.  `J` is `Hier (fun a => a + ω ^ a)`. -/
noncomputable def Hier (g : Ordinal.{0} → Ordinal.{0}) (c : Ordinal.{0}) :
    Ordinal.{0} → Ordinal.{0} :=
  Ordinal.limitRecOn c g
    (fun _ F a => ⨆ n : ℕ, F^[n] a)
    (fun l _ IH a => ⨆ μ : Set.Iio l, IH μ.1 μ.2 a)

theorem J_eq_Hier : J = Hier (fun a => a + ω ^ a) := rfl

variable (g : Ordinal.{0} → Ordinal.{0})

theorem Hier_zero : Hier g 0 = g := by
  unfold Hier; rw [limitRecOn_zero]

theorem Hier_add_one (c a : Ordinal.{0}) : Hier g (c + 1) a = ⨆ n : ℕ, (Hier g c)^[n] a := by
  unfold Hier; rw [limitRecOn_add_one]

theorem Hier_limit {c : Ordinal.{0}} (h : IsSuccLimit c) (a : Ordinal.{0}) :
    Hier g c a = ⨆ μ : Set.Iio c, Hier g μ.1 a := by
  unfold Hier; rw [limitRecOn_limit _ _ _ _ h]

/-- **Ladder lemma, closed form.** If `g` is the step of a normal function `f`
(`g (f β) = f (β + 1)`), the hierarchy over `g` at index `c` advances the argument of `f`
by `ω ^ c`. -/
theorem Hier_closed {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormal f)
    (hg : ∀ β, g (f β) = f (β + 1)) : ∀ c β : Ordinal.{0}, Hier g c (f β) = f (β + ω ^ c) := by
  intro c
  induction c using Ordinal.limitRecOn with
  | zero =>
    intro β
    rw [Hier_zero, hg, opow_zero]
  | add_one c ih =>
    intro β
    have it : ∀ n : ℕ, (Hier g c)^[n] (f β) = f (β + ω ^ c * (n : Ordinal.{0})) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Function.iterate_succ_apply', ihn, ih, add_assoc, Nat.cast_succ, mul_add_one]
    rw [Hier_add_one]
    simp only [it]
    rw [← Order.succ_eq_add_one c, opow_succ, ← iSup_mul_natCast,
      (isNormal_add_right β).map_iSup Ordinal.bddAbove_of_small]
    exact (hf.map_iSup Ordinal.bddAbove_of_small).symm
  | limit c hl ih =>
    intro β
    haveI : Nonempty (Set.Iio c) := ⟨⟨0, pos_iff_ne_zero.2 hl.ne_bot⟩⟩
    rw [Hier_limit g hl, opow_limit omega0_ne_zero hl,
      (isNormal_add_right β).map_iSup Ordinal.bddAbove_of_small]
    have hsup : f (⨆ i : Set.Iio c, β + ω ^ i.1) = ⨆ i : Set.Iio c, f (β + ω ^ i.1) :=
      hf.map_iSup Ordinal.bddAbove_of_small
    rw [hsup]
    exact iSup_congr fun μ => ih μ.1 μ.2 β

/-- Level 1: limit rows over a unit.  The step is one limit row, `J 1`. -/
theorem ladder_level1 (c ζ : Ordinal.{0}) : Hier (J 1) c (ε_ ζ) = ε_ (ζ + ω ^ c) :=
  Hier_closed (J 1) (isNormal_veblen 1) J_one_eps c ζ

/-- One pair limit, as a function of the value of the limit forest. -/
noncomputable def pairStep (l : Ordinal.{0}) : Ordinal.{0} := ⨆ j, gseq l 0 j

/-- Level 2: pair limits.  The hierarchy over one pair limit advances the argument of
`φ(2,·)` by `ω ^ c`. -/
theorem ladder_level2 (c β : Ordinal.{0}) : Hier pairStep c (veblen 2 β) = veblen 2 (β + ω ^ c) :=
  Hier_closed pairStep (isNormal_veblen 2) (fun _ => pairLimit_veblen zero_le) c β

/-- **Ladder lemma, diagonal.** Feeding the index of the hierarchy its own value reaches the
next Veblen function: the iterates of `c ↦ φ(o, ω ^ c)` from `0` have supremum
`φ(o+1, 0)`. -/
theorem diag_veblen (o : Ordinal.{0}) :
    ⨆ n : ℕ, (fun c : Ordinal.{0} => veblen o (ω ^ c))^[n] 0 = veblen (o + 1) 0 := by
  set F : Ordinal.{0} → Ordinal.{0} := fun c => veblen o (ω ^ c) with hF
  apply le_antisymm
  · -- every iterate is below the target
    have hθ : ω ^ veblen (o + 1) 0 = veblen (o + 1) 0 := by
      have := veblen_veblen_of_lt (o₁ := 0) (o₂ := o + 1) (Order.lt_add_one_iff.2 zero_le) (0 : Ordinal.{0})
      rwa [veblen_zero_apply] at this
    have hstep : ∀ c, c < veblen (o + 1) 0 → F c < veblen (o + 1) 0 := by
      intro c hc
      have h1 : ω ^ c < veblen (o + 1) 0 := by
        have := (opow_lt_opow_iff_right one_lt_omega0).2 hc
        rwa [hθ] at this
      exact lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 h1) (veblen_veblen_of_lt (lt_add_one o) 0)
    apply Ordinal.iSup_le
    intro n
    have : F^[n] 0 < veblen (o + 1) 0 := by
      induction n with
      | zero => exact veblen_pos
      | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    exact this.le
  · -- the supremum is a common fixed point
    set σ := ⨆ n : ℕ, F^[n] 0 with hσ
    have hFσ : F σ ≤ σ := by
      have h1 : ω ^ σ = ⨆ n : ℕ, ω ^ (F^[n] 0) :=
        (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small
      have h2 : veblen o (⨆ n : ℕ, ω ^ (F^[n] 0)) = ⨆ n : ℕ, veblen o (ω ^ (F^[n] 0)) :=
        (isNormal_veblen o).map_iSup Ordinal.bddAbove_of_small
      show veblen o (ω ^ σ) ≤ σ
      rw [h1, h2]
      apply Ordinal.iSup_le
      intro n
      have : veblen o (ω ^ (F^[n] 0)) = F^[n + 1] 0 := by rw [Function.iterate_succ_apply']
      rw [this]
      exact Ordinal.le_iSup (fun n : ℕ => F^[n] 0) (n + 1)
    have hpow : ω ^ σ = σ :=
      le_antisymm ((right_le_veblen o _).trans hFσ) (right_le_opow σ one_lt_omega0)
    have hfix : veblen o σ = σ := by
      apply le_antisymm _ (right_le_veblen o σ)
      have : veblen o (ω ^ σ) ≤ σ := hFσ
      rwa [hpow] at this
    have hmem : σ ∈ Set.range (veblen (o + 1)) :=
      (mem_range_veblen (by simp)).2 (fun b hb =>
        veblen_eq_self_of_le (Order.lt_add_one_iff.1 hb) hfix)
    obtain ⟨z, hz⟩ := hmem
    exact hz ▸ veblen_le_veblen_iff_right.2 zero_le

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.gseq_isLeast
#print axioms LogicUnity.TrackA.pl_succ
#print axioms LogicUnity.TrackA.iSup_pl
#print axioms LogicUnity.TrackA.Hier_closed
#print axioms LogicUnity.TrackA.ladder_level2
#print axioms LogicUnity.TrackA.diag_veblen
