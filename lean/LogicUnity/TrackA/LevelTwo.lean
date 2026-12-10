import LogicUnity.TrackA.PairLimit

/-!
# LogicUnity.TrackA.LevelTwo

The level-two valuation (notes A-R15 §3, A-R16) as a fourth constructor, and its exact
range.

`U2` extends unit forests by `gen init pre post`: after the forest `init`, a limit row
with items `pre`, a generator row on it, and the forest `post` below it.  Its value is
`H (t2 init) (t2 pre) (t2 post)`, where for `τ = 0` the operator `H l a τ` adds one unit
whose limit forest is the left context, and for `τ ≥ 1` it applies the hierarchy over one
pair limit at index `τ - 1`.

Kernel-checked here:

* `t2_lt_phi30` — every value is below `φ(3,0)`;
* `t2_surjective` — every ordinal below `φ(3,0)` is the value of a *placed* term (generator
  rows only on limit rows of a unit);
* `t2_range` — the values are exactly the ordinals below `veblen 3 0`;
* `t2_ofU` — on unit forests the valuation is the old one;
* `t2_psi2`, `t2_psiW` — the terms of the patterns Ψ₂ and Ψ_ω have values `φ(2,1)` and
  `φ(2,ω)`.

These are statements about the valuation.  That Qi's rank of the corresponding patterns
equals it is Theorem Φ for one pair limit and conjecture LU-A-C6 in general.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-! ### Fixed points of `ε` are closed under everything used so far -/

section fp

variable {σ : Ordinal.{0}} (hσ : ε_ σ = σ)

include hσ

theorem fp_opow : ω ^ σ = σ := by rw [← hσ]; exact omega0_opow_epsilon σ

theorem fp_prin : IsPrincipal (· + ·) σ := by
  rw [← fp_opow hσ]; exact isPrincipal_add_omega0_opow σ

theorem fp_opow_lt {y : Ordinal.{0}} (hy : y < σ) : ω ^ y < σ := by
  have := (opow_lt_opow_iff_right one_lt_omega0).2 hy
  rwa [fp_opow hσ] at this

theorem fp_pos : (0 : Ordinal.{0}) < σ := by rw [← hσ]; exact veblen_pos

theorem fp_one_lt : (1 : Ordinal.{0}) < σ := by
  have := fp_opow_lt hσ (fp_pos hσ)
  simpa using this

theorem fp_eps_lt {y : Ordinal.{0}} (hy : y < σ) : ε_ y < σ :=
  lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 hy) hσ

theorem fp_J_lt {l a : Ordinal.{0}} (hl : l < σ) (ha : a < σ) : J l a < σ := by
  have hac : a < ε_ (a + 1) :=
    lt_of_le_of_lt (right_le_veblen 1 a) (veblen_lt_veblen_iff_right.2 (lt_add_one a))
  have hJ : J l a ≤ ε_ (a + 1 + ω ^ (1 + l)) := J_le_eps _ _ _ hac
  have hidx : a + 1 + ω ^ (1 + l) < σ :=
    fp_prin hσ (fp_prin hσ ha (fp_one_lt hσ)) (fp_opow_lt hσ (fp_prin hσ (fp_one_lt hσ) hl))
  exact lt_of_le_of_lt hJ (fp_eps_lt hσ hidx)

theorem fp_gstep_lt {l a : Ordinal.{0}} (hl : l < σ) (ha : a < σ) : l + ω ^ J l a < σ :=
  fp_prin hσ hl (fp_opow_lt hσ (fp_J_lt hσ hl ha))

theorem gseq_lt_fp' {l₀ a : Ordinal.{0}} (hl : l₀ < σ) (ha : a < σ) : ∀ j, gseq l₀ a j < σ
  | 0 => hl
  | j + 1 => fp_gstep_lt hσ (gseq_lt_fp' hl ha j) ha

end fp

/-! ### One pair limit with a general item value, and its hierarchy -/

/-- One pair limit over a limit forest of value `l`, the repeated limit row having item
value `a`. -/
noncomputable def pairStepA (a l : Ordinal.{0}) : Ordinal.{0} := ⨆ j, gseq l a j

theorem pairStepA_zero : pairStepA 0 = pairStep := rfl

theorem gseq_mono_left {l l' : Ordinal.{0}} (a : Ordinal.{0}) (h : l ≤ l') :
    ∀ j, gseq l a j ≤ gseq l' a j
  | 0 => h
  | j + 1 => add_le_add (gseq_mono_left a h j)
      (opow_le_opow_right omega0_pos (J_mono a (gseq_mono_left a h j)))

theorem pairStepA_mono (a : Ordinal.{0}) : Monotone (pairStepA a) := fun _ l' h =>
  Ordinal.iSup_le fun j => (gseq_mono_left a h j).trans (Ordinal.le_iSup (gseq l' a) j)

theorem pairStepA_le_fp {σ l a : Ordinal.{0}} (hσ : ε_ σ = σ) (hl : l < σ) (ha : a < σ) :
    pairStepA a l ≤ σ :=
  Ordinal.iSup_le fun j => (gseq_lt_fp' hσ hl ha j).le

theorem pairStepA_veblen {a β : Ordinal.{0}} (ha : a ≤ veblen 2 β) :
    pairStepA a (veblen 2 β) = veblen 2 (β + 1) := pairLimit_veblen ha

theorem Hier_mono {g : Ordinal.{0} → Ordinal.{0}} (hg : Monotone g) :
    ∀ c : Ordinal.{0}, Monotone (Hier g c) := by
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => rw [Hier_zero]; exact hg
  | add_one c ih =>
    intro a b h
    show Hier g (c + 1) a ≤ Hier g (c + 1) b
    rw [Hier_add_one, Hier_add_one]
    apply Ordinal.iSup_le
    intro n
    exact (ih.iterate n h).trans (Ordinal.le_iSup (fun n : ℕ => (Hier g c)^[n] b) n)
  | limit c hl ih =>
    intro a b h
    show Hier g c a ≤ Hier g c b
    rw [Hier_limit g hl, Hier_limit g hl]
    apply Ordinal.iSup_le
    intro μ
    exact (ih μ.1 μ.2 h).trans (Ordinal.le_iSup (fun ν : Set.Iio c => Hier g ν.1 b) μ)

/-- The hierarchy over a pair limit is bounded by a value of `φ(2,·)`. -/
theorem Hier_pairStepA_le (a c l : Ordinal.{0}) :
    Hier (pairStepA a) c l ≤ veblen 2 (a + (l + ω ^ c)) := by
  have hf : IsNormal (fun β : Ordinal.{0} => veblen 2 (a + β)) :=
    (isNormal_veblen 2).comp (isNormal_add_right a)
  have hg : ∀ β : Ordinal.{0}, pairStepA a (veblen 2 (a + β)) = veblen 2 (a + (β + 1)) := by
    intro β
    rw [pairStepA_veblen (le_self_add.trans (right_le_veblen 2 _)), add_assoc]
  have hcl := Hier_closed (pairStepA a) hf hg c l
  have hl : l ≤ veblen 2 (a + l) := le_add_self.trans (right_le_veblen 2 _)
  exact (Hier_mono (pairStepA_mono a) c hl).trans hcl.le

/-! ### The operator of the fourth constructor -/

/-- The action of "limit row with items of value `a`, generator row, forest of value `τ`
below" on a limit forest of value `l`. -/
noncomputable def H (l a τ : Ordinal.{0}) : Ordinal.{0} :=
  if τ = 0 then l + ω ^ J l a else Hier (pairStepA a) (τ - 1) l

/-- Unit forests with a generator constructor. -/
inductive U2 : Type
  | nil : U2
  | child (init kids : U2) : U2
  | unit (init lam : U2) : U2
  | gen (init pre post : U2) : U2

/-- The level-two valuation. -/
noncomputable def t2 : U2 → Ordinal.{0}
  | .nil => 0
  | .child i k => t2 i + ω ^ t2 k
  | .unit i l => J (t2 l) (t2 i)
  | .gen i p q => H (t2 i) (t2 p) (t2 q)

/-- Unit forests are the terms without the fourth constructor. -/
def ofU : U → U2
  | .nil => .nil
  | .child i k => .child (ofU i) (ofU k)
  | .unit i l => .unit (ofU i) (ofU l)

theorem t2_ofU : ∀ x : U, t2 (ofU x) = U.t x
  | .nil => rfl
  | .child i k => by simp [ofU, t2, U.t, t2_ofU i, t2_ofU k]
  | .unit i l => by simp [ofU, t2, U.t, t2_ofU i, t2_ofU l]

/-! ### Upper bound: `φ(3,0)` -/

/-- `φ(3,0)`. -/
noncomputable def phi30 : Ordinal.{0} := veblen 3 0

theorem eps_phi30 : ε_ phi30 = phi30 := veblen_veblen_of_lt (by norm_num) 0

theorem veblen2_phi30 : veblen 2 phi30 = phi30 := veblen_veblen_of_lt (by norm_num) 0

theorem veblen2_lt_phi30 {x : Ordinal.{0}} (h : x < phi30) : veblen 2 x < phi30 :=
  lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 h) veblen2_phi30

theorem H_lt_phi30 {l a τ : Ordinal.{0}} (hl : l < phi30) (ha : a < phi30) (hτ : τ < phi30) :
    H l a τ < phi30 := by
  unfold H
  split_ifs with h0
  · exact fp_gstep_lt eps_phi30 hl ha
  · refine lt_of_le_of_lt (Hier_pairStepA_le a (τ - 1) l) (veblen2_lt_phi30 ?_)
    have hc : τ - 1 < phi30 := lt_of_le_of_lt (Ordinal.sub_le_self τ 1) hτ
    exact fp_prin eps_phi30 ha (fp_prin eps_phi30 hl (fp_opow_lt eps_phi30 hc))

theorem t2_lt_phi30 : ∀ x : U2, t2 x < phi30
  | .nil => fp_pos eps_phi30
  | .child i k => fp_prin eps_phi30 (t2_lt_phi30 i) (fp_opow_lt eps_phi30 (t2_lt_phi30 k))
  | .unit i l => fp_J_lt eps_phi30 (t2_lt_phi30 l) (t2_lt_phi30 i)
  | .gen i p q => H_lt_phi30 (t2_lt_phi30 i) (t2_lt_phi30 p) (t2_lt_phi30 q)

/-! ### Lower bound: every ordinal below `φ(3,0)` is a value -/

theorem H_one (l : Ordinal.{0}) : H l 0 1 = pairStepA 0 l := by
  unfold H
  rw [if_neg one_ne_zero, Ordinal.sub_self, Hier_zero]

theorem H_one_add (l c : Ordinal.{0}) : H l 0 (1 + c) = Hier (pairStepA 0) c l := by
  unfold H
  have h : (1 : Ordinal.{0}) + c ≠ 0 := by
    intro h0
    have : (1 : Ordinal.{0}) ≤ 0 := h0 ▸ (le_self_add : (1 : Ordinal.{0}) ≤ 1 + c)
    exact absurd this (by norm_num)
  rw [if_neg h, Ordinal.add_sub_cancel]

/-- A leaf child: the forest of value 1. -/
def leaf : U2 := .child .nil .nil

theorem t2_leaf : t2 leaf = 1 := by simp [leaf, t2]

mutual
/-- Terms that correspond to patterns: usable as the items of a node. -/
inductive Placed : U2 → Prop
  | nil : Placed .nil
  | child {i k : U2} : Placed i → Placed k → Placed (.child i k)
  | unit {i l : U2} : Placed i → PlacedL l → Placed (.unit i l)
/-- Usable as the limit forest of a unit: here, and only here, limit rows may carry a
generator row. -/
inductive PlacedL : U2 → Prop
  | of {x : U2} : Placed x → PlacedL x
  | child {i k : U2} : PlacedL i → Placed k → PlacedL (.child i k)
  | gen {i p q : U2} : PlacedL i → Placed p → Placed q → PlacedL (.gen i p q)
end

theorem placed_leaf : Placed leaf := Placed.child Placed.nil Placed.nil

/-- Root, child, and on the child one unit with limit forest `F`. -/
def wrap (F : U2) : U2 := .child .nil (.child .nil (.unit .nil F))

theorem placed_wrap {F : U2} (h : PlacedL F) : Placed (wrap F) :=
  Placed.child Placed.nil (Placed.child Placed.nil (Placed.unit Placed.nil h))

/-- If the limit forest has a value that is a fixed point of `ε`, the whole pattern has
the same value. -/
theorem t2_wrap {F : U2} {α : Ordinal.{0}} (hε : ε_ α = α) (hF : t2 F = α) : t2 (wrap F) = α := by
  have hfix : ω ^ α = α := fp_opow hε
  have hω : ω ≤ α := by
    have := opow_le_opow_right omega0_pos (fp_one_lt hε).le
    rwa [opow_one, hfix] at this
  show t2 U2.nil + ω ^ (t2 U2.nil + ω ^ J (t2 F) (t2 U2.nil)) = α
  rw [hF]
  show (0 : Ordinal.{0}) + ω ^ ((0 : Ordinal.{0}) + ω ^ J α 0) = α
  rw [J_zero_of_omega_le hω, hfix, hε, zero_add, zero_add, hfix, hfix]

theorem t2_surjective : ∀ α : Ordinal.{0}, α < phi30 → ∃ x : U2, Placed x ∧ t2 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨.nil, Placed.nil, by simp [t2, h0]⟩
    obtain ⟨β, e, hdec, hβ⟩ := right_decomp α (pos_iff_ne_zero.2 h0)
    have hpow : ω ^ e ≤ α := by rw [hdec]; exact le_add_self
    have he : e ≤ α := (right_le_opow e one_lt_omega0).trans hpow
    rcases he.lt_or_eq with he | he
    · obtain ⟨i, hpi, hi⟩ := ih β hβ (hβ.trans hα)
      obtain ⟨k, hpk, hk⟩ := ih e he (he.trans hα)
      exact ⟨.child i k, Placed.child hpi hpk, by simp only [t2, hi, hk]; exact hdec.symm⟩
    · rw [he] at hpow
      have hfix : ω ^ α = α := le_antisymm hpow (right_le_opow α one_lt_omega0)
      have hprin : IsPrincipal (· + ·) α := by
        rw [← hfix]; exact isPrincipal_add_omega0_opow α
      have h1 : (1 : Ordinal.{0}) < α := by
        have hpos : (0 : Ordinal.{0}) < α := pos_iff_ne_zero.2 h0
        have := (opow_lt_opow_iff_right one_lt_omega0).2 hpos
        rw [hfix] at this
        simpa using this
      have hmem : α ∈ Set.range (veblen 1) := (mem_range_veblen one_ne_zero).2 (fun b hb => by
        have hb0 : b = 0 := Order.lt_one_iff.1 hb
        subst hb0
        rw [veblen_zero_apply]; exact hfix)
      obtain ⟨ξ, hξ⟩ := hmem
      have hξle : ξ ≤ α := hξ ▸ right_le_veblen 1 ξ
      rcases hξle.lt_or_eq with hξlt | hξeq
      · -- an epsilon number with smaller index: a unit
        rcases eq_or_ne ξ 0 with hξ0 | hξ0
        · refine ⟨.unit .nil leaf, Placed.unit Placed.nil (PlacedL.of placed_leaf), ?_⟩
          show J (t2 leaf) (t2 U2.nil) = α
          rw [t2_leaf]
          show J 1 0 = α
          rw [J_one_zero, ← hξ, hξ0]
        · obtain ⟨ζ, c, hξdec, hζ⟩ := right_decomp ξ (pos_iff_ne_zero.2 hξ0)
          have hεζ : ε_ ζ < α := by rw [← hξ]; exact veblen_lt_veblen_iff_right.2 hζ
          obtain ⟨i, hpi, hi⟩ := ih (ε_ ζ) hεζ (hεζ.trans hα)
          have hc : c ≤ ξ :=
            (right_le_opow c one_lt_omega0).trans (by rw [hξdec]; exact le_add_self)
          have h1c : 1 + c < α := hprin h1 (lt_of_le_of_lt hc hξlt)
          obtain ⟨l, hpl, hl⟩ := ih (1 + c) h1c (h1c.trans hα)
          refine ⟨.unit i l, Placed.unit hpi (PlacedL.of hpl), ?_⟩
          show J (t2 l) (t2 i) = α
          rw [hl, hi, J_eps, ← hξdec]
          exact hξ
      · -- a fixed point of ε: a value of φ(2,·) with smaller argument: the fourth constructor
        have hεα : ε_ α = α := by rw [← hξeq] at hξ ⊢; exact hξ
        obtain ⟨ζ, hζ⟩ := fp_mem_range hεα
        have hζle : ζ ≤ α := hζ ▸ right_le_veblen 2 ζ
        have hζlt : ζ < α := by
          rcases hζle.lt_or_eq with h | h
          · exact h
          · exfalso
            rw [h] at hζ
            have hmem3 : α ∈ Set.range (veblen 3) := (mem_range_veblen (by norm_num)).2
              (fun b hb => by
                have h3 : (3 : Ordinal.{0}) = 2 + 1 := by norm_num
                rw [h3] at hb
                exact veblen_eq_self_of_le (Order.lt_add_one_iff.1 hb) hζ)
            obtain ⟨z, hz⟩ := hmem3
            have : phi30 ≤ α := hz ▸ veblen_le_veblen_iff_right.2 zero_le
            exact absurd hα (not_lt.2 this)
        rcases eq_or_ne ζ 0 with hζ0 | hζ0
        · refine ⟨wrap (.gen .nil .nil leaf),
            placed_wrap (PlacedL.gen (PlacedL.of Placed.nil) Placed.nil placed_leaf),
            t2_wrap hεα ?_⟩
          show H (t2 U2.nil) (t2 U2.nil) (t2 leaf) = α
          rw [t2_leaf]
          show H 0 0 1 = α
          rw [H_one, ← hζ, hζ0]
          exact pairLimit_zero le_rfl veblen_pos
        · obtain ⟨ζ', c, hζdec, hζ'⟩ := right_decomp ζ (pos_iff_ne_zero.2 hζ0)
          have hv : veblen 2 ζ' < α := by rw [← hζ]; exact veblen_lt_veblen_iff_right.2 hζ'
          obtain ⟨i, hpi, hi⟩ := ih (veblen 2 ζ') hv (hv.trans hα)
          have hc : c ≤ ζ :=
            (right_le_opow c one_lt_omega0).trans (by rw [hζdec]; exact le_add_self)
          have h1c : 1 + c < α := hprin h1 (lt_of_le_of_lt hc hζlt)
          obtain ⟨q, hpq, hq⟩ := ih (1 + c) h1c (h1c.trans hα)
          refine ⟨wrap (.gen i .nil q),
            placed_wrap (PlacedL.gen (PlacedL.of hpi) Placed.nil hpq), t2_wrap hεα ?_⟩
          show H (t2 i) (t2 U2.nil) (t2 q) = α
          rw [hi, hq]
          show H (veblen 2 ζ') 0 (1 + c) = α
          rw [H_one_add, pairStepA_zero, ladder_level2, ← hζdec, hζ]

/-- **Range of the level-two valuation**: exactly the ordinals below `φ(3,0)` — already on
the terms in which generator rows sit only on limit rows of a unit. -/
theorem t2_range (α : Ordinal.{0}) : (∃ x : U2, Placed x ∧ t2 x = α) ↔ α < veblen 3 0 := by
  constructor
  · rintro ⟨x, _, rfl⟩; exact t2_lt_phi30 x
  · exact t2_surjective α

/-! ### The two patterns of A-R15 -/

/-- Φ₂'s limit forest: a limit row with a generator row and one row below it. -/
def phi2Forest : U2 := .gen .nil .nil leaf

theorem t2_phi2Forest : t2 phi2Forest = veblen 2 0 := by
  show H (t2 U2.nil) (t2 U2.nil) (t2 leaf) = _
  rw [t2_leaf]
  show H 0 0 1 = _
  rw [H_one]
  exact pairLimit_zero le_rfl veblen_pos

/-- The pattern Φ₂ as a term: value `φ(2,0)`, as in Theorem Φ. -/
theorem t2_phi2 : t2 (wrap phi2Forest) = veblen 2 0 :=
  t2_wrap (eps_veblen_two 0) t2_phi2Forest

/-- Ψ₂: a second pair limit after the first. -/
theorem t2_psi2 : t2 (.gen phi2Forest .nil leaf) = veblen 2 1 := by
  show H (t2 phi2Forest) (t2 U2.nil) (t2 leaf) = _
  rw [t2_phi2Forest, t2_leaf]
  show H (veblen 2 0) 0 1 = _
  rw [H_one, pairStepA_veblen zero_le, zero_add]

/-- Ψ_ω: two rows below the limit row after its generator row. -/
theorem t2_psiW : t2 (.gen .nil .nil (.child leaf .nil)) = veblen 2 ω := by
  show H (t2 U2.nil) (t2 U2.nil) (t2 (U2.child leaf U2.nil)) = _
  have h2 : t2 (U2.child leaf U2.nil) = 1 + 1 := by
    show t2 leaf + ω ^ t2 U2.nil = 1 + 1
    rw [t2_leaf]; simp [t2]
  rw [h2]
  show H 0 0 (1 + 1) = _
  rw [H_one_add]
  have hstep : Hier (pairStepA 0) 1 0 = ⨆ n : ℕ, (Hier (pairStepA 0) 0)^[n] 0 := by
    have := Hier_add_one (pairStepA 0) 0 0
    rwa [zero_add] at this
  rw [hstep]
  -- the finite iterates of one pair limit from 0 are 0, φ(2,0), φ(2,1), …
  have hit : ∀ n : ℕ, (Hier (pairStepA 0) 0)^[n + 1] 0 = veblen 2 (n : Ordinal.{0}) := by
    intro n
    induction n with
    | zero =>
      rw [Function.iterate_one, Hier_zero, Nat.cast_zero]
      exact pairLimit_zero le_rfl veblen_pos
    | succ n ihn =>
      rw [Function.iterate_succ_apply', ihn, Hier_zero, pairStepA_veblen zero_le, Nat.cast_succ]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    cases n with
    | zero => exact zero_le
    | succ n =>
      rw [hit n]
      exact veblen_le_veblen_iff_right.2 (natCast_lt_omega0 n).le
  · rw [← iSup_natCast, (isNormal_veblen 2).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    rw [← hit n]
    exact Ordinal.le_iSup (fun n : ℕ => (Hier (pairStepA 0) 0)^[n] 0) (n + 1)

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.t2_range
#print axioms LogicUnity.TrackA.t2_phi2
#print axioms LogicUnity.TrackA.t2_psi2
#print axioms LogicUnity.TrackA.t2_psiW
