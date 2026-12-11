import LogicUnity.Lanes.AstraA6.FiniteArityCalibration

/-! Derivative absorption for every positive finite arity of the standard
range-intersection Veblen hierarchy (A-R47 §2, equations 4 and 6). -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal Order LogicUnity.Lanes.AstraA

/-- Transfinite iteration of an operator on ordinal functions, enumerating
the intersection of all preceding ranges at each nonzero limit. -/
noncomputable def rangeHierarchy (S : (O → O) → (O → O)) (f : O → O) (a : O) : O → O :=
  Ordinal.limitRecOn a f (fun _ g => S g)
    (fun l _ ih => enumOrd {z | ∀ j (hj : j < l), z ∈ Set.range (ih j hj)})

variable (S : (O → O) → (O → O)) (f g : O → O)

theorem rangeHierarchy_zero : rangeHierarchy S f 0 = f := by
  unfold rangeHierarchy
  rw [limitRecOn_zero]

theorem rangeHierarchy_succ (a : O) : rangeHierarchy S f (a + 1) = S (rangeHierarchy S f a) := by
  unfold rangeHierarchy
  rw [limitRecOn_add_one]

theorem rangeHierarchy_limit {l : O} (hl : IsSuccLimit l) :
    rangeHierarchy S f l = enumOrd {z | ∀ j < l, z ∈ Set.range (rangeHierarchy S f j)} := by
  unfold rangeHierarchy
  rw [limitRecOn_limit _ _ _ _ hl]

/-- First-stage coincidence propagates through all positive indices. At a
limit, membership in the shared first stage makes either initial range redundant. -/
theorem rangeHierarchy_eq_of_first (h : S f = S g)
    (hf : Set.range (S f) ⊆ Set.range f) (hg : Set.range (S g) ⊆ Set.range g)
    (a : O) (ha : 0 < a) : rangeHierarchy S f a = rangeHierarchy S g a := by
  induction a using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl _ ha).elim
  | add_one a ih =>
    rw [rangeHierarchy_succ, rangeHierarchy_succ]
    rcases eq_or_ne a 0 with rfl | hn
    · simpa only [rangeHierarchy_zero] using h
    · rw [ih (pos_iff_ne_zero.2 hn)]
  | limit l hl ih =>
    rw [rangeHierarchy_limit _ _ hl, rangeHierarchy_limit _ _ hl]
    congr 1
    ext z
    change (∀ j < l, z ∈ Set.range (rangeHierarchy S f j)) ↔
      ∀ j < l, z ∈ Set.range (rangeHierarchy S g j)
    have h1 : (0 : O) + 1 < l := hl.add_one_lt ha
    constructor
    · intro hz j hj
      rcases eq_or_ne j 0 with rfl | hn
      · have hz' := hz _ h1
        rw [rangeHierarchy_succ, rangeHierarchy_zero, h] at hz'
        rw [rangeHierarchy_zero]
        exact hg hz'
      · rw [← ih j hj (pos_iff_ne_zero.2 hn)]
        exact hz j hj
    · intro hz j hj
      rcases eq_or_ne j 0 with rfl | hn
      · have hz' := hz _ h1
        rw [rangeHierarchy_succ, rangeHierarchy_zero, ← h] at hz'
        rw [rangeHierarchy_zero]
        exact hf hz'
      · rw [ih j hj (pos_iff_ne_zero.2 hn)]
        exact hz j hj

/-- Every value of the first diagonal derivative fixes the original base. -/
theorem diagonal_deriv_fixes_base {f : O → O} (hf : IsNormal f) (hp : 0 < f 0)
    {z : O} (hz : z ∈ Set.range (deriv (diagonal f))) : f z = z := by
  have hd := (mem_range_deriv (isNormal_veblenWith_zero hf hp)).1 hz
  change veblenWith f z 0 = z at hd
  have pos := (veblenWith_pos hf hp).trans_eq hd
  have h := veblenWith_veblenWith_of_lt hf pos (0 : O)
  rwa [veblenWith_zero, hd] at h

/-- Conditions used at each successor stage of the range hierarchy. -/
structure DiagonalStep (S : (O → O) → (O → O)) : Prop where
  normal : ∀ {f}, IsNormal f → 0 < f 0 → IsNormal (S f)
  fixes : ∀ {f}, IsNormal f → 0 < f 0 → ∀ x, f (S f x) = S f x

variable {S f g}

/-- At a limit, every preceding range can be replaced by its fixed points:
the very next range enforces that fixed-point requirement. -/
private theorem rangeHierarchy_limit_deriv {l : O} (hl : IsSuccLimit l)
    (hn : ∀ j < l, IsNormal (rangeHierarchy S f j))
    (hstep : ∀ j < l, ∀ x, rangeHierarchy S f j (rangeHierarchy S f (j+1) x) =
      rangeHierarchy S f (j+1) x) :
    rangeHierarchy S f l = derivFamily (fun j : Set.Iio l => rangeHierarchy S f j.1) := by
  rw [rangeHierarchy_limit _ _ hl,
    derivFamily_eq_enumOrd (f := fun j : Set.Iio l => rangeHierarchy S f j.1) (fun j => hn j.1 j.2)]
  congr 1
  ext z
  rw [Set.mem_iInter]
  constructor
  · intro hz j
    obtain ⟨x, rfl⟩ := hz _ (hl.add_one_lt j.2)
    exact hstep _ j.2 x
  · intro hz j hj
    exact ⟨z, hz ⟨j, hj⟩⟩

theorem rangeHierarchy_stages (hs : DiagonalStep S) (hf : IsNormal f) (hp : 0 < f 0) (a : O) :
    IsNormal (rangeHierarchy S f a) ∧ 0 < rangeHierarchy S f a 0 ∧
      ∀ j < a, ∀ x, rangeHierarchy S f j (rangeHierarchy S f a x) = rangeHierarchy S f a x := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [rangeHierarchy_zero]
    exact ⟨hf, hp, fun j hj => (not_lt_zero hj).elim⟩
  | add_one a ih =>
    obtain ⟨hn, hp', down⟩ := ih
    rw [rangeHierarchy_succ]
    have fx := hs.fixes hn hp'
    refine ⟨hs.normal hn hp', pos_iff_ne_zero.2 (fun e => ?_), ?_⟩
    · have h := fx 0
      rw [e] at h
      exact hp'.ne' h
    · intro j hj x
      rcases (Order.lt_add_one_iff.1 hj).lt_or_eq with h | rfl
      · simpa only [fx] using down j h (S (rangeHierarchy S f a) x)
      · exact fx x
  | limit l hl ih =>
    have hn (j : Set.Iio l) := (ih j.1 j.2).1
    have e := rangeHierarchy_limit_deriv hl (fun j hj => (ih j hj).1)
      (fun j hj x => by
        rw [rangeHierarchy_succ]
        exact hs.fixes (ih j hj).1 (ih j hj).2.1 x)
    rw [e]
    have down (j : O) (hj : j < l) (x : O) :=
      derivFamily_fp (i := (⟨j, hj⟩ : Set.Iio l)) (f := fun i : Set.Iio l => rangeHierarchy S f i.1)
        (hn ⟨j,hj⟩) x
    refine ⟨isNormal_derivFamily _, pos_iff_ne_zero.2 (fun hz => ?_), down⟩
    have h := down 0 hl.bot_lt 0
    rw [hz, rangeHierarchy_zero] at h
    exact hp.ne' h

/-- The zero values of the stages form a normal function of the index. -/
theorem rangeHierarchy_diag_normal (hs : DiagonalStep S) (hf : IsNormal f) (hp : 0 < f 0) :
    IsNormal (fun a => rangeHierarchy S f a 0) := by
  let H := rangeHierarchy S f
  let q := fun a => H a 0
  have stages := rangeHierarchy_stages hs hf hp
  have strict : StrictMono q := by
    intro a b hab
    have hz := (stages b).2.2 a hab 0
    have pos := (stages b).2.1
    exact ((stages a).1.strictMono pos).trans_eq hz
  refine isNormal_iff.2 ⟨strict, ?_⟩
  intro l hl t ht
  haveI : Nonempty (Set.Iio l) := ⟨⟨0, hl.bot_lt⟩⟩
  let u := ⨆ b : Set.Iio l, q b.1
  have fixe (j : Set.Iio l) : H j.1 u = u := by
    have hn := (stages j.1).1
    apply le_antisymm _ hn.strictMono.le_apply
    dsimp only [u, H]
    rw [hn.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro b
    let m : Set.Iio l := ⟨max j.1 b.1 + 1, hl.add_one_lt (max_lt j.2 b.2)⟩
    have jm : j.1 < m.1 := (le_max_left _ _).trans_lt (lt_add_one _)
    have bm : b.1 < m.1 := (le_max_right _ _).trans_lt (lt_add_one _)
    have fix := (stages m.1).2.2 j.1 jm 0
    exact (hn.monotone (strict bm).le).trans
      (fix.le.trans (Ordinal.le_iSup (fun b : Set.Iio l => q b.1) m))
  have e := rangeHierarchy_limit_deriv hl (fun j _ => (stages j).1)
    (fun j _ x => (stages (j+1)).2.2 j (lt_add_one _) x)
  obtain ⟨b, hb⟩ := (mem_range_derivFamily (fun j : Set.Iio l => (stages j.1).1)).2 fixe
  change rangeHierarchy S f l 0 ≤ t
  rw [e]
  exact ((isNormal_derivFamily _).monotone (zero_le (a := b))).trans
    (hb.le.trans (Ordinal.iSup_le (fun j => ht j.1 j.2)))

/-- The Veblen diagonal derivative of positive finite arity. Index `r`
denotes A-R47's `Δ_(r+1)`; the first arity uses mathlib's Veblen hierarchy. -/
noncomputable def higherDerivative : ℕ → (O → O) → O → O
  | 0, f => deriv (diagonal f)
  | r+1, f => deriv (fun a => rangeHierarchy (higherDerivative r) f a 0)

theorem higherDerivative_step (r : ℕ) : DiagonalStep (higherDerivative r) := by
  induction r with
  | zero =>
    exact ⟨fun _ _ => isNormal_deriv _, fun hf hp x => diagonal_deriv_fixes_base hf hp ⟨x, rfl⟩⟩
  | succ r ih =>
    refine ⟨fun _ _ => isNormal_deriv _, ?_⟩
    intro f hf hp x
    let z := higherDerivative (r+1) f x
    have eqn : rangeHierarchy (higherDerivative r) f z 0 = z :=
      (mem_range_deriv (rangeHierarchy_diag_normal ih hf hp)).1 ⟨x, rfl⟩
    have stages := rangeHierarchy_stages ih hf hp z
    have h := stages.2.2 0 (stages.2.1.trans_eq eqn) 0
    rwa [rangeHierarchy_zero, eqn] at h

private theorem rangeHierarchy_deriv_eq_of_absorption (hs : DiagonalStep S)
    (hf : IsNormal f) (hp : 0 < f 0) (h : S (deriv f) = S f) (a : O) (ha : 0 < a) :
    rangeHierarchy S (deriv f) a = rangeHierarchy S f a := by
  have fix : ∀ z ∈ Set.range (S f), f z = z := by
    rintro _ ⟨x, rfl⟩
    exact hs.fixes hf hp x
  apply rangeHierarchy_eq_of_first S (deriv f) f h _ _ a ha
  · rw [h]
    exact fun z hz => (mem_range_deriv hf).2 (fix z hz)
  · exact fun z hz => ⟨z, fix z hz⟩

/-- A-R47 (4), uniformly over every positive finite arity. -/
theorem higherDerivative_absorption (r : ℕ) {f : O → O} (hf : IsNormal f) (hp : 0 < f 0)
    (he : ∀ z, f z = z → ω ^ z = z) : higherDerivative r (deriv f) = higherDerivative r f := by
  induction r with
  | zero => exact diagonal_deriv_absorption hf hp he
  | succ r ih =>
    have hstep := higherDerivative_step r
    have hd := isNormal_deriv f
    have hdp : 0 < deriv f 0 := by
      rw [← veblenWith_one hf]
      exact veblenWith_pos hf hp
    have stage := rangeHierarchy_deriv_eq_of_absorption hstep hf hp ih
    change deriv _ = deriv _
    rw [deriv_eq_enumOrd (rangeHierarchy_diag_normal hstep hd hdp),
      deriv_eq_enumOrd (rangeHierarchy_diag_normal hstep hf hp)]
    congr 1
    ext z
    change rangeHierarchy _ (deriv f) z 0 = z ↔ rangeHierarchy _ f z 0 = z
    rcases eq_or_ne z 0 with rfl | hn
    · simp only [rangeHierarchy_zero, hdp.ne', hp.ne']
    · rw [stage z (pos_iff_ne_zero.2 hn)]

/-- A-R47 (6). The hierarchies over the two bases agree at each positive
ordinal stage, uniformly over positive finite arities. -/
theorem higherDerivative_stages_absorption (r : ℕ) {f : O → O} (hf : IsNormal f) (hp : 0 < f 0)
    (he : ∀ z, f z = z → ω ^ z = z) (a : O) (ha : 0 < a) :
    rangeHierarchy (higherDerivative r) (deriv f) a = rangeHierarchy (higherDerivative r) f a :=
  rangeHierarchy_deriv_eq_of_absorption (higherDerivative_step r) hf hp
    (higherDerivative_absorption r hf hp he) a ha

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.rangeHierarchy_eq_of_first
#print axioms LogicUnity.Lanes.AstraA6.rangeHierarchy_stages
#print axioms LogicUnity.Lanes.AstraA6.higherDerivative_step
#print axioms LogicUnity.Lanes.AstraA6.higherDerivative_absorption
#print axioms LogicUnity.Lanes.AstraA6.higherDerivative_stages_absorption
