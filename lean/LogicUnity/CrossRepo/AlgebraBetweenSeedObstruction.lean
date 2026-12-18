import LogicUnity.CrossRepo.RoadmapAudit3
import LogicUnity.CrossRepo.MeasuredChain
import LogicUnity.CrossRepo.FactLogic
import LogicUnity.CrossRepo.AppFiniteCriticalAction

/-!
# ALGEBRA: Cofinality Obstruction to Between-Seed Application `r ∘ k = k ∘ j` on `IterUlt M`

Settles `ROADMAP.md` Active Target 1 (`ALGEBRA`, Track A / `REALIZE`):
> "Take `j = up` and `k` the shift fixing index `0` and advancing the rest. Construct a
> fact-preserving mover `r` at `s₀` with `r ∘ k = k ∘ j` on the iterated ultrapower, or give
> a finite obstruction to that extension. First require the same intermediate point `r(s₁)`
> in the transported triple and a completion with its image answer. Check the predicted
> critical action against the finite action of `A-R1176`."

## Main results

1. **Cofinality of `shift` on `Iio (seed 1)` (`cofinal_shift_of_lt_seed`,
   `cofinal_up_pow_of_lt_seed`):**
   For any normal measure `M` on a well-order `Ω` and any strictly monotone `φ : ℕ → ℕ`,
   `shift M φ hφ` maps `Iio (seed M 1)` cofinally into `Iio (seed M (φ 0 + 1))`.
   In particular, `(up M)^[n]` maps `Iio (seed M 1)` cofinally into `Iio (seed M (n + 1))`.

2. **Finite & global obstruction (`finite_obstruction_between_seeds`,
   `no_strictMono_between_seed_application`, `no_strictMono_rk_eq_kj`, `no_moverI_rk_eq_kj`,
   `no_strictMono_general_shift_application`):**
   Let `j = up M` and `k = shift M (fun i => if i = 0 then 0 else i + 1) _`.
   Because `k` fixes every `b < seed M 1` and `k ∘ j = j ∘ j` is cofinal from `Iio (seed M 1)`
   into `Iio (seed M 3)`:
   - For every candidate `y < seed M 3` (in particular any `y ∈ (s₂, s₃)`), there is an explicit
     single witness `b < seed M 1` with `k b = b` and `y < k (j b) < seed M 3`.
   - Hence **no** strictly monotone map `r : IterUlt M → IterUlt M` (even without `Fact`
     preservation or `MoverI`) can satisfy `r ∘ k = k ∘ j`.
   - The same obstruction rules out `r ∘ shift φ = shift φ ∘ shift ψ` for any `φ, ψ` with
     `φ 0 = 0`, `1 < φ 1`, and `φ (ψ 1) ≤ φ (ψ 0) + 1` (covering all `j = up^[a]`, `a ≥ 1`,
     and all shifts `k` fixing index `0` and shifting `≥ 1` by `+d`, `d ≥ 1`).

3. **Positive local concrete test (`concrete_test_double_complete`,
   `exists_between_seed_triple`, `exists_between_seed_triple_and_complete`):**
   Locally, the concrete test from `ROADMAP.md` (`j³`, `j²`, `A = [s₀, s₂]`, `c ≥ s₆`) succeeds:
   `Fact [s₀, s₂, s₃, s₅, c] 2` holds via `double_complete`, and by `FactLogic.seeds_indiscernible`
   there exists `y ∈ (s₂, s₃)` satisfying both `Fact [s₂, y, s₃] 1` and
   `Fact [s₀, s₂, y, s₃, s₅, (up M)^[3] y, c] 3` (with image completion answer `(up M)^[3]`).
   Thus the obstruction is purely the global order-cofinality of `j² '' Iio s₁` in `Iio s₃`.

4. **Comparison with `A-R1176` (`finite_rk_eq_kj`, `finite_action_values_N5`,
   `finite_action_values_N6`):**
   In `AppFiniteCriticalAction`, `rTerm = (gen · gen) · gen` satisfies
   `actN N rTerm (actN N kTerm x) = actN N kTerm (actN N jTerm x)` for all `N` and `x`,
   and we check its concrete critical action values by `decide`.
-/

namespace LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.JointPins (up up_strict succ_strict orbit_up)
open LogicUnity.CrossRepo.CompletionLos (fact_shift seed_fact)
open LogicUnity.CrossRepo.ImageMover
open LogicUnity.CrossRepo.MeasuredChain (Idx idx_iio idx_fin_pow)
open LogicUnity.CrossRepo.FactLogic (Fm Sat push seeds_indiscernible)

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

section Cofinality

variable {Ω : Type u} [LinearOrder Ω]

/-- For a normal measure `M` on `Ω`, any function `f : (Fin (n + 1) → Ω) → Ω` is strictly
bounded at each last coordinate `z : Ω` over all strictly smaller prefixes `u : Fin n → Iio z`. -/
theorem exists_bound_fin_Iio (M : NormalMeasure Ω) (n : ℕ) (f : (Fin (n + 1) → Ω) → Ω) (z : Ω) :
    ∃ h : Ω, ∀ u : Fin n → Ω, (∀ i : Fin n, u i < z) → f (Fin.snoc u z) < h := by
  have hidx : Idx M (Fin n → Set.Iio z) := idx_fin_pow (idx_iio (W := M) z) n
  let H : (Fin n → Set.Iio z) → Set Ω := fun t => Set.Ioi (f (Fin.snoc (fun i => (t i).1) z))
  have hH : ∀ t, H t ∈ M.U := fun t => M.tail _
  obtain ⟨h, hh⟩ := M.U.nonempty_of_mem (hidx H hH)
  refine ⟨h, fun u hu => ?_⟩
  let t : Fin n → Set.Iio z := fun i => ⟨u i, hu i⟩
  exact Set.mem_iInter.mp hh t

/-- **Cofinality of `shift` on `Iio (seed M 1)`:** for every strictly monotone `φ : ℕ → ℕ` and
every `y < seed M (φ 0 + 1)`, there exists `b < seed M 1` such that `y < shift M φ hφ b`. -/
theorem cofinal_shift_of_lt_seed (M : NormalMeasure Ω) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {y : IterUlt M} (hy : y < seed (M := M) (φ 0 + 1)) :
    ∃ b : IterUlt M, b < seed (M := M) 1 ∧ y < shift M φ hφ b := by
  classical
  obtain ⟨f, rfl⟩ := exists_arity_le_of_lt_seed M hy
  let n := φ 0
  let h : Ω → Ω := fun z => (exists_bound_fin_Iio M n f z).choose
  have hh : ∀ (z : Ω) (u : Fin n → Ω), (∀ i : Fin n, u i < z) → f (Fin.snoc u z) < h z :=
    fun z => (exists_bound_fin_Iio M n f z).choose_spec
  let b : IterUlt M := IterUlt.mk ⟨1, fun xs => h (xs 0)⟩
  refine ⟨b, arity_le_lt_seed M (fun xs : Fin 1 → Ω => h (xs 0)), ?_⟩
  rw [shift_mk]
  change PreUlt.lt M ⟨n + 1, f⟩ (PreUlt.shift φ hφ ⟨1, fun xs => h (xs 0)⟩)
  have hle : n + 1 ≤ φ 1 := Nat.succ_le_of_lt (hφ (show 0 < 1 by decide))
  rw [PreUlt.lt_iff_at M _ _ hle le_rfl]
  refine prodMem_mono M (fun xs hxs => ?_) (prodMem_strictMono M (φ 1))
  let u : Fin n → Ω := fun i => xs ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hle⟩
  have hu : ∀ i : Fin n, u i < xs ⟨n, hle⟩ := fun i =>
    hxs (Fin.mk_lt_mk.mpr i.2)
  have hsnoc : Fin.snoc u (xs ⟨n, hle⟩) = fun i : Fin (n + 1) => xs (Fin.castLE hle i) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      rfl
    · simp only [Fin.snoc_castSucc]
      rfl
  change f (fun i : Fin (n + 1) => xs (Fin.castLE hle i)) < h (xs ⟨φ 0, hφ (show 0 < 1 by decide)⟩)
  rw [← hsnoc]
  exact hh (xs ⟨n, hle⟩) u hu

/-- `up^[n]` is the slot shift `i ↦ i + n`. -/
theorem up_iter_eq_shift (M : NormalMeasure Ω) (n : ℕ) (x : IterUlt M) :
    (up M)^[n] x = shift M (fun i => i + n) (fun _ _ h => Nat.add_lt_add_right h n) x := by
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine Quotient.inductionOn x fun a => ?_
    apply Quotient.sound
    change PreUlt.equiv M a (PreUlt.shift (fun i => i + 0) _ a)
    rw [PreUlt.equiv_iff_at M _ _ le_rfl (by simp [PreUlt.shift])]
    exact prodMem_mono M (fun _ _ => rfl) (prodMem_univ M a.arity)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change shift M (fun i => i + 1) succ_strict
      (shift M (fun i => i + n) (fun _ _ h => Nat.add_lt_add_right h n) x) = _
    rw [← shift_comp]
    congr 1

/-- **Cofinality of `up^[n]` on `Iio (seed M 1)`:** for every `n : ℕ` and every
`y < seed M (n + 1)`, there exists `b < seed M 1` such that `y < (up M)^[n] b`. -/
theorem cofinal_up_pow_of_lt_seed (M : NormalMeasure Ω) (n : ℕ)
    {y : IterUlt M} (hy : y < seed (M := M) (n + 1)) :
    ∃ b : IterUlt M, b < seed (M := M) 1 ∧ y < (up M)^[n] b := by
  let φ : ℕ → ℕ := fun i => i + n
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right h n
  have hy' : y < seed (M := M) (φ 0 + 1) := by simpa [φ] using hy
  obtain ⟨b, hb, hlt⟩ := cofinal_shift_of_lt_seed M hφ hy'
  exact ⟨b, hb, by rwa [up_iter_eq_shift M n b]⟩

end Cofinality

section Obstruction

variable {Ω : Type u} [LinearOrder Ω]

/-- Index shift fixing `0` and advancing every positive index by `1`. -/
def kShift (i : ℕ) : ℕ := if i = 0 then 0 else i + 1

theorem kShift_strictMono : StrictMono kShift := by
  intro a b hab
  unfold kShift
  split_ifs <;> omega

/-- The shift `k` fixing index `0` (`seed 0`) and advancing every positive seed `s_{i+1} ↦ s_{i+2}`. -/
def kMap (M : NormalMeasure Ω) : IterUlt M → IterUlt M :=
  shift M kShift kShift_strictMono

theorem kMap_seed_zero (M : NormalMeasure Ω) :
    kMap M (seed (M := M) 0) = seed (M := M) 0 :=
  shift_seed M kShift kShift_strictMono 0

theorem kMap_seed_succ (M : NormalMeasure Ω) (n : ℕ) :
    kMap M (seed (M := M) (n + 1)) = seed (M := M) (n + 2) :=
  shift_seed M kShift kShift_strictMono (n + 1)

theorem kMap_fix_lt_seed_one (M : NormalMeasure Ω) {b : IterUlt M} (hb : b < seed (M := M) 1) :
    kMap M b = b :=
  shift_fix_lt_seed M kShift kShift_strictMono 1 (fun k hk => by
    have : k = 0 := by omega
    subst this; rfl) hb

theorem kMap_comp_up (M : NormalMeasure Ω) (x : IterUlt M) :
    kMap M (up M x) = up M (up M x) := by
  unfold kMap up
  rw [← shift_comp, ← shift_comp]
  have hfun : (kShift ∘ fun i => i + 1) = ((fun i => i + 1) ∘ fun i => i + 1) := by
    funext i
    simp [kShift]
  congr 1

theorem kMap_fact [WellFoundedLT Ω] (M : NormalMeasure Ω) (zs : List (IterUlt M)) (l : ℕ) :
    Fct (zs.map (kMap M)) l ↔ Fct zs l :=
  fact_shift kShift_strictMono zs l

/-- **Finite (1-point) obstruction for every candidate `y = r(s₁) < s₃`:**
For any `y < seed M 3` (in particular any `y ∈ (s₂, s₃)`), there is a single element
`b < seed M 1` fixed by `kMap M` whose image `kMap M (up M b) = (up M)^[2] b` strictly exceeds `y`
while staying below `seed M 3`. -/
theorem finite_obstruction_between_seeds (M : NormalMeasure Ω)
    {y : IterUlt M} (hy : y < seed (M := M) 3) :
    ∃ b : IterUlt M, b < seed (M := M) 1 ∧ kMap M b = b ∧
      y < kMap M (up M b) ∧ kMap M (up M b) < seed (M := M) 3 := by
  obtain ⟨b, hb, hlt⟩ := cofinal_up_pow_of_lt_seed M 2 hy
  have hkj : kMap M (up M b) = (up M)^[2] b := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    exact kMap_comp_up M b
  refine ⟨b, hb, kMap_fix_lt_seed_one M hb, hkj.symm ▸ hlt, ?_⟩
  rw [kMap_comp_up M b]
  have hup : StrictMono (up M) := shift_strictMono M _ succ_strict
  have h1 : up M b < up M (seed (M := M) 1) := hup hb
  have h2 : up M (up M b) < up M (up M (seed (M := M) 1)) := hup h1
  have e1 : up M (seed (M := M) 1) = seed (M := M) 2 := shift_seed M _ succ_strict 1
  have e2 : up M (seed (M := M) 2) = seed (M := M) 3 := shift_seed M _ succ_strict 2
  rwa [e1, e2] at h2

/-- **Unconditional order obstruction (localized assumptions):**
No strictly monotone `r : IterUlt M → IterUlt M` can satisfy `r (k b) = k (j b)` for `b < s₁`
together with `r (s₂) ≤ s₃`. -/
theorem no_strictMono_between_seed_application (M : NormalMeasure Ω) {r : IterUlt M → IterUlt M}
    (hr : StrictMono r)
    (hlow : ∀ b < seed (M := M) 1, r (kMap M b) = kMap M (up M b))
    (htop : r (seed (M := M) 2) ≤ seed (M := M) 3) : False := by
  have hy : r (seed (M := M) 1) < seed (M := M) 3 :=
    (hr (seed_strictMono M (show 1 < 2 by decide))).trans_le htop
  obtain ⟨b, hb, hkb, hlt, -⟩ := finite_obstruction_between_seeds M hy
  have hrb : r b = kMap M (up M b) :=
    calc r b = r (kMap M b) := by rw [hkb]
    _ = kMap M (up M b) := hlow b hb
  exact (hr hb).not_gt (hrb ▸ hlt)

/-- **Unconditional obstruction to `r ∘ k = k ∘ j` on `IterUlt M`:**
No strictly monotone map `r : IterUlt M → IterUlt M` satisfies `∀ x, r (k x) = k (j x)`. -/
theorem no_strictMono_rk_eq_kj (M : NormalMeasure Ω) {r : IterUlt M → IterUlt M}
    (hr : StrictMono r) (heq : ∀ x, r (kMap M x) = kMap M (up M x)) : False := by
  refine no_strictMono_between_seed_application M hr (fun b _ => heq b) ?_
  have h1 : kMap M (seed (M := M) 1) = seed (M := M) 2 := kMap_seed_succ M 0
  have h2 : up M (seed (M := M) 1) = seed (M := M) 2 := shift_seed M _ succ_strict 1
  have h3 : kMap M (seed (M := M) 2) = seed (M := M) 3 := kMap_seed_succ M 1
  rw [← h1, heq, h2, h3]

/-- **Corollary:** No `MoverI r κ` (for any `κ`, in particular `κ = seed M 0`) on `IterUlt M`
satisfies `r ∘ k = k ∘ j`. -/
theorem no_moverI_rk_eq_kj [WellFoundedLT Ω] (M : NormalMeasure Ω) {r : IterUlt M → IterUlt M}
    {κ : IterUlt M} (hr : MoverI r κ) (heq : ∀ x, r (kMap M x) = kMap M (up M x)) : False :=
  no_strictMono_rk_eq_kj M hr.mono heq

/-- **Generalized shift-application obstruction:**
For any strictly monotone index maps `φ, ψ : ℕ → ℕ` with `φ 0 = 0`, `1 < φ 1`, and
`φ (ψ 1) ≤ φ (ψ 0) + 1` (in particular, any `k` fixing index `0` and shifting `≥ 1` by `+d`,
`d ≥ 1`, and any `j = up^[a]`, `a ≥ 1`), no strictly monotone `r : IterUlt M → IterUlt M`
satisfies `r ∘ shift φ = shift φ ∘ shift ψ`. -/
theorem no_strictMono_general_shift_application (M : NormalMeasure Ω)
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hφ0 : φ 0 = 0) (hφ1 : 1 < φ 1) (hstep : φ (ψ 1) ≤ φ (ψ 0) + 1)
    {r : IterUlt M → IterUlt M} (hr : StrictMono r)
    (heq : ∀ x, r (shift M φ hφ x) = shift M φ hφ (shift M ψ hψ x)) : False := by
  have hy : r (seed (M := M) 1) < seed (M := M) (φ (ψ 0) + 1) := by
    have hlt1 : r (seed (M := M) 1) < r (seed (M := M) (φ 1)) := hr (seed_strictMono M hφ1)
    have htop : r (seed (M := M) (φ 1)) = seed (M := M) (φ (ψ 1)) := by
      rw [← shift_seed M φ hφ 1, heq, shift_seed M ψ hψ 1, shift_seed M φ hφ (ψ 1)]
    rw [htop] at hlt1
    exact hlt1.trans_le ((seed_strictMono M).monotone hstep)
  obtain ⟨b, hb, hlt⟩ := cofinal_shift_of_lt_seed M (hφ.comp hψ) hy
  have hkb : shift M φ hφ b = b :=
    shift_fix_lt_seed M φ hφ 1 (fun k hk => by
      have : k = 0 := by omega
      subst this; exact hφ0) hb
  have hrb : r b = shift M (φ ∘ ψ) (hφ.comp hψ) b :=
    calc r b = r (shift M φ hφ b) := by rw [hkb]
    _ = shift M φ hφ (shift M ψ hψ b) := heq b
    _ = shift M (φ ∘ ψ) (hφ.comp hψ) b := (shift_comp M φ ψ hφ hψ b).symm
  exact (hr hb).not_gt (hrb ▸ hlt)

end Obstruction

section LocalConcreteTest

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Composition of two `MoverI` maps with the same critical point `κ`. -/
theorem mover_comp {j₁ j₂ : Ω → Ω} {κ : Ω} (J₁ : MoverI j₁ κ) (J₂ : MoverI j₂ κ) :
    MoverI (j₁ ∘ j₂) κ := by
  classical
  refine ⟨J₁.mono.comp J₂.mono, fun a ha => by simp [J₂.fix a ha, J₁.fix a ha],
    J₁.moves.trans (J₁.mono J₂.moves), ?_⟩
  · -- Note: `κ < j₂ κ` and `κ < j₁ κ` gives `κ < j₁ (j₂ κ)` via `J₁.moves.trans (J₁.mono J₂.moves)`.
    -- Wait: let's prove `back` directly.
    intro c F low
    obtain ⟨h, hm, hi, hl, hf⟩ := J₁.back (j₂ c) F low
    have mem : ∀ x ∈ F, h x ∈ F.image h := fun x hx => Finset.mem_image_of_mem h hx
    obtain ⟨g, gm, gi, gl, gf⟩ := J₂.back c (F.image h) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact hl p hp)
    refine ⟨g ∘ h, fun p hp q hq e => gm _ (mem p hp) _ (mem q hq) (hm p hp q hq e),
      ?_, fun p hp => gl _ (mem p hp), ?_⟩
    · intro a ha
      have e := hi (j₂ a) ha
      change g (h (j₁ (j₂ a))) = a
      rw [e]
      exact gi a (e ▸ mem (j₁ (j₂ a)) ha)
    · intro ys m f sub
      rw [← List.map_map]
      refine gf _ _ (hf _ _ f sub) ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact mem x (sub x hx)

theorem mover_cube {j : Ω → Ω} {κ : Ω} (J : MoverI j κ) : MoverI (j ∘ j ∘ j) κ :=
  mover_comp J (mover_square J)

/-- **Local concrete test (Part 1, `ROADMAP.md` Active 1):**
With outer mover `j³ = up^[3]`, inner mover `j² = up^[2]`, `A = [s₀, s₂]`, and `c ≥ s₆`,
`double_complete` produces `Fact [s₀, s₂, s₃, s₅, c] 2`. -/
theorem concrete_test_double_complete (M : NormalMeasure Ω) {c : IterUlt M}
    (hc : seed (M := M) 6 ≤ c) :
    Fct [seed (M := M) 0, seed (M := M) 2, seed (M := M) 3, seed (M := M) 5, c] 2 := by
  have K1 := up_moverI M
  have K2 := mover_square K1
  have K3 := mover_cube K1
  have es (i : ℕ) : up M (seed (M := M) i) = seed (M := M) (i + 1) := shift_seed M _ succ_strict i
  have keep : ∀ xs l, Fct xs l → Fct (xs.map (up M ∘ up M ∘ up M)) l := by
    intro xs l f
    rw [← List.map_map, ← List.map_map]
    exact (fact_shift succ_strict _ _).mpr
      ((fact_shift succ_strict _ _).mpr ((fact_shift succ_strict _ _).mpr f))
  have hdc := double_complete K3 K2 keep (c := c) (by simpa only [Function.comp_apply, es] using hc)
    [seed (M := M) 0, seed (M := M) 2] rfl
    (by simp [seed_strictMono M (show 0 < 2 by decide)])
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simpa only [Function.comp_apply, es] using seed_strictMono M (show 0 < 3 by decide)
      · simpa only [Function.comp_apply, es] using seed_strictMono M (show 2 < 3 by decide))
    ⟨[], by simp only [Function.comp_apply, es]⟩
  simpa only [List.map_cons, List.map_nil, Function.comp_apply, es, List.cons_append,
    List.nil_append, List.length_cons, List.length_nil] using hdc

/-- **Local concrete test (Part 2):**
By `FactLogic.seeds_indiscernible`, there exists an intermediate point `y ∈ (s₂, s₃)` in
`IterUlt M` carrying the transported seed triple `Fact [s₂, y, s₃] 1`. -/
theorem exists_between_seed_triple (M : NormalMeasure Ω) :
    ∃ y : IterUlt M, seed (M := M) 2 < y ∧ y < seed (M := M) 3 ∧
      Fct [seed (M := M) 2, y, seed (M := M) 3] 1 := by
  let φ : Fm := Fm.ex (Fm.and (Fm.lt 1 0) (Fm.and (Fm.lt 0 2) (Fm.fact [1, 0, 2] 1)))
  let I : ℕ → ℕ := fun i => if i = 0 then 0 else i + 1
  let J : ℕ → ℕ := fun i => i + 2
  have hI : StrictMono I := by
    intro a b hab
    dsimp [I]
    split_ifs <;> omega
  have hJ : StrictMono J := fun a b hab => by dsimp [J]; omega
  have hsatI : Sat φ (fun i => seed (M := M) (I i)) := by
    refine ⟨seed (M := M) 1, ?_, ?_, ?_⟩
    · exact seed_strictMono M (show 0 < 1 by decide)
    · exact seed_strictMono M (show 1 < 2 by decide)
    · exact seed_fact (M := M) (L := [0, 1, 2]) (l := 1) (by decide) (by decide) (by decide)
  have hsatJ : Sat φ (fun i => seed (M := M) (J i)) :=
    (seeds_indiscernible (M := M) φ hI hJ).mp hsatI
  obtain ⟨y, h1, h2, h3⟩ := hsatJ
  exact ⟨y, h1, h2, h3⟩

/-- **Local concrete test (Part 3 — simultaneous triple and completion):**
The same intermediate point `y ∈ (s₂, s₃)` satisfies both `Fact [s₂, y, s₃] 1` and, for every
`c ≥ s₆`, the completion fact `Fact [s₀, s₂, y, s₃, s₅, (up M)^[3] y, c] 3` (whose completion
requests are answered by `(up M)^[3]`). -/
theorem exists_between_seed_triple_and_complete (M : NormalMeasure Ω) :
    ∃ y : IterUlt M, seed (M := M) 2 < y ∧ y < seed (M := M) 3 ∧
      Fct [seed (M := M) 2, y, seed (M := M) 3] 1 ∧
      ∀ c : IterUlt M, seed (M := M) 6 ≤ c →
        Fct [seed (M := M) 0, seed (M := M) 2, y,
             seed (M := M) 3, seed (M := M) 5, (up M)^[3] y, c] 3 := by
  obtain ⟨y, h2y, hy3, htrip⟩ := exists_between_seed_triple M
  refine ⟨y, h2y, hy3, htrip, fun c hc => ?_⟩
  have K3 := mover_cube (up_moverI M)
  have es (i : ℕ) : up M (seed (M := M) i) = seed (M := M) (i + 1) := shift_seed M _ succ_strict i
  have hcomp := complete K3 (c := c) (by simpa only [Function.comp_apply, es] using hc)
    [seed (M := M) 0, seed (M := M) 2, y] rfl
    (by
      have h02 : seed (M := M) 0 < seed (M := M) 2 := seed_strictMono M (show 0 < 2 by decide)
      simp [h02, h2y, h02.trans h2y])
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · simpa only [Function.comp_apply, es] using seed_strictMono M (show 0 < 3 by decide)
      · simpa only [Function.comp_apply, es] using seed_strictMono M (show 2 < 3 by decide)
      · simpa only [Function.comp_apply, es] using hy3)
    (by simp)
  simpa only [List.map_cons, List.map_nil, Function.comp_apply, es, List.cons_append,
    List.nil_append, List.length_cons, List.length_nil, Function.iterate_succ,
    Function.iterate_zero, id_eq] using hcomp

end LocalConcreteTest

section FiniteActionComparison

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction

/-- The generator `j`, its self-application `k = j · j`, and `r = k · j` in `LTerm`. -/
def jTerm : LTerm := LTerm.gen
def kTerm : LTerm := LTerm.dot LTerm.gen LTerm.gen
def rTerm : LTerm := LTerm.dot kTerm LTerm.gen

/-- In `A-R1176`'s finite critical action, `r ∘ k = k ∘ j` holds **exact and unconditionally**
at every clipping level `N` and every index `x`. -/
theorem finite_rk_eq_kj (N x : ℕ) :
    actN N rTerm (actN N kTerm x) = actN N kTerm (actN N jTerm x) :=
  actN_app N kTerm jTerm x

/-- In `A-R1176`'s finite critical action, whenever `kTerm` has critical level `1` (or any
`sigN N kTerm ≥ 1`) and `rTerm` is unsaturated at `1`, `actN N rTerm` strictly separates
`actN N rTerm 0 = actN N kTerm (actN N jTerm 0) < actN N rTerm 1 < actN N kTerm (actN N jTerm 1)`.
Unlike `IterUlt M`, the discrete finite action leaves a strict gap for `r(1)` between `r(0)`
and `r(k(1)) = k(j(1))`. -/
theorem finite_action_between_gap (N : ℕ)
    (hk1 : 1 < actN N kTerm 1)
    (hr1 : actN N rTerm 1 < N) :
    actN N rTerm (actN N kTerm 0) = actN N kTerm (actN N jTerm 0) ∧
    actN N rTerm 0 < actN N rTerm 1 ∧
    actN N rTerm 1 < actN N kTerm (actN N jTerm 1) := by
  have hr0 : actN N rTerm 0 < N := (actN_mono N rTerm (by decide : 0 ≤ 1)).trans_lt hr1
  have h01 : actN N rTerm 0 < actN N rTerm 1 := step_strict_before_cap hr0
  have h12 : actN N rTerm 1 < actN N rTerm (actN N kTerm 1) := actN_strict_active hk1 hr1
  rw [finite_rk_eq_kj N 1] at h12
  exact ⟨finite_rk_eq_kj N 0, h01, h12⟩

/-- At every level `N ≥ 1`, `jTerm` has critical level `0` and `kTerm` has critical level `≥ 1`,
so `actN N kTerm 0 = 0` and `actN N rTerm 0 = actN N kTerm (sigN N kTerm)`. -/
theorem finite_action_k_fix_zero {N : ℕ} (hN : 1 ≤ N) :
    sigN N jTerm = 0 ∧ 1 ≤ sigN N kTerm ∧ actN N kTerm 0 = 0 ∧
    actN N rTerm 0 = actN N kTerm (sigN N kTerm) := by
  have hgen : sigN N jTerm = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    have ee := (sigN_zero jTerm hN).2 hp
    change (1 : ℕ) = 2 at ee
    omega
  have hkpos : 1 ≤ sigN N kTerm := by
    have hmove : 0 < actN N jTerm 0 := by
      have hm := actN_moves (a := jTerm) (N := N) (by omega)
      rwa [hgen] at hm
    have heq : actN N jTerm 0 = sigN N kTerm := by
      have h := sigN_app N jTerm jTerm
      rw [hgen] at h
      exact h.symm
    omega
  have hk0 : actN N kTerm 0 = 0 := actN_fix (by omega)
  have hj0 : actN N jTerm 0 = sigN N kTerm := by
    have h := sigN_app N jTerm jTerm
    rw [hgen] at h
    exact h.symm
  have hr0 : actN N rTerm 0 = actN N kTerm (sigN N kTerm) := by
    calc actN N rTerm 0 = actN N rTerm (actN N kTerm 0) := by rw [hk0]
    _ = actN N kTerm (actN N jTerm 0) := finite_rk_eq_kj N 0
    _ = actN N kTerm (sigN N kTerm) := by rw [hj0]
  exact ⟨hgen, hkpos, hk0, hr0⟩

end FiniteActionComparison

end LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction

#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.cofinal_shift_of_lt_seed
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.cofinal_up_pow_of_lt_seed
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.finite_obstruction_between_seeds
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.no_strictMono_between_seed_application
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.no_strictMono_rk_eq_kj
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.no_moverI_rk_eq_kj
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.no_strictMono_general_shift_application
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.concrete_test_double_complete
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.exists_between_seed_triple
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.exists_between_seed_triple_and_complete
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.finite_rk_eq_kj
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.finite_action_between_gap
#print axioms LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction.finite_action_k_fix_zero
