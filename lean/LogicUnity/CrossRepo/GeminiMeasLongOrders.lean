import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat

/-!
# One measure: patterns with order, sums, and one moving map along longer index orders

Resolves the open `measure-long-orders` sub-item of Row 21 of `BLOCKED-OPUS56.md`:
how occurrence and minimal copies of one-mover patterns `JPat n` (`P.movs.length ≤ 1`)
behave along index orders longer than `ω` (`ω·k`, `ω·2`, `ω^2`, `ω^ω`, and any well-order
including a regular uncountable `θ`).

Main results (all unconditional, zero `sorry`, standard axioms only):
* `jcop_mono_ord`: for any `JPat n` (any number of movers), `α ≤ β` implies occurrence
  along `Iio α` transfers to `Iio β`.
* `sepPat`, `sepPat_one_mover`, `sepPat_occurs_succ`, `sepPat_occurs_mul_succ`,
  `sepPat_not_occurs_mul`: for every `k ≥ 1`, an explicit one-mover pattern of `3k + 1`
  points (1 and `3k` seeds) occurs along `Iio (ω * k + 1)` and `Iio (ω * (k + 1))`,
  and does NOT occur along `Iio (ω * k)`. Thus `ω ⊊ ω·2 ⊊ ω·3 ⊊ ... ⊊ ω^2` is strict.
* `one_mover_collapse_mul`, `one_mover_collapse_omega_sq`: every copy of a one-mover
  pattern along any well-order `I` collapses to a copy along `Iio (ω * r)` for some
  finite `r : ℕ`, and hence along `Iio (ω ^ 2)`.
* `one_mover_long_orders_equiv`: for any one-mover pattern, occurrence along `ω^2`,
  along `ω^ω`, along any uncountable cardinal `θ'`, and along some well-order `I`
  are all equivalent.
* `one_mover_lower_below_omega_sq`, `one_mover_minimal_below_omega_sq`: every copy of a
  one-mover pattern along any `Iio α` lies pointwise above a copy whose seeds all lie in
  an initial segment `Iio τ` with `τ < ω^2`; consequently every minimal copy along any
  `α ≥ ω^2` already comes from `Iio (ω^2)`.
-/

namespace LogicUnity.CrossRepo.GeminiMeasLongOrders
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasBoth

set_option autoImplicit false

universe u v w

/-! ### Part 1: Renaming and monotonicity of `JCop` across well-orders -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- Universe-polymorphic transfer of a `JCop` via term renaming along a `StrictMono` map
`f : I → J` when every mover extends to a `StrictMono` map on `J` commuting with `f`. -/
theorem jcop_transfer_names {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]
    {n : ℕ} {P : JPat n} {L : Fin n → Tm I}
    (hx : JCop r h P (fun a => pt r h (L a))) {f : I → J} (hf : StrictMono f)
    (hmov : ∀ l ∈ P.movs, ∃ (σI : I → I) (hσI : StrictMono σI)
      (σJ : J → J) (_ : StrictMono σJ),
      (∀ i, σJ (f i) = f (σI i)) ∧
      ∀ q ∈ l, (plus r h).ext hσI (pt r h (L q.1)) = pt r h (L q.2.1) ↔ q.2.2 = true) :
    JCop r h P (fun a => pt r h ((L a).map (ren f))) := by
  refine ⟨fun g hg => ?_, fun l hl => ?_⟩
  · have hA := alk_names r h hf L g.1 (by cases g.1 <;> trivial)
    exact hA.symm.trans (hx.1 g hg)
  · obtain ⟨σI, hσI, σJ, hσJ, hcomm, hspec⟩ := hmov l hl
    refine ⟨σJ, hσJ, fun q hq => ?_⟩
    change (plus r h).ext hσJ (pt r h ((L q.1).map (ren f))) =
        pt r h ((L q.2.1).map (ren f)) ↔ q.2.2 = true
    rw [ext_name, ren_comp, ren_congr (f := σJ ∘ f) (g := f ∘ σI) (fun _ _ i _ => hcomm i),
      ← ren_comp, ren_eq r h hf, ← ext_name]
    exact hspec q hq

/-- Transfer a `JCop` along a `StrictMono` map `f : I → J` (same universe) when every
mover extends to a `StrictMono` map on `J` commuting with `f`. -/
theorem jcop_transfer {I J : Type v} [LinearOrder I] [LinearOrder J]
    {n : ℕ} {P : JPat n} {x : Fin n → (plus r h).Iter I}
    (hx : JCop r h P x) {f : I → J} (hf : StrictMono f)
    (hmov : ∀ l ∈ P.movs, ∃ (σI : I → I) (hσI : StrictMono σI)
      (σJ : J → J) (_ : StrictMono σJ),
      (∀ i, σJ (f i) = f (σI i)) ∧
      ∀ q ∈ l, (plus r h).ext hσI (x q.1) = x q.2.1 ↔ q.2.2 = true) :
    JCop r h P ((plus r h).ext hf ∘ x) := by
  classical
  choose L hL using fun a => all_named r h (x a)
  have hx' : JCop r h P (fun a => pt r h (L a)) := by
    convert hx using 1; exact funext hL
  have hmov' : ∀ l ∈ P.movs, ∃ (σI : I → I) (hσI : StrictMono σI)
      (σJ : J → J) (hσJ : StrictMono σJ),
      (∀ i, σJ (f i) = f (σI i)) ∧
      ∀ q ∈ l, (plus r h).ext hσI (pt r h (L q.1)) = pt r h (L q.2.1) ↔ q.2.2 = true := by
    intro l hl
    obtain ⟨σI, hσI, σJ, hσJ, hcomm, hspec⟩ := hmov l hl
    refine ⟨σI, hσI, σJ, hσJ, hcomm, fun q hq => ?_⟩
    rw [hL, hL]; exact hspec q hq
  have hy := jcop_transfer_names r h hx' hf hmov'
  convert hy using 1
  funext a
  change (plus r h).ext hf (x a) = pt r h ((L a).map (ren f))
  rw [← hL a, ext_name]

/-- Inclusion `Iio α → Iio β` for `α ≤ β`. -/
def incIio {α β : Ordinal.{w}} (hαβ : α ≤ β) : Iio α → Iio β :=
  fun x => ⟨x.1, lt_of_lt_of_le x.2 hαβ⟩

theorem incIio_strictMono {α β : Ordinal.{w}} (hαβ : α ≤ β) : StrictMono (incIio hαβ) :=
  fun _ _ h => h

/-- Extend any `StrictMono` map on `Iio α` to `Iio β` by the identity on `[α, β)`. -/
noncomputable def extIio {α β : Ordinal.{w}} (hαβ : α ≤ β) (σ : Iio α → Iio α) : Iio β → Iio β :=
  fun x => if hx : x.1 < α then incIio hαβ (σ ⟨x.1, hx⟩) else x

theorem extIio_strictMono {α β : Ordinal.{w}} (hαβ : α ≤ β) {σ : Iio α → Iio α} (hσ : StrictMono σ) :
    StrictMono (extIio hαβ σ) := by
  intro x y hxy
  change (extIio hαβ σ x).1 < (extIio hαβ σ y).1
  unfold extIio
  split_ifs with hx hy hy
  · exact hσ (show (⟨x.1, hx⟩ : Iio α) < ⟨y.1, hy⟩ from hxy)
  · exact lt_of_lt_of_le (σ ⟨x.1, hx⟩).2 (not_lt.mp hy)
  · exact absurd (lt_trans (show x.1 < y.1 from hxy) hy) hx
  · exact hxy

theorem extIio_comm {α β : Ordinal.{w}} (hαβ : α ≤ β) (σ : Iio α → Iio α) (x : Iio α) :
    extIio hαβ σ (incIio hαβ x) = incIio hαβ (σ x) := by
  apply Subtype.ext
  unfold extIio incIio
  dsimp only
  split_ifs with hx
  · rfl
  · exact absurd x.2 hx

/-- **Monotonicity in the index ordinal**: for any `JPat n` (any number of movers),
occurrence along `Iio α` transfers to `Iio β` whenever `α ≤ β`. -/
theorem jcop_mono_ord {α β : Ordinal.{w}} (hαβ : α ≤ β) {n : ℕ} {P : JPat n}
    {x : Fin n → (plus r h).Iter (Iio α)} (hx : JCop r h P x) :
    JCop r h P ((plus r h).ext (incIio_strictMono hαβ) ∘ x) := by
  refine jcop_transfer r h hx (incIio_strictMono hαβ) fun l hl => ?_
  obtain ⟨σ, hσ, hspec⟩ := hx.2 l hl
  exact ⟨σ, hσ, extIio hαβ σ, extIio_strictMono hαβ hσ, extIio_comm hαβ σ, hspec⟩

end

/-! ### Part 2: Strict separation of `ω · k` and `ω · (k + 1)` for every `k ≥ 1` -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- The separating one-mover pattern `sepPat k` on `3k + 1` points:
point `0` is `1`, points `1 .. 3k` are strictly increasing closed points (hence seeds
`a_0 < b_0 < f_0 < ... < a_{k-1} < b_{k-1} < f_{k-1}`), and the single mover satisfies
`a_j ↦ b_j` and `f_j ↦ f_j` for all `j < k`. -/
def sepPat (k : ℕ) : JPat (3 * k + 1) where
  facts :=
    (.base (.one 0), true) ::
    ((List.finRange (3 * k)).map fun i => (.base (.closed i.succ), true)) ++
    ((List.finRange (3 * k)).map fun i => (.base (.lt i.castSucc i.succ), true))
  movs :=
    [((List.finRange k).flatMap fun j =>
      [(⟨3 * j.1 + 1, by omega⟩, ⟨3 * j.1 + 2, by omega⟩, true),
       (⟨3 * j.1 + 3, by omega⟩, ⟨3 * j.1 + 3, by omega⟩, true)])]

theorem sepPat_one_mover (k : ℕ) : (sepPat k).movs.length = 1 := rfl

/-- The ordinal map `σ(γ) = if γ % ω = 0 then γ else γ + 1`: fixes every multiple of `ω`
and shifts every non-multiple up by `1`. -/
noncomputable def blockShift (γ : Ordinal.{w}) : Ordinal.{w} :=
  if γ % ω = 0 then γ else γ + 1

theorem blockShift_lt_of_lt_mul_succ (k : ℕ) {γ : Ordinal.{w}} (hγ : γ < ω * (k : Ordinal.{w}) + 1) :
    blockShift γ < ω * (k : Ordinal.{w}) + 1 := by
  unfold blockShift
  split_ifs with hz
  · exact hγ
  · have hlt : γ < ω * (k : Ordinal.{w}) := by
      have hle : γ ≤ ω * (k : Ordinal.{w}) :=
        Order.lt_succ_iff.mp (by simpa [Order.succ_eq_add_one] using hγ)
      refine lt_of_le_of_ne hle fun heq => hz ?_
      rw [heq, Ordinal.mul_mod]
    have hlim : Order.IsSuccLimit (ω * (k : Ordinal.{w})) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hlt
      · exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0
          (by exact_mod_cast hk : (0 : Ordinal.{w}) < (k : Ordinal.{w}))
    have h1 : γ + 1 < ω * (k : Ordinal.{w}) := by
      simpa [Order.succ_eq_add_one] using hlim.succ_lt hlt
    exact h1.trans (lt_add_of_pos_right _ zero_lt_one)

theorem blockShift_strictMono : StrictMono (blockShift.{w}) := by
  intro α β hαβ
  unfold blockShift
  split_ifs with ha hb hb
  · exact hαβ
  · exact hαβ.trans (lt_add_of_pos_right _ zero_lt_one)
  · have hβ0 : β ≠ 0 := by rintro rfl; exact not_lt_bot hαβ
    have hdiv : β = ω * (β / ω) := by
      have := Ordinal.div_add_mod β ω
      rw [hb, add_zero] at this
      exact this.symm
    have hq0 : (0 : Ordinal.{w}) < β / ω := by
      refine pos_iff_ne_zero.mpr fun hq => ?_
      rw [hq, mul_zero] at hdiv
      exact hβ0 hdiv
    have hlim : Order.IsSuccLimit β := by
      rw [hdiv]
      exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hq0
    simpa [Order.succ_eq_add_one] using hlim.succ_lt hαβ
  · simpa [Order.succ_eq_add_one] using Order.succ_lt_succ hαβ

/-- Seed positions for `sepPat k` inside `Iio (ω * k + 1)`:
`3j ↦ ω*j + 1`, `3j+1 ↦ ω*j + 2`, `3j+2 ↦ ω*(j+1)`. -/
noncomputable def sepSeed (k : ℕ) (i : Fin (3 * k)) : Ordinal.{w} :=
  match i.1 % 3 with
  | 0 => ω * ((i.1 / 3 : ℕ) : Ordinal.{w}) + 1
  | 1 => ω * ((i.1 / 3 : ℕ) : Ordinal.{w}) + 2
  | _ => ω * (((i.1 / 3 + 1 : ℕ) : Ordinal.{w}))

theorem sepSeed_lt (k : ℕ) (i : Fin (3 * k)) : sepSeed.{w} k i < ω * (k : Ordinal.{w}) + 1 := by
  unfold sepSeed
  have hq : i.1 / 3 < k := by omega
  have hq1 : i.1 / 3 + 1 ≤ k := hq
  have hmul : ω * ((i.1 / 3 : ℕ) : Ordinal.{w}) + ω = ω * (((i.1 / 3 + 1 : ℕ) : Ordinal.{w})) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hle : ω * (((i.1 / 3 + 1 : ℕ) : Ordinal.{w})) ≤ ω * (k : Ordinal.{w}) :=
    mul_le_mul_right (Nat.cast_le.mpr hq1) ω
  split
  · have h1 : (1 : Ordinal.{w}) < ω := Ordinal.one_lt_omega0
    have h2 : ω * ((i.1 / 3 : ℕ) : Ordinal.{w}) + 1 < ω * (((i.1 / 3 + 1 : ℕ) : Ordinal.{w})) := by
      rw [← hmul]; exact (add_lt_add_iff_left _).mpr h1
    exact (h2.trans_le hle).trans (lt_add_of_pos_right _ zero_lt_one)
  · have h1 : (2 : Ordinal.{w}) < ω := by exact_mod_cast Ordinal.natCast_lt_omega0 2
    have h2 : ω * ((i.1 / 3 : ℕ) : Ordinal.{w}) + 2 < ω * (((i.1 / 3 + 1 : ℕ) : Ordinal.{w})) := by
      rw [← hmul]; exact (add_lt_add_iff_left _).mpr h1
    exact (h2.trans_le hle).trans (lt_add_of_pos_right _ zero_lt_one)
  · exact hle.trans_lt (lt_add_of_pos_right _ zero_lt_one)

theorem sepSeed_strictMono (k : ℕ) : StrictMono (sepSeed.{w} k) := by
  intro i j hij
  have hij' : i.1 < j.1 := hij
  unfold sepSeed
  have hmul (q : ℕ) : ω * (q : Ordinal.{w}) + ω = ω * (((q + 1 : ℕ) : Ordinal.{w})) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have h1w : (1 : Ordinal.{w}) < ω := Ordinal.one_lt_omega0
  have h2w : (2 : Ordinal.{w}) < ω := by exact_mod_cast Ordinal.natCast_lt_omega0 2
  have h12 : (1 : Ordinal.{w}) < 2 := by norm_num
  have h02 : (0 : Ordinal.{w}) < 2 := by norm_num
  by_cases hq : i.1 / 3 = j.1 / 3
  · rw [hq]
    have hm : i.1 % 3 < j.1 % 3 := by omega
    by_cases hi0 : i.1 % 3 = 0
    · by_cases hj1 : j.1 % 3 = 1
      · simp only [hi0, hj1]; exact (add_lt_add_iff_left _).mpr h12
      · have hj2 : j.1 % 3 = 2 := by omega
        simp only [hi0, hj2]; rw [← hmul]; exact (add_lt_add_iff_left _).mpr h1w
    · have hi1 : i.1 % 3 = 1 := by omega
      have hj2 : j.1 % 3 = 2 := by omega
      simp only [hi1, hj2]; rw [← hmul]; exact (add_lt_add_iff_left _).mpr h2w
  · have hqlt : i.1 / 3 + 1 ≤ j.1 / 3 := by omega
    have hle : ω * (((i.1 / 3 + 1 : ℕ) : Ordinal.{w})) ≤ ω * ((j.1 / 3 : ℕ) : Ordinal.{w}) :=
      mul_le_mul_right (Nat.cast_le.mpr hqlt) ω
    have hle' : ω * ((j.1 / 3 : ℕ) : Ordinal.{w}) < ω * (((j.1 / 3 + 1 : ℕ) : Ordinal.{w})) := by
      rw [← hmul]; exact lt_add_of_pos_right _ Ordinal.omega0_pos
    have hstep1 : ω * ((i.1 / 3 : ℕ) : Ordinal.{w}) + 1 < ω * (((i.1 / 3 + 1 : ℕ) : Ordinal.{w})) := by
      rw [← hmul]; exact (add_lt_add_iff_left _).mpr h1w
    have hstep2 : ω * ((i.1 / 3 : ℕ) : Ordinal.{w}) + 2 < ω * (((i.1 / 3 + 1 : ℕ) : Ordinal.{w})) := by
      rw [← hmul]; exact (add_lt_add_iff_left _).mpr h2w
    split <;> split
    · exact hstep1.trans (hle.trans_lt (lt_add_of_pos_right _ zero_lt_one))
    · exact hstep1.trans (hle.trans_lt (lt_add_of_pos_right _ h02))
    · exact hstep1.trans (hle.trans_lt hle')
    · exact hstep2.trans (hle.trans_lt (lt_add_of_pos_right _ zero_lt_one))
    · exact hstep2.trans (hle.trans_lt (lt_add_of_pos_right _ h02))
    · exact hstep2.trans (hle.trans_lt hle')
    · exact hle.trans_lt (lt_add_of_pos_right _ zero_lt_one)
    · exact hle.trans_lt (lt_add_of_pos_right _ h02)
    · exact hle.trans_lt hle'

/-- **Positive side of separation**: `sepPat k` occurs along `Iio (ω * k + 1)`. -/
theorem sepPat_occurs_succ (k : ℕ) :
    ∃ x : Fin (3 * k + 1) → (plus r h).Iter (Iio (ω * (k : Ordinal.{w}) + 1)),
      JCop r h (sepPat k) x := by
  let J := Iio (ω * (k : Ordinal.{w}) + 1)
  let s : Fin (3 * k) → J := fun i => ⟨sepSeed.{w} k i, sepSeed_lt k i⟩
  have hs : StrictMono s := fun i j hij => sepSeed_strictMono k hij
  let x : Fin (3 * k + 1) → (plus r h).Iter J :=
    Fin.cases (pt r h [(none, [])]) (fun i => pt r h [(some (s i), [])])
  have hx0 : x 0 = pt r h [(none, [])] := rfl
  have hxS (i : Fin (3 * k)) : x i.succ = pt r h [(some (s i), [])] := rfl
  have h1lt (i : J) : pt r h [(none, [])] < pt r h [(some i, [])] := by
    obtain ⟨g, hg⟩ := fine_nonempty r h (supp ([(none, [])] ++ [(some i, [])]))
    have o1 : ∀ t ∈ ([(none, [])] : Tm J), Over (supp ([(none, [])] ++ [(some i, [])])) t :=
      fun t ht => over_supp _ (List.mem_append_left _ ht)
    have o2 : ∀ t ∈ ([(some i, [])] : Tm J), Over (supp ([(none, [])] ++ [(some i, [])])) t :=
      fun t ht => over_supp _ (List.mem_append_right _ ht)
    rw [lt_at r h hg o1 o2]
    simp only [ev, term, MainMeasCalc.val, Ordinal.opow_zero, mul_one, add_zero]
    have hm : i ∈ supp ([(none, [])] ++ [(some i, [])]) :=
      o2 (some i, []) List.mem_cons_self i rfl
    exact Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit (hg.1 i hm).limit)
  refine ⟨x, fun f hf => ?_, fun l hl => ?_⟩
  · simp only [sepPat, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hf
    rcases hf with (rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact iff_of_true rfl rfl
    · exact iff_of_true (by dsimp only [fholds, holds]; rw [hxS]; exact closed_base r h (some (s i))) rfl
    · refine iff_of_true ?_ rfl
      change x i.castSucc < x i.succ
      by_cases hi0 : i.1 = 0
      · have h0 : i.castSucc = 0 := Fin.ext hi0
        rw [h0, hx0, hxS]
        exact h1lt (s i)
      · let j : Fin (3 * k) := ⟨i.1 - 1, by omega⟩
        have hj : i.castSucc = j.succ := Fin.ext (by simp [j]; omega)
        rw [hj, hxS, hxS]
        have hji : j < i := show j.1 < i.1 by simp [j]; omega
        have := (plus r h).seed_strict (hs hji)
        rwa [← pt_seed, ← pt_seed] at this
  · simp only [sepPat, List.mem_singleton] at hl
    subst hl
    let σ : J → J := fun γ => ⟨blockShift γ.1, blockShift_lt_of_lt_mul_succ k γ.2⟩
    have hσ : StrictMono σ := fun a b hab => blockShift_strictMono hab
    refine ⟨σ, hσ, fun q hq => ?_⟩
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨j, rfl | rfl⟩
    · refine iff_of_true ?_ rfl
      dsimp only
      have e1 : (⟨3 * j.1 + 1, by omega⟩ : Fin (3 * k + 1)) = (⟨3 * j.1, by omega⟩ : Fin (3 * k)).succ := rfl
      have e2 : (⟨3 * j.1 + 2, by omega⟩ : Fin (3 * k + 1)) = (⟨3 * j.1 + 1, by omega⟩ : Fin (3 * k)).succ := rfl
      rw [e1, e2, hxS, hxS, ext_name]
      congr 1; simp only [List.map_cons, List.map_nil, ren, Option.map_some]; congr 3
      apply Subtype.ext
      change blockShift (sepSeed.{w} k ⟨3 * j.1, by omega⟩) = sepSeed.{w} k ⟨3 * j.1 + 1, by omega⟩
      have h1 : (3 * j.1) % 3 = 0 := by omega
      have h2 : (3 * j.1) / 3 = j.1 := by omega
      have h3 : (3 * j.1 + 1) % 3 = 1 := by omega
      have h4 : (3 * j.1 + 1) / 3 = j.1 := by omega
      simp only [sepSeed, h1, h2, h3, h4, blockShift]
      have hmod : (ω * (j.1 : Ordinal.{w}) + 1) % ω = 1 := by
        rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt Ordinal.one_lt_omega0]
      rw [if_neg (by rw [hmod]; exact one_ne_zero), add_assoc, one_add_one_eq_two]
    · refine iff_of_true ?_ rfl
      dsimp only
      have e3 : (⟨3 * j.1 + 3, by omega⟩ : Fin (3 * k + 1)) = (⟨3 * j.1 + 2, by omega⟩ : Fin (3 * k)).succ := rfl
      rw [e3, hxS, ext_name]
      congr 1; simp only [List.map_cons, List.map_nil, ren, Option.map_some]; congr 3
      apply Subtype.ext
      change blockShift (sepSeed.{w} k ⟨3 * j.1 + 2, by omega⟩) = sepSeed.{w} k ⟨3 * j.1 + 2, by omega⟩
      have h1 : (3 * j.1 + 2) % 3 = 2 := by omega
      have h2 : (3 * j.1 + 2) / 3 = j.1 := by omega
      simp only [sepSeed, h1, h2, blockShift, Ordinal.mul_mod, ite_true]

/-- `sepPat k` also occurs along `Iio (ω * (k + 1))`. -/
theorem sepPat_occurs_mul_succ (k : ℕ) :
    ∃ x : Fin (3 * k + 1) → (plus r h).Iter (Iio (ω * ((k + 1 : ℕ) : Ordinal.{w}))),
      JCop r h (sepPat k) x := by
  obtain ⟨x, hx⟩ := sepPat_occurs_succ r h k
  have hle : ω * (k : Ordinal.{w}) + 1 ≤ ω * ((k + 1 : ℕ) : Ordinal.{w}) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact (add_le_add_iff_left _).mpr Ordinal.one_lt_omega0.le
  exact ⟨_, jcop_mono_ord r h hle hx⟩

/-- **Negative side of separation**: for every `k ≥ 1`, `sepPat k` does NOT occur along `Iio (ω * k)`. -/
theorem sepPat_not_occurs_mul (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∃ x : Fin (3 * k + 1) → (plus r h).Iter (Iio (ω * (k : Ordinal.{w}))),
      JCop r h (sepPat k) x := by
  rintro ⟨x, hF, hM⟩
  have hone : x 0 = pt r h [(none, [])] :=
    (hF (.base (.one 0), true) (by simp [sepPat])).mpr rfl
  have hcl (i : Fin (3 * k)) : Closed r h (x i.succ) :=
    (hF (.base (.closed i.succ), true) (by simp [sepPat])).mpr rfl
  have hlt (i : Fin (3 * k)) : x i.castSucc < x i.succ :=
    (hF (.base (.lt i.castSucc i.succ), true) (by simp [sepPat])).mpr rfl
  have hlt_all : StrictMono x := Fin.strictMono_iff_lt_succ.mpr hlt
  have hzero_le : pt r h ([] : Tm (Iio (ω * (k : Ordinal.{w})))) < pt r h [(none, [])] := by
    obtain ⟨g, hg⟩ := fine_nonempty r h (supp (([] : Tm (Iio (ω * (k : Ordinal.{w})))) ++ [(none, [])]))
    rw [lt_at r h hg (fun t ht => over_supp _ (List.mem_append_left _ ht))
      (fun t ht => over_supp _ (List.mem_append_right _ ht))]
    simp only [ev, term, MainMeasCalc.val, Ordinal.opow_zero, add_zero]
    exact zero_lt_one
  have hseed (i : Fin (3 * k)) : ∃ s : Iio (ω * (k : Ordinal.{w})), x i.succ = pt r h [(some s, [])] := by
    rcases closed_cases r h (hcl i) with h0 | ⟨o, ho⟩
    · have := hlt_all (Fin.succ_pos i)
      rw [hone, h0] at this
      exact absurd (lt_trans this hzero_le) (lt_irrefl _)
    · cases o with
      | none =>
        have := hlt_all (Fin.succ_pos i)
        rw [hone, ho] at this
        exact absurd this (lt_irrefl _)
      | some s => exact ⟨s, ho⟩
  choose s hs using hseed
  have hs_strict : StrictMono s := fun i j hij => by
    have h1 := hlt_all (Fin.succ_lt_succ_iff.mpr hij)
    rw [hs i, hs j, pt_seed, pt_seed] at h1
    exact (plus r h).seed_strict.lt_iff_lt.mp h1
  let movList : List (Fin (3 * k + 1) × Fin (3 * k + 1) × Bool) :=
    (List.finRange k).flatMap fun j =>
      [(⟨3 * j.1 + 1, by omega⟩, ⟨3 * j.1 + 2, by omega⟩, true),
       (⟨3 * j.1 + 3, by omega⟩, ⟨3 * j.1 + 3, by omega⟩, true)]
  obtain ⟨σ, hσ, hσ_spec⟩ := hM movList (List.mem_singleton_self _)
  have hmove (j : Fin k) :
      σ (s ⟨3 * j.1, by omega⟩) = s ⟨3 * j.1 + 1, by omega⟩ ∧
      σ (s ⟨3 * j.1 + 2, by omega⟩) = s ⟨3 * j.1 + 2, by omega⟩ := by
    have hm1 : ((⟨3 * j.1 + 1, by omega⟩ : Fin (3 * k + 1)), (⟨3 * j.1 + 2, by omega⟩ : Fin (3 * k + 1)), true) ∈ movList := by
      simp only [movList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨j, .inl rfl⟩
    have hm2 : ((⟨3 * j.1 + 3, by omega⟩ : Fin (3 * k + 1)), (⟨3 * j.1 + 3, by omega⟩ : Fin (3 * k + 1)), true) ∈ movList := by
      simp only [movList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨j, .inr rfl⟩
    have e1 := (hσ_spec _ hm1).mpr rfl
    have e2 := (hσ_spec _ hm2).mpr rfl
    dsimp only at e1 e2
    have hA : (⟨3 * j.1 + 1, by omega⟩ : Fin (3 * k + 1)) = (⟨3 * j.1, by omega⟩ : Fin (3 * k)).succ := rfl
    have hB : (⟨3 * j.1 + 2, by omega⟩ : Fin (3 * k + 1)) = (⟨3 * j.1 + 1, by omega⟩ : Fin (3 * k)).succ := rfl
    have hC : (⟨3 * j.1 + 3, by omega⟩ : Fin (3 * k + 1)) = (⟨3 * j.1 + 2, by omega⟩ : Fin (3 * k)).succ := rfl
    rw [hA, hB, hs, hs, pt_seed, pt_seed, (plus r h).ext_seed] at e1
    rw [hC, hs, pt_seed, (plus r h).ext_seed] at e2
    exact ⟨(plus r h).seed_strict.injective e1, (plus r h).seed_strict.injective e2⟩
  -- Induction on j < k: ω * (j + 1) ≤ (s (3*j + 2)).1
  have hbound : ∀ j (hj : j < k), ω * ((j + 1 : ℕ) : Ordinal.{w}) ≤ (s ⟨3 * j + 2, by omega⟩).1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have ⟨ha, hf⟩ := hmove ⟨0, hj⟩
      have ha' : σ (s ⟨0, by omega⟩) = s ⟨1, by omega⟩ := ha
      have hf' : σ (s ⟨2, by omega⟩) = s ⟨2, by omega⟩ := hf
      have hab : s ⟨0, by omega⟩ < s ⟨1, by omega⟩ := hs_strict (show (0 : ℕ) < 1 by omega)
      have hbf : s ⟨1, by omega⟩ < s ⟨2, by omega⟩ := hs_strict (show (1 : ℕ) < 2 by omega)
      have hiter : ∀ m : ℕ, (m : Ordinal.{w}) ≤ (σ^[m] (s ⟨0, by omega⟩)).1 ∧
          σ^[m] (s ⟨0, by omega⟩) < s ⟨2, by omega⟩ := by
        intro m
        induction m with
        | zero => exact ⟨bot_le, hab.trans hbf⟩
        | succ m ih =>
          have hstep : σ^[m] (s ⟨0, by omega⟩) < σ^[m + 1] (s ⟨0, by omega⟩) := by
            rw [Function.iterate_succ_apply]
            exact (hσ.iterate m) (by rw [ha']; exact hab)
          have hltf : σ^[m + 1] (s ⟨0, by omega⟩) < s ⟨2, by omega⟩ := by
            rw [Function.iterate_succ_apply', ← hf']
            exact hσ ih.2
          have hge : ((m + 1 : ℕ) : Ordinal.{w}) ≤ (σ^[m + 1] (s ⟨0, by omega⟩)).1 := by
            rw [Nat.cast_add, Nat.cast_one]
            exact Order.succ_le_iff.mpr (lt_of_le_of_lt ih.1 hstep)
          exact ⟨hge, hltf⟩
      rw [Nat.zero_add, Nat.cast_one, mul_one]
      refine Ordinal.omega0_le.mpr fun m => ?_
      exact ((hiter m).1.trans (hiter m).2.le)
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have ⟨ha, hf⟩ := hmove ⟨j + 1, hj⟩
      have ha' : σ (s ⟨3 * (j + 1), by omega⟩) = s ⟨3 * (j + 1) + 1, by omega⟩ := ha
      have hf' : σ (s ⟨3 * (j + 1) + 2, by omega⟩) = s ⟨3 * (j + 1) + 2, by omega⟩ := hf
      have hfa : s ⟨3 * j + 2, by omega⟩ < s ⟨3 * (j + 1), by omega⟩ := hs_strict (show 3 * j + 2 < 3 * (j + 1) by omega)
      have hab : s ⟨3 * (j + 1), by omega⟩ < s ⟨3 * (j + 1) + 1, by omega⟩ := hs_strict (show 3 * (j + 1) < 3 * (j + 1) + 1 by omega)
      have hbf : s ⟨3 * (j + 1) + 1, by omega⟩ < s ⟨3 * (j + 1) + 2, by omega⟩ := hs_strict (show 3 * (j + 1) + 1 < 3 * (j + 1) + 2 by omega)
      have hiter : ∀ m : ℕ, ω * ((j + 1 : ℕ) : Ordinal.{w}) + (m : Ordinal.{w}) < (σ^[m] (s ⟨3 * (j + 1), by omega⟩)).1 ∧
          σ^[m] (s ⟨3 * (j + 1), by omega⟩) < s ⟨3 * (j + 1) + 2, by omega⟩ := by
        intro m
        induction m with
        | zero =>
          simp only [Nat.cast_zero, add_zero, Function.iterate_zero_apply]
          exact ⟨lt_of_le_of_lt hprev hfa, hab.trans hbf⟩
        | succ m ihm =>
          have hstep : σ^[m] (s ⟨3 * (j + 1), by omega⟩) < σ^[m + 1] (s ⟨3 * (j + 1), by omega⟩) := by
            rw [Function.iterate_succ_apply]
            exact (hσ.iterate m) (by rw [ha']; exact hab)
          have hltf : σ^[m + 1] (s ⟨3 * (j + 1), by omega⟩) < s ⟨3 * (j + 1) + 2, by omega⟩ := by
            rw [Function.iterate_succ_apply', ← hf']
            exact hσ ihm.2
          have hgt : ω * ((j + 1 : ℕ) : Ordinal.{w}) + ((m + 1 : ℕ) : Ordinal.{w}) < (σ^[m + 1] (s ⟨3 * (j + 1), by omega⟩)).1 := by
            have hcast : ω * ((j + 1 : ℕ) : Ordinal.{w}) + ((m + 1 : ℕ) : Ordinal.{w}) =
                Order.succ (ω * ((j + 1 : ℕ) : Ordinal.{w}) + (m : Ordinal.{w})) := by
              simp only [Order.succ_eq_add_one, add_assoc, Nat.cast_add, Nat.cast_one]
            rw [hcast]
            exact lt_of_le_of_lt (Order.succ_le_iff.mpr ihm.1) hstep
          exact ⟨hgt, hltf⟩
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have : ∀ m : ℕ, ω * ((j + 1 : ℕ) : Ordinal.{w}) + (m : Ordinal.{w}) ≤ (s ⟨3 * (j + 1) + 2, by omega⟩).1 :=
        fun m => (hiter m).1.le.trans (hiter m).2.le
      have hsub : ω ≤ (s ⟨3 * (j + 1) + 2, by omega⟩).1 - ω * ((j + 1 : ℕ) : Ordinal.{w}) := by
        refine Ordinal.omega0_le.mpr fun m => ?_
        exact Ordinal.le_sub_of_add_le (this m)
      have hle0 : ω * ((j + 1 : ℕ) : Ordinal.{w}) ≤ (s ⟨3 * (j + 1) + 2, by omega⟩).1 := by
        have := this 0; simpa using this
      calc ω * ((j + 1 : ℕ) : Ordinal.{w}) + ω
          ≤ ω * ((j + 1 : ℕ) : Ordinal.{w}) + ((s ⟨3 * (j + 1) + 2, by omega⟩).1 - ω * ((j + 1 : ℕ) : Ordinal.{w})) :=
            (add_le_add_iff_left _).mpr hsub
        _ = (s ⟨3 * (j + 1) + 2, by omega⟩).1 := Ordinal.add_sub_cancel_of_le hle0
  have hfinal := hbound (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hfinal
  exact absurd (lt_of_le_of_lt hfinal (s ⟨3 * (k - 1) + 2, by omega⟩).2) (lt_irrefl _)

end

/-! ### Part 3: Unconditional collapse of one-mover patterns from any well-order to `ω^2` -/

section
variable {I : Type v} [LinearOrder I] [WellFoundedLT I]

/-- A strictly increasing map on a well-order never moves any element down. -/
theorem strictMono_id_le {σ : I → I} (hσ : StrictMono σ) (x : I) : x ≤ σ x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra h
    exact absurd (ih (σ x) (not_le.mp h)) (not_le.mpr (hσ (not_le.mp h)))

theorem strictMono_iter_mono {σ : I → I} (hσ : StrictMono σ) (x : I) :
    Monotone (fun k : ℕ => σ^[k] x) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [Function.iterate_succ_apply']
  exact strictMono_id_le hσ _

omit [WellFoundedLT I] in
theorem strictMono_iter_strict {σ : I → I} (hσ : StrictMono σ) {x : I} (hx : x < σ x) :
    StrictMono (fun k : ℕ => σ^[k] x) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [Function.iterate_succ_apply]
  exact (hσ.iterate k) hx

omit [LinearOrder I] [WellFoundedLT I] in
theorem strictMono_iter_eq {σ : I → I} {x : I} (hx : σ x = x) : ∀ k : ℕ, σ^[k] x = x
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', strictMono_iter_eq hx k, hx]

/-- Extract the natural number from an ordinal `< ω`. -/
noncomputable def ordToNat {γ : Ordinal.{w}} (hγ : γ < ω) : ℕ :=
  (Ordinal.lt_omega0.mp hγ).choose

theorem ordToNat_cast {γ : Ordinal.{w}} (hγ : γ < ω) : (ordToNat hγ : Ordinal.{w}) = γ :=
  (Ordinal.lt_omega0.mp hγ).choose_spec.symm

theorem ordToNat_natCast (n : ℕ) : ordToNat (Ordinal.natCast_lt_omega0.{w} n) = n :=
  Nat.cast_injective (ordToNat_cast (Ordinal.natCast_lt_omega0.{w} n))

/-- Given a finite seed set `F` and a strictly increasing `σ : I → I`, the forward
`σ`-closure of `F` embeds order-preservingly into `Iio (ω * (F.card + 1))` with a
compatible strictly increasing map `σ'`. -/
theorem forward_closure_embed (F : Finset I) {σ : I → I} (hσ : StrictMono σ) :
    ∃ (S : Set I) (_ : ∀ s ∈ F, s ∈ S) (hSσ : ∀ x ∈ S, σ x ∈ S)
      (emb : S → Iio (ω * ((F.card + 1 : ℕ) : Ordinal.{w})))
      (_ : StrictMono emb)
      (σ' : Iio (ω * ((F.card + 1 : ℕ) : Ordinal.{w})) → Iio (ω * ((F.card + 1 : ℕ) : Ordinal.{w})))
      (_ : StrictMono σ'),
      ∀ x : S, σ' (emb x) = emb ⟨σ x.1, hSσ x.1 x.2⟩ := by
  classical
  let S : Set I := {x : I | ∃ s ∈ F, ∃ k : ℕ, σ^[k] s = x}
  have hFS : ∀ s ∈ F, s ∈ S := fun s hs => ⟨s, hs, 0, rfl⟩
  have hSσ : ∀ x ∈ S, σ x ∈ S := by
    rintro x ⟨s, hs, k, rfl⟩
    exact ⟨s, hs, k + 1, Function.iterate_succ_apply' σ k s⟩
  -- For each x : I, belowSet x is the finset of s ∈ F whose entire forward orbit lies < x.
  let belowSet (x : I) : Finset I := F.filter (fun t => ∀ l : ℕ, σ^[l] t < x)
  have belowSet_mono {x y : I} (hxy : x ≤ y) : belowSet x ⊆ belowSet y := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, fun l => lt_of_lt_of_le (ht.2 l) hxy⟩
  have belowSet_sigma (x : I) : belowSet (σ x) = belowSet x := by
    refine Finset.Subset.antisymm ?_ (belowSet_mono (strictMono_id_le hσ x))
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, fun l => ?_⟩
    by_contra hle
    have h1 : σ x ≤ σ (σ^[l] t) := hσ.monotone (not_lt.mp hle)
    rw [← Function.iterate_succ_apply' σ l t] at h1
    exact absurd (lt_of_le_of_lt h1 (ht.2 (l + 1))) (lt_irrefl _)
  let blkIdx (x : I) : ℕ := (belowSet x).card
  have blkIdx_le (x : I) : blkIdx x ≤ F.card := Finset.card_filter_le _ _
  have blkIdx_mono {x y : I} (hxy : x ≤ y) : blkIdx x ≤ blkIdx y :=
    Finset.card_le_card (belowSet_mono hxy)
  have blkIdx_sigma (x : I) : blkIdx (σ x) = blkIdx x := congrArg Finset.card (belowSet_sigma x)
  -- Every initial segment of S within a single block is finite.
  have blk_init_finite (x : I) : Set.Finite {y : I | y ∈ S ∧ blkIdx y = blkIdx x ∧ y < x} := by
    let U : Finset I := F.filter (fun s => ¬ (∀ l : ℕ, σ^[l] s < x))
    have hbound (s : I) (hs : s ∈ U) : ∃ l0 : ℕ, x ≤ σ^[l0] s := by
      have h1 := (Finset.mem_filter.mp hs).2
      push Not at h1
      exact h1
    choose l0 hl0 using hbound
    let finSet : Finset I := U.biUnion fun s =>
      if hs : s ∈ U then (Finset.range (l0 s hs + 1)).image (fun k => σ^[k] s) else ∅
    refine Set.Finite.subset finSet.finite_toSet ?_
    rintro y ⟨⟨s, hsF, k, rfl⟩, hblk, hyx⟩
    have hsub : belowSet (σ^[k] s) ⊆ belowSet x := belowSet_mono hyx.le
    have heq : belowSet (σ^[k] s) = belowSet x := Finset.eq_of_subset_of_card_le hsub hblk.symm.le
    have hsU : s ∈ U := by
      refine Finset.mem_filter.mpr ⟨hsF, fun hall => ?_⟩
      have hs_mem : s ∈ belowSet x := Finset.mem_filter.mpr ⟨hsF, hall⟩
      rw [← heq] at hs_mem
      exact absurd ((Finset.mem_filter.mp hs_mem).2 k) (lt_irrefl _)
    simp only [Finset.mem_coe, finSet, Finset.mem_biUnion]
    refine ⟨s, hsU, ?_⟩
    rw [dif_pos hsU, Finset.mem_image]
    rcases (strictMono_id_le hσ s).eq_or_lt with hfix | hmov
    · refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
      exact (strictMono_iter_eq hfix.symm k).symm
    · have hklt : k < l0 s hsU := by
        by_contra hge
        have h1 : σ^[l0 s hsU] s ≤ σ^[k] s := strictMono_iter_mono hσ s (not_lt.mp hge)
        exact absurd (lt_of_le_of_lt ((hl0 s hsU).trans h1) hyx) (lt_irrefl _)
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hklt), rfl⟩
  let initFin (x : I) : Finset I := (blk_init_finite x).toFinset
  let posInBlk (x : S) : ℕ := (initFin x.1).card
  have mem_initFin {x y : I} : y ∈ initFin x ↔ y ∈ S ∧ blkIdx y = blkIdx x ∧ y < x := by
    simp [initFin]; tauto
  have posInBlk_strictMono {x y : S} (hb : blkIdx x.1 = blkIdx y.1) (hxy : x < y) :
      posInBlk x < posInBlk y := by
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
    · obtain ⟨hzS, hzb, hzx⟩ := mem_initFin.mp hz
      exact mem_initFin.mpr ⟨hzS, hzb.trans hb, lt_trans hzx hxy⟩
    · have hxmem : x.1 ∈ initFin y.1 := mem_initFin.mpr ⟨x.2, hb, hxy⟩
      have := mem_initFin.mp (hsub hxmem)
      exact lt_irrefl _ this.2.2
  have posInBlk_surj_below {x : S} {m : ℕ} (hm : m < posInBlk x) :
      ∃ y : S, blkIdx y.1 = blkIdx x.1 ∧ y < x ∧ posInBlk y = m := by
    let A := initFin x.1
    let g : {z // z ∈ A} → Fin (posInBlk x) := fun z =>
      ⟨posInBlk ⟨z.1, (mem_initFin.mp z.2).1⟩,
        posInBlk_strictMono (mem_initFin.mp z.2).2.1 (mem_initFin.mp z.2).2.2⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      have hpos : posInBlk ⟨a.1, (mem_initFin.mp a.2).1⟩ = posInBlk ⟨b.1, (mem_initFin.mp b.2).1⟩ :=
        congrArg Fin.val hab
      have hba : blkIdx a.1 = blkIdx b.1 :=
        (mem_initFin.mp a.2).2.1.trans (mem_initFin.mp b.2).2.1.symm
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · exact absurd hpos (ne_of_lt (posInBlk_strictMono hba hlt))
      · exact heq
      · exact absurd hpos (ne_of_gt (posInBlk_strictMono hba.symm hgt))
    have hcard : Fintype.card {z // z ∈ A} = Fintype.card (Fin (posInBlk x)) := by
      simp [A, posInBlk]
    have hg_surj : Function.Surjective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩ |>.2
    obtain ⟨⟨y, hyA⟩, hy⟩ := hg_surj ⟨m, hm⟩
    exact ⟨⟨y, (mem_initFin.mp hyA).1⟩, (mem_initFin.mp hyA).2.1, (mem_initFin.mp hyA).2.2,
      congrArg Fin.val hy⟩
  -- For each block index j, define the induced StrictlyMonotone map stepNat j : ℕ → ℕ.
  let B (j : ℕ) : Set S := {x : S | blkIdx x.1 = j}
  have inf_surj (j : ℕ) (hinf : (B j).Infinite) (m : ℕ) : ∃ x : S, blkIdx x.1 = j ∧ posInBlk x = m := by
    have hex : ∃ x : S, blkIdx x.1 = j ∧ m < posInBlk x := by
      by_contra hall
      push Not at hall
      let f : B j → Fin (m + 1) := fun x => ⟨posInBlk x.1, Nat.lt_succ_of_le (hall x.1 x.2)⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        have hpos : posInBlk a.1 = posInBlk b.1 := congrArg Fin.val hab
        have hba : blkIdx a.1.1 = blkIdx b.1.1 := a.2.trans b.2.symm
        rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · exact absurd hpos (ne_of_lt (posInBlk_strictMono hba hlt))
        · exact heq
        · exact absurd hpos (ne_of_gt (posInBlk_strictMono hba.symm hgt))
      exact hinf (Set.finite_coe_iff.mp (Finite.of_injective f hf_inj))
    obtain ⟨x, hxj, hxm⟩ := hex
    obtain ⟨y, hyx, -, hym⟩ := posInBlk_surj_below hxm
    exact ⟨y, hyx.trans hxj, hym⟩
  have fin_fixed (j : ℕ) (hfin : (B j).Finite) (x : S) (hx : blkIdx x.1 = j) : σ x.1 = x.1 := by
    by_contra hne
    have hlt : x.1 < σ x.1 := lt_of_le_of_ne (strictMono_id_le hσ x.1) (Ne.symm hne)
    have hiter_in : ∀ k : ℕ, σ^[k] x.1 ∈ S := by
      intro k
      induction k with
      | zero => exact x.2
      | succ k ih => rw [Function.iterate_succ_apply']; exact hSσ _ ih
    have hiter_blk : ∀ k : ℕ, blkIdx (σ^[k] x.1) = j := by
      intro k
      induction k with
      | zero => exact hx
      | succ k ih => rw [Function.iterate_succ_apply', blkIdx_sigma, ih]
    let g : ℕ → B j := fun k => ⟨⟨σ^[k] x.1, hiter_in k⟩, hiter_blk k⟩
    have hg_inj : Function.Injective g := fun a b hab =>
      (strictMono_iter_strict hσ hlt).injective (congrArg (fun z : B j => z.1.1) hab)
    haveI : Finite (B j) := hfin.to_subtype
    haveI : Finite ℕ := Finite.of_injective g hg_inj
    exact not_finite ℕ
  let σS (x : S) : S := ⟨σ x.1, hSσ x.1 x.2⟩
  let stepNat (j : ℕ) (m : ℕ) : ℕ :=
    if hinf : (B j).Infinite then posInBlk (σS (inf_surj j hinf m).choose) else m
  have stepNat_strictMono (j : ℕ) : StrictMono (stepNat j) := by
    intro m1 m2 hm
    unfold stepNat
    split_ifs with hinf
    · let x1 := (inf_surj j hinf m1).choose
      let x2 := (inf_surj j hinf m2).choose
      have h1 : blkIdx x1.1 = j ∧ posInBlk x1 = m1 := (inf_surj j hinf m1).choose_spec
      have h2 : blkIdx x2.1 = j ∧ posInBlk x2 = m2 := (inf_surj j hinf m2).choose_spec
      have hx12 : x1 < x2 := by
        rcases lt_trichotomy x1 x2 with hlt | heq | hgt
        · exact hlt
        · rw [heq] at h1; omega
        · have := posInBlk_strictMono (h2.1.trans h1.1.symm) hgt; omega
      have hblk : blkIdx (σS x1).1 = blkIdx (σS x2).1 := by
        change blkIdx (σ x1.1) = blkIdx (σ x2.1)
        rw [blkIdx_sigma, blkIdx_sigma, h1.1, h2.1]
      exact posInBlk_strictMono hblk (hσ hx12)
    · exact hm
  have stepNat_comm (x : S) : stepNat (blkIdx x.1) (posInBlk x) = posInBlk (σS x) := by
    unfold stepNat
    split_ifs with hinf
    · let y := (inf_surj (blkIdx x.1) hinf (posInBlk x)).choose
      have hy : blkIdx y.1 = blkIdx x.1 ∧ posInBlk y = posInBlk x :=
        (inf_surj (blkIdx x.1) hinf (posInBlk x)).choose_spec
      have hyx : y = x := by
        rcases lt_trichotomy y x with hlt | heq | hgt
        · exact absurd hy.2 (ne_of_lt (posInBlk_strictMono hy.1 hlt))
        · exact heq
        · exact absurd hy.2 (ne_of_gt (posInBlk_strictMono hy.1.symm hgt))
      change posInBlk (σS y) = posInBlk (σS x)
      rw [hyx]
    · have hfix : σ x.1 = x.1 := fin_fixed (blkIdx x.1) (Set.not_infinite.mp hinf) x rfl
      have hσx : σS x = x := Subtype.ext hfix
      rw [hσx]
  -- Embed S into Iio (ω * (F.card + 1)).
  let cap : Ordinal.{w} := ω * ((F.card + 1 : ℕ) : Ordinal.{w})
  have emb_lt (x : S) : ω * (blkIdx x.1 : Ordinal.{w}) + (posInBlk x : Ordinal.{w}) < cap := by
    have hq : blkIdx x.1 + 1 ≤ F.card + 1 := Nat.add_le_add_right (blkIdx_le x.1) 1
    have h1 : ω * (blkIdx x.1 : Ordinal.{w}) + (posInBlk x : Ordinal.{w}) <
        ω * (blkIdx x.1 : Ordinal.{w}) + ω :=
      (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)
    have h2 : ω * (blkIdx x.1 : Ordinal.{w}) + ω = ω * ((blkIdx x.1 + 1 : ℕ) : Ordinal.{w}) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have h3 : ω * ((blkIdx x.1 + 1 : ℕ) : Ordinal.{w}) ≤ cap :=
      mul_le_mul_right (Nat.cast_le.mpr hq) ω
    exact (h2 ▸ h1).trans_le h3
  let emb : S → Iio cap := fun x =>
    ⟨ω * (blkIdx x.1 : Ordinal.{w}) + (posInBlk x : Ordinal.{w}), emb_lt x⟩
  have hemb : StrictMono emb := by
    intro x y hxy
    change ω * (blkIdx x.1 : Ordinal.{w}) + (posInBlk x : Ordinal.{w}) <
      ω * (blkIdx y.1 : Ordinal.{w}) + (posInBlk y : Ordinal.{w})
    rcases (blkIdx_mono hxy.le).eq_or_lt with heq | hlt
    · rw [heq]
      exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (posInBlk_strictMono heq hxy))
    · have h1 : ω * (blkIdx x.1 : Ordinal.{w}) + (posInBlk x : Ordinal.{w}) <
          ω * ((blkIdx x.1 + 1 : ℕ) : Ordinal.{w}) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)
      have h2 : ω * ((blkIdx x.1 + 1 : ℕ) : Ordinal.{w}) ≤ ω * (blkIdx y.1 : Ordinal.{w}) :=
        mul_le_mul_right (Nat.cast_le.mpr hlt) ω
      exact (h1.trans_le h2).trans_le le_self_add
  -- Define σ' on Iio cap by acting via stepNat q on each ω-block q < F.card + 1.
  have div_lt_cap {γ : Ordinal.{w}} (hγ : γ < cap) : γ / ω < ((F.card + 1 : ℕ) : Ordinal.{w}) :=
    (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hγ
  have div_lt_omega {γ : Ordinal.{w}} (hγ : γ < cap) : γ / ω < ω :=
    (div_lt_cap hγ).trans (Ordinal.natCast_lt_omega0 _)
  have mod_lt_omega (γ : Ordinal.{w}) : γ % ω < ω := Ordinal.mod_lt γ Ordinal.omega0_ne_zero
  let qNat (γ : Iio cap) : ℕ := ordToNat (div_lt_omega γ.2)
  let rNat (γ : Iio cap) : ℕ := ordToNat (mod_lt_omega γ.1)
  have qNat_cast (γ : Iio cap) : (qNat γ : Ordinal.{w}) = γ.1 / ω := ordToNat_cast _
  have rNat_cast (γ : Iio cap) : (rNat γ : Ordinal.{w}) = γ.1 % ω := ordToNat_cast _
  have qNat_lt (γ : Iio cap) : qNat γ < F.card + 1 := by
    have h1 := div_lt_cap γ.2
    rw [← qNat_cast γ] at h1
    exact Nat.cast_lt.mp h1
  have σ'_lt (γ : Iio cap) :
      ω * (qNat γ : Ordinal.{w}) + (stepNat (qNat γ) (rNat γ) : Ordinal.{w}) < cap := by
    have hq : qNat γ + 1 ≤ F.card + 1 := qNat_lt γ
    have h1 : ω * (qNat γ : Ordinal.{w}) + (stepNat (qNat γ) (rNat γ) : Ordinal.{w}) <
        ω * ((qNat γ + 1 : ℕ) : Ordinal.{w}) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)
    exact h1.trans_le (mul_le_mul_right (Nat.cast_le.mpr hq) ω)
  let σ' : Iio cap → Iio cap := fun γ =>
    ⟨ω * (qNat γ : Ordinal.{w}) + (stepNat (qNat γ) (rNat γ) : Ordinal.{w}), σ'_lt γ⟩
  have hσ' : StrictMono σ' := by
    intro a b hab
    change ω * (qNat a : Ordinal.{w}) + (stepNat (qNat a) (rNat a) : Ordinal.{w}) <
      ω * (qNat b : Ordinal.{w}) + (stepNat (qNat b) (rNat b) : Ordinal.{w})
    have hdiv_le : qNat a ≤ qNat b := by
      by_contra hgt
      have hlt : qNat b + 1 ≤ qNat a := by omega
      have hb1 : b.1 < ω * ((qNat b + 1 : ℕ) : Ordinal.{w}) := by
        rw [← Ordinal.div_add_mod b.1 ω, ← qNat_cast b, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact (add_lt_add_iff_left _).mpr (mod_lt_omega b.1)
      have hba : ω * ((qNat b + 1 : ℕ) : Ordinal.{w}) ≤ a.1 := by
        calc ω * ((qNat b + 1 : ℕ) : Ordinal.{w}) ≤ ω * (qNat a : Ordinal.{w}) :=
              mul_le_mul_right (Nat.cast_le.mpr hlt) ω
          _ = ω * (a.1 / ω) := by rw [qNat_cast]
          _ ≤ ω * (a.1 / ω) + a.1 % ω := le_self_add
          _ = a.1 := Ordinal.div_add_mod a.1 ω
      exact absurd (lt_of_lt_of_le (lt_trans (show a.1 < b.1 from hab) hb1) hba) (lt_irrefl _)
    rcases hdiv_le.eq_or_lt with heq | hlt
    · rw [heq]
      have hdiv_eq : a.1 / ω = b.1 / ω := by rw [← qNat_cast a, ← qNat_cast b, heq]
      have hmod_lt : rNat a < rNat b := by
        rw [← Nat.cast_lt (α := Ordinal.{w}), rNat_cast, rNat_cast]
        have h1 := Ordinal.div_add_mod a.1 ω
        have h2 := Ordinal.div_add_mod b.1 ω
        have hab' : a.1 < b.1 := hab
        rw [← h1, ← h2, hdiv_eq] at hab'
        exact (add_lt_add_iff_left _).mp hab'
      exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (stepNat_strictMono _ hmod_lt))
    · have h1 : ω * (qNat a : Ordinal.{w}) + (stepNat (qNat a) (rNat a) : Ordinal.{w}) <
          ω * ((qNat a + 1 : ℕ) : Ordinal.{w}) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)
      have h2 : ω * ((qNat a + 1 : ℕ) : Ordinal.{w}) ≤ ω * (qNat b : Ordinal.{w}) :=
        mul_le_mul_right (Nat.cast_le.mpr hlt) ω
      exact (h1.trans_le h2).trans_le le_self_add
  have hcomm : ∀ x : S, σ' (emb x) = emb (σS x) := by
    intro x
    apply Subtype.ext
    change ω * (qNat (emb x) : Ordinal.{w}) + (stepNat (qNat (emb x)) (rNat (emb x)) : Ordinal.{w}) =
      ω * (blkIdx (σ x.1) : Ordinal.{w}) + (posInBlk (σS x) : Ordinal.{w})
    have hdiv : (emb x).1 / ω = (blkIdx x.1 : Ordinal.{w}) := by
      change (ω * (blkIdx x.1 : Ordinal.{w}) + (posInBlk x : Ordinal.{w})) / ω = _
      rw [Ordinal.mul_add_div _ Ordinal.omega0_ne_zero, Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 _), add_zero]
    have hmod : (emb x).1 % ω = (posInBlk x : Ordinal.{w}) := by
      change (ω * (blkIdx x.1 : Ordinal.{w}) + (posInBlk x : Ordinal.{w})) % ω = _
      rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 _)]
    have hq : qNat (emb x) = blkIdx x.1 := Nat.cast_injective ((qNat_cast (emb x)).trans hdiv)
    have hr : rNat (emb x) = posInBlk x := Nat.cast_injective ((rNat_cast (emb x)).trans hmod)
    rw [hq, hr, blkIdx_sigma, stepNat_comm]
  exact ⟨S, hFS, hSσ, emb, hemb, σ', hσ', hcomm⟩

end

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **Collapse to a finite multiple of `ω`**: every copy of a one-mover pattern `P`
(`P.movs.length ≤ 1`) along ANY well-order `I` collapses to a copy along `Iio (ω * m)`
for some finite `m ≥ 1`. -/
theorem one_mover_collapse_mul {I : Type v} [LinearOrder I] [WellFoundedLT I]
    {n : ℕ} {P : JPat n} (h1 : P.movs.length ≤ 1)
    {x : Fin n → (plus r h).Iter I} (hx : JCop r h P x) :
    ∃ (m : ℕ) (y : Fin n → (plus r h).Iter (Iio (ω * ((m + 1 : ℕ) : Ordinal.{w})))),
      JCop r h P y := by
  classical
  choose L hL using fun a => all_named r h (x a)
  let F : Finset I := Finset.univ.biUnion fun a => supp (L a)
  have hF {a : Fin n} {t : Nm I} (ht : t ∈ L a) {i : I} (hi : t.1 = some i) : i ∈ F :=
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, over_supp _ ht i hi⟩
  -- Pick the single mover σ (or id if P.movs = []).
  have hσ_ex : ∃ (σ : I → I) (hσ : StrictMono σ),
      ∀ l ∈ P.movs, ∀ q ∈ l, (plus r h).ext hσ (x q.1) = x q.2.1 ↔ q.2.2 = true := by
    cases hmov : P.movs with
    | nil => exact ⟨id, strictMono_id, fun l hl => absurd hl List.not_mem_nil⟩
    | cons l rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by rw [hmov] at h1; simpa using h1)
      subst hrest
      obtain ⟨σ, hσ, hspec⟩ := hx.2 l (by rw [hmov]; exact List.mem_cons_self)
      refine ⟨σ, hσ, fun l' hl' => ?_⟩
      rw [List.mem_singleton] at hl'
      subst hl'
      exact hspec
  obtain ⟨σ, hσ, hσ_spec⟩ := hσ_ex
  obtain ⟨S, hFS, hSσ, emb, hemb, σ', hσ', hcomm⟩ := forward_closure_embed.{v, w} F hσ
  -- Lift each term L a : Tm I to a term L' a : Tm S.
  let liftNm (t : Nm I) : Nm S :=
    match t.1 with
    | none => (none, t.2)
    | some i => if hi : i ∈ S then (some ⟨i, hi⟩, t.2) else (none, t.2)
  let L' (a : Fin n) : Tm S := (L a).map liftNm
  have hL'_back (a : Fin n) : (L' a).map (ren (Subtype.val : S → I)) = L a := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (L a)]
    refine List.map_congr_left fun t ht => ?_
    rcases t with ⟨_ | i, e⟩
    · rfl
    · have hi : i ∈ S := hFS i (hF ht rfl)
      simp [liftNm, hi, ren]
  let σS : S → S := fun s => ⟨σ s.1, hSσ s.1 s.2⟩
  have hσS : StrictMono σS := fun a b hab => hσ hab
  have hval_strict : StrictMono (Subtype.val : S → I) := fun _ _ h => h
  have hxS : JCop r h P (fun a => pt r h (L' a)) := by
    refine ⟨fun f hf => ?_, fun l hl => ?_⟩
    · have hA := alk_names r h hval_strict L' f.1 (by cases f.1 <;> trivial)
      have heq : (fun a => pt r h ((L' a).map (ren (Subtype.val : S → I)))) = x :=
        funext fun a => by rw [hL'_back, hL]
      rw [heq] at hA
      exact hA.trans (hx.1 f hf)
    · refine ⟨σS, hσS, fun q hq => ?_⟩
      change (plus r h).ext hσS (pt r h (L' q.1)) = pt r h (L' q.2.1) ↔ q.2.2 = true
      rw [ext_name, ← ren_eq r h hval_strict, ren_comp,
        ren_congr (f := Subtype.val ∘ σS) (g := σ ∘ Subtype.val) (fun _ _ _ _ => rfl), ← ren_comp,
        hL'_back, hL'_back, ← ext_name, hL, hL]
      exact hσ_spec l hl q hq
  -- Push L' along emb : S → Iio (ω * (F.card + 1)) across universes.
  have hy : JCop r h P (fun a => pt r h ((L' a).map (ren emb))) := by
    refine jcop_transfer_names r h hxS hemb fun l hl => ?_
    refine ⟨σS, hσS, σ', hσ', hcomm, fun q hq => ?_⟩
    rw [ext_name, ← ren_eq r h hval_strict, ren_comp,
      ren_congr (f := Subtype.val ∘ σS) (g := σ ∘ Subtype.val) (fun _ _ _ _ => rfl), ← ren_comp,
      hL'_back, hL'_back, ← ext_name, hL, hL]
    exact hσ_spec l hl q hq
  exact ⟨F.card, _, hy⟩

/-- **Collapse to `ω^2`**: every copy of a one-mover pattern `P` along ANY well-order `I`
collapses to a copy along `Iio (ω^2)`. -/
theorem one_mover_collapse_omega_sq {I : Type v} [LinearOrder I] [WellFoundedLT I]
    {n : ℕ} {P : JPat n} (h1 : P.movs.length ≤ 1)
    {x : Fin n → (plus r h).Iter I} (hx : JCop r h P x) :
    ∃ y : Fin n → (plus r h).Iter (Iio (ω ^ (2 : Ordinal.{w}))), JCop r h P y := by
  obtain ⟨m, y, hy⟩ := one_mover_collapse_mul.{u, v, w} r h h1 hx
  have hle : ω * ((m + 1 : ℕ) : Ordinal.{w}) ≤ ω ^ (2 : Ordinal.{w}) := by
    rw [show (2 : Ordinal.{w}) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
    exact mul_le_mul_right (Ordinal.natCast_lt_omega0 (m + 1)).le ω
  exact ⟨_, jcop_mono_ord r h hle hy⟩

/-- **Four-way equivalence of longer index orders for one-mover patterns**:
for any `P : JPat n` with `P.movs.length ≤ 1` and any uncountable cardinal `θ'` (`ℵ₀ < θ'`),
occurrence along `ω^2`, along `ω^ω`, along `θ'.ord`, and along some well-order `I`
are all equivalent. -/
theorem one_mover_long_orders_equiv {n : ℕ} {P : JPat n} (h1 : P.movs.length ≤ 1)
    {θ' : Cardinal.{w}} (hθ' : ℵ₀ < θ') :
    ((∃ x : Fin n → (plus r h).Iter (Iio (ω ^ (2 : Ordinal.{w}))), JCop r h P x) ↔
     (∃ x : Fin n → (plus r h).Iter (Iio (ω ^ (ω : Ordinal.{w}))), JCop r h P x)) ∧
    ((∃ x : Fin n → (plus r h).Iter (Iio (ω ^ (ω : Ordinal.{w}))), JCop r h P x) ↔
     (∃ x : Fin n → (plus r h).Iter (Iio θ'.ord), JCop r h P x)) ∧
    ((∃ x : Fin n → (plus r h).Iter (Iio θ'.ord), JCop r h P x) ↔
     (∃ (I : Type (w + 1)) (_ : LinearOrder I) (_ : WellFoundedLT I) (x : Fin n → (plus r h).Iter I), JCop r h P x)) := by
  have h2w : ω ^ (2 : Ordinal.{w}) ≤ ω ^ (ω : Ordinal.{w}) :=
    Ordinal.opow_le_opow_right Ordinal.omega0_pos (by exact_mod_cast (Ordinal.natCast_lt_omega0 2).le)
  have hwθ : ω ^ (ω : Ordinal.{w}) ≤ θ'.ord := by
    have hcard : ∀ m : ℕ, (ω ^ (m : Ordinal.{w})).card ≤ ℵ₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one, Ordinal.card_mul,
          Ordinal.card_omega0]
        calc (ω ^ (m : Ordinal.{w})).card * ℵ₀ ≤ ℵ₀ * ℵ₀ := mul_le_mul_left ih ℵ₀
          _ = ℵ₀ := Cardinal.aleph0_mul_aleph0
    rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).apply_of_isSuccLimit Ordinal.isSuccLimit_omega0]
    refine ciSup_le' fun ⟨d, hd⟩ => ?_
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hd
    exact (Cardinal.lt_ord.mpr (lt_of_le_of_lt (hcard k) hθ')).le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx⟩; exact ⟨_, jcop_mono_ord r h h2w hx⟩
  · rintro ⟨x, hx⟩; exact one_mover_collapse_omega_sq r h h1 hx
  · rintro ⟨x, hx⟩; exact ⟨_, jcop_mono_ord r h hwθ hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := one_mover_collapse_omega_sq r h h1 hx
    exact ⟨_, jcop_mono_ord r h h2w hy⟩
  · rintro ⟨x, hx⟩; exact ⟨Iio θ'.ord, inferInstance, inferInstance, x, hx⟩
  · rintro ⟨I, _, _, x, hx⟩
    obtain ⟨y, hy⟩ := one_mover_collapse_omega_sq r h h1 hx
    exact ⟨_, jcop_mono_ord r h (h2w.trans hwθ) hy⟩

end

/-! ### Part 4: Pointwise lowering and minimal copies below `ω^2` -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- Collapsing a subset `S ⊆ Iio α` to its true ordinal order type `τ ≤ α` inside `Ordinal.{w}`
without bumping universes, via well-founded recursion. -/
noncomputable def ordCollapse {α : Ordinal.{w}} (S : Set (Iio α)) : S → Ordinal.{w} :=
  WellFoundedLT.fix fun s rec => ⨆ t : {t : S // t < s}, Order.succ (rec t.1 t.2)

theorem ordCollapse_eq {α : Ordinal.{w}} (S : Set (Iio α)) (s : S) :
    ordCollapse S s = ⨆ t : {t : S // t < s}, Order.succ (ordCollapse S t.1) :=
  WellFoundedLT.fix_eq _ s

theorem ordCollapse_le_val {α : Ordinal.{w}} (S : Set (Iio α)) (s : S) :
    ordCollapse S s ≤ s.1.1 := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    rw [ordCollapse_eq]
    exact ciSup_le' fun t => Order.succ_le_of_lt ((ih t.1 t.2).trans_lt t.2)

theorem ordCollapse_le_of_strictMono {α β : Ordinal.{w}} {S : Set (Iio α)}
    {emb : S → Iio β} (hemb : StrictMono emb) (s : S) :
    ordCollapse S s ≤ (emb s).1 := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    rw [ordCollapse_eq]
    exact ciSup_le' fun t => Order.succ_le_of_lt ((ih t.1 t.2).trans_lt (hemb t.2))

theorem ordCollapse_strictMono {α : Ordinal.{w}} (S : Set (Iio α)) :
    StrictMono (ordCollapse S) := by
  intro t s hts
  rw [ordCollapse_eq S s]
  have hbdd : BddAbove (Set.range fun u : {u : S // u < s} => Order.succ (ordCollapse S u.1)) :=
    ⟨s.1.1, by rintro _ ⟨u, rfl⟩; exact Order.succ_le_of_lt ((ordCollapse_le_val S u.1).trans_lt u.2)⟩
  exact (Order.lt_succ (ordCollapse S t)).trans_le (le_ciSup hbdd ⟨t, hts⟩)

theorem ordCollapse_surj_below {α : Ordinal.{w}} (S : Set (Iio α)) {γ : Ordinal.{w}}
    (hγ : ∃ s : S, γ ≤ ordCollapse S s) : ∃ s : S, ordCollapse S s = γ := by
  classical
  let s : S := WellFounded.min wellFounded_lt {s : S | γ ≤ ordCollapse S s} hγ
  have hs_ge : γ ≤ ordCollapse S s := WellFounded.min_mem wellFounded_lt _ hγ
  have hs_le : ordCollapse S s ≤ γ := by
    rw [ordCollapse_eq]
    refine ciSup_le' fun t => Order.succ_le_of_lt ?_
    by_contra hge
    exact WellFounded.not_lt_min wellFounded_lt {s : S | γ ≤ ordCollapse S s} (not_lt.mp hge) t.2
  exact ⟨s, le_antisymm hs_le hs_ge⟩

/-- **Pointwise lowering below `ω^2`**: every copy `x` of a one-mover pattern `P` along
any `Iio α` lies pointwise above a copy `y ≤ x` along `Iio α` that already comes from
`Iio τ` for some `τ ≤ α` with `τ < ω^2`. -/
theorem one_mover_lower_below_omega_sq {α : Ordinal.{w}} {n : ℕ} {P : JPat n}
    (h1 : P.movs.length ≤ 1) {x : Fin n → (plus r h).Iter (Iio α)} (hx : JCop r h P x) :
    ∃ (τ : Ordinal.{w}) (hτα : τ ≤ α) (_ : τ < ω ^ (2 : Ordinal.{w}))
      (z : Fin n → (plus r h).Iter (Iio τ)),
      JCop r h P z ∧
      ∀ a : Fin n, (plus r h).ext (incIio_strictMono hτα) (z a) ≤ x a := by
  classical
  choose L hL using fun a => all_named r h (x a)
  let F : Finset (Iio α) := Finset.univ.biUnion fun a => supp (L a)
  have hF {a : Fin n} {t : Nm (Iio α)} (ht : t ∈ L a) {i : Iio α} (hi : t.1 = some i) : i ∈ F :=
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, over_supp _ ht i hi⟩
  have hσ_ex : ∃ (σ : Iio α → Iio α) (hσ : StrictMono σ),
      ∀ l ∈ P.movs, ∀ q ∈ l, (plus r h).ext hσ (x q.1) = x q.2.1 ↔ q.2.2 = true := by
    cases hmov : P.movs with
    | nil => exact ⟨id, strictMono_id, fun l hl => absurd hl List.not_mem_nil⟩
    | cons l rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by rw [hmov] at h1; simpa using h1)
      subst hrest
      obtain ⟨σ, hσ, hspec⟩ := hx.2 l (by rw [hmov]; exact List.mem_cons_self)
      refine ⟨σ, hσ, fun l' hl' => ?_⟩
      rw [List.mem_singleton] at hl'
      subst hl'
      exact hspec
  obtain ⟨σ, hσ, hσ_spec⟩ := hσ_ex
  obtain ⟨S, hFS, hSσ, emb, hemb, -, -, -⟩ := forward_closure_embed.{w + 1, w} F hσ
  let cap : Ordinal.{w} := ω * ((F.card + 1 : ℕ) : Ordinal.{w})
  let τ : Ordinal.{w} := ⨆ s : S, Order.succ (ordCollapse S s)
  have hτα : τ ≤ α := ciSup_le' fun s => Order.succ_le_of_lt ((ordCollapse_le_val S s).trans_lt s.1.2)
  have hτcap : τ ≤ cap := ciSup_le' fun s => Order.succ_le_of_lt ((ordCollapse_le_of_strictMono hemb s).trans_lt (emb s).2)
  have hcap_lt : cap < ω ^ (2 : Ordinal.{w}) := by
    rw [show (2 : Ordinal.{w}) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
    exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Ordinal.natCast_lt_omega0 (F.card + 1))
  have hτ_lt : τ < ω ^ (2 : Ordinal.{w}) := hτcap.trans_lt hcap_lt
  have hbdd_τ : BddAbove (Set.range fun s : S => Order.succ (ordCollapse S s)) :=
    ⟨α, by rintro _ ⟨s, rfl⟩; exact Order.succ_le_of_lt ((ordCollapse_le_val S s).trans_lt s.1.2)⟩
  let c : S → Iio τ := fun s => ⟨ordCollapse S s, (Order.lt_succ _).trans_le (le_ciSup hbdd_τ s)⟩
  have hc_strict : StrictMono c := fun a b hab => ordCollapse_strictMono S hab
  have hc_surj : Function.Surjective c := by
    intro γ
    have hlt : γ.1 < ⨆ s : S, Order.succ (ordCollapse S s) := γ.2
    have hex : ∃ s : S, γ.1 ≤ ordCollapse S s := by
      by_contra hall
      push Not at hall
      have hle : τ ≤ γ.1 := ciSup_le' fun s => Order.succ_le_of_lt (hall s)
      exact not_lt.mpr hle hlt
    obtain ⟨s, hs⟩ := ordCollapse_surj_below S hex
    exact ⟨s, Subtype.ext hs⟩
  let cInv : Iio τ → S := Function.surjInv hc_surj
  have hc_cInv (γ : Iio τ) : c (cInv γ) = γ := Function.surjInv_eq hc_surj γ
  have hcInv_c (s : S) : cInv (c s) = s := hc_strict.injective (hc_cInv (c s))
  have hcInv_strict : StrictMono cInv := by
    intro a b hab
    by_contra hge
    have h1 := hc_strict.monotone (not_lt.mp hge)
    rw [hc_cInv, hc_cInv] at h1
    exact absurd (lt_of_lt_of_le hab h1) (lt_irrefl _)
  let σS : S → S := fun s => ⟨σ s.1, hSσ s.1 s.2⟩
  have hσS : StrictMono σS := fun a b hab => hσ hab
  let στ : Iio τ → Iio τ := fun γ => c (σS (cInv γ))
  have hστ : StrictMono στ := hc_strict.comp (hσS.comp hcInv_strict)
  have hcomm_c (s : S) : στ (c s) = c (σS s) := by simp [στ, hcInv_c]
  -- Lift terms to S, then push along c : S → Iio τ.
  let liftNm (t : Nm (Iio α)) : Nm S :=
    match t.1 with
    | none => (none, t.2)
    | some i => if hi : i ∈ S then (some ⟨i, hi⟩, t.2) else (none, t.2)
  let L' (a : Fin n) : Tm S := (L a).map liftNm
  have hL'_back (a : Fin n) : (L' a).map (ren (Subtype.val : S → Iio α)) = L a := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (L a)]
    refine List.map_congr_left fun t ht => ?_
    rcases t with ⟨_ | i, e⟩
    · rfl
    · have hi : i ∈ S := hFS i (hF ht rfl)
      simp [liftNm, hi, ren]
  have hval_strict : StrictMono (Subtype.val : S → Iio α) := fun _ _ h => h
  have hxS : JCop r h P (fun a => pt r h (L' a)) := by
    refine ⟨fun f hf => ?_, fun l hl => ?_⟩
    · have hA := alk_names r h hval_strict L' f.1 (by cases f.1 <;> trivial)
      have heq : (fun a => pt r h ((L' a).map (ren (Subtype.val : S → Iio α)))) = x :=
        funext fun a => by rw [hL'_back, hL]
      rw [heq] at hA
      exact hA.trans (hx.1 f hf)
    · refine ⟨σS, hσS, fun q hq => ?_⟩
      change (plus r h).ext hσS (pt r h (L' q.1)) = pt r h (L' q.2.1) ↔ q.2.2 = true
      rw [ext_name, ← ren_eq r h hval_strict, ren_comp,
        ren_congr (f := Subtype.val ∘ σS) (g := σ ∘ Subtype.val) (fun _ _ _ _ => rfl), ← ren_comp,
        hL'_back, hL'_back, ← ext_name, hL, hL]
      exact hσ_spec l hl q hq
  let z : Fin n → (plus r h).Iter (Iio τ) := fun a => pt r h ((L' a).map (ren c))
  have hz : JCop r h P z := by
    refine jcop_transfer_names r h hxS hc_strict fun l hl => ?_
    refine ⟨σS, hσS, στ, hστ, hcomm_c, fun q hq => ?_⟩
    rw [ext_name, ← ren_eq r h hval_strict, ren_comp,
      ren_congr (f := Subtype.val ∘ σS) (g := σ ∘ Subtype.val) (fun _ _ _ _ => rfl), ← ren_comp,
      hL'_back, hL'_back, ← ext_name, hL, hL]
    exact hσ_spec l hl q hq
  refine ⟨τ, hτα, hτ_lt, z, hz, fun a => ?_⟩
  change (plus r h).ext (incIio_strictMono hτα) (pt r h ((L' a).map (ren c))) ≤ x a
  rw [ext_name, ren_comp, ← hL a, ← hL'_back a]
  exact ren_mono r h (f := incIio hτα ∘ c) (f' := Subtype.val) (fun s => ordCollapse_le_val S s) (L' a)

/-- **Minimal copies along any `α ≥ ω^2` come from `Iio (ω^2)`**:
if `x` is a minimal copy of a one-mover pattern `P` along `Iio α` (`ω^2 ≤ α`),
then `x` is already the image of a copy `y` along `Iio (ω^2)`. -/
theorem one_mover_minimal_below_omega_sq {α : Ordinal.{w}} (hα : ω ^ (2 : Ordinal.{w}) ≤ α)
    {n : ℕ} {P : JPat n} (h1 : P.movs.length ≤ 1)
    {x : Fin n → (plus r h).Iter (Iio α)} (hx : JCop r h P x)
    (hmin : ∀ y : Fin n → (plus r h).Iter (Iio α), JCop r h P y → (∀ a, y a ≤ x a) → y = x) :
    ∃ y : Fin n → (plus r h).Iter (Iio (ω ^ (2 : Ordinal.{w}))),
      JCop r h P y ∧ (plus r h).ext (incIio_strictMono hα) ∘ y = x := by
  obtain ⟨τ, hτα, hτlt, z, hz, hle⟩ := one_mover_lower_below_omega_sq r h h1 hx
  let y_α := (plus r h).ext (incIio_strictMono hτα) ∘ z
  have hy_α : JCop r h P y_α := jcop_mono_ord r h hτα hz
  have hy_eq : y_α = x := hmin y_α hy_α hle
  let y := (plus r h).ext (incIio_strictMono hτlt.le) ∘ z
  have hy : JCop r h P y := jcop_mono_ord r h hτlt.le hz
  refine ⟨y, hy, ?_⟩
  rw [← hy_eq]
  funext a
  obtain ⟨L, hL⟩ := all_named r h (z a)
  change (plus r h).ext (incIio_strictMono hα) ((plus r h).ext (incIio_strictMono hτlt.le) (z a)) =
    (plus r h).ext (incIio_strictMono hτα) (z a)
  rw [← hL, ext_name, ext_name, ext_name, ren_comp]
  rfl

end

#print axioms jcop_mono_ord
#print axioms sepPat_one_mover
#print axioms sepPat_occurs_succ
#print axioms sepPat_occurs_mul_succ
#print axioms sepPat_not_occurs_mul
#print axioms one_mover_collapse_mul
#print axioms one_mover_collapse_omega_sq
#print axioms one_mover_long_orders_equiv
#print axioms one_mover_lower_below_omega_sq
#print axioms one_mover_minimal_below_omega_sq

end LogicUnity.CrossRepo.GeminiMeasLongOrders
