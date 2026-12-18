import LogicUnity.CrossRepo.ImageCoreStages
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): `ImageCore` Stage Stabilization,
# `LeastTopTypeParam` Characterization, Full Signed Serial Reflection, and the
# Least Failing Successor-Threshold Theorem

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side test
`S_I = C_I` vs `S_I < C_I`, i.e., `Covers S_I S_I` in `ImageCore`).

All results are unconditional in ZFC (no normal measure or large-cardinal hypothesis) and hold
in any `Reg` well-order `(Ω, <)` (with specialized `Order.IsSuccLimit`, `+ 1`, and `Ordinal.cof`
corollaries on `Ordinal.{0}`).

## Main results

1. **Monotonicity of `next`, limit-point status of advancing stages, stage stabilization, and
   cofinality of `C_I`:**
   - `next_mono`: `a ≤ b → next a ≤ next b`.
   - `covers_of_covBy`: `c ⋖ b → Covers a b → Covers a c`.
   - `next_not_covBy_of_lt` & `stageOneI_not_covBy`: every advancing stage `next a` (in particular
     `S_I = next botI`) has no immediate predecessor (`Order.IsSuccLimit` on `Ordinal.{0}`).
   - `iterNext_eq_leastCoreI_iff_succ_eq`, `stageOneI_eq_leastCoreI_iff`,
     `iterNext_strictMono_or_stabilizes`: exact stage stabilization & `ω`-stage dichotomy.
   - `leastCoreI_cof_eq_aleph0`: `Ordinal.cof C_I = Cardinal.aleph0` on `Ordinal.{0}`.

2. **Exact `LeastTopTypeParam` characterization of `next a` and `S_I`:**
   - `exists_leastTopTypeParam`, `leastTopTypeParam_unique`, `leastTopTypeParam_lt_of_covers`.
   - `Iio_next_eq_leastTopTypeParam` & `Iio_stageOneI_eq_leastTopType`: `Set.Iio S_I` is exactly
     the downward closure of all unparameterized signed `LeastTopType`s.
   - `stageOneI_eq_leastCoreI_iff_type_closed`: `S_I = C_I` iff every `LeastTopTypeParam S_I F t`
     satisfies `t < S_I`.

3. **Full signed serial reflection at every advancing stage `next a` (and `S_I`):**
   - `signed_serial_reflection_next` & `signed_serial_reflection_stageOneI`: for every `p < next a`
     and every finite set `F` with `∀ q ∈ F, next a ≤ q`, there exists a complete signed copy
     `Copy a F h` strictly inside `(p, next a)`.

4. **Exact parameter-monotonicity, Least Failing Successor-Threshold Theorem, and signed
   mixed-fact obstruction:**
   - `covers_of_forall_lt_covers`: `Covers` is continuous at limit parameters.
   - `stageOneI_eq_leastCoreI_iff_forall_covers` & `stageOneI_eq_leastCoreI_iff_forall_next_eq`:
     `S_I = C_I ↔ ∀ p < S_I, Covers p S_I ↔ ∀ p < S_I, next p = S_I`.
   - `exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI` &
     `exists_least_failing_param_succ_of_stageOneI_lt_leastCoreI`: if `S_I < C_I`, the least
     failing parameter below `S_I` is strictly a successor `q + 1`, with `next q = S_I < next (q + 1)
     ≤ next S_I`, and every finite witness `F` must contain `q` and an element `≥ S_I`
     (`failing_witness_mem_threshold_and_high`).
   - `exists_mixed_fact_mismatch_of_not_covers_stageOneI`: for any finite witness `F` to
     `¬ Covers S_I S_I` and any signed copy `h_hi` of `F ∩ [S_I, ∞)` inside `(max (F ∩ Iio S_I), S_I)`
     (guaranteed to exist by signed serial reflection), the pasted map `id ∪ h_hi` must mismatch
     on some mixed `SubtleOmega.Fact` straddling `S_I`.

5. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreStageOne

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

/-! ### Helper lemmas on `Copy` -/

section CopyHelpers

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

theorem copy_mono_subset {a : Ω} {F G : Finset Ω} {h : Ω → Ω} (ch : Copy a G h) (hsub : F ⊆ G) :
    Copy a F h :=
  ⟨fun p hp q hq pq => ch.1 p (hsub hp) q (hsub hq) pq,
   fun p hp pa => ch.2.1 p (hsub hp) pa,
   fun ys m sub => ch.2.2 ys m (fun y hy => hsub (sub y hy))⟩

theorem copy_id (a : Ω) (F : Finset Ω) : Copy a F id :=
  ⟨fun _ _ _ _ pq => pq, fun _ _ _ => rfl, fun ys m _ => by simp⟩

end CopyHelpers

/-! ### 1. Monotonicity of `next`, limit-point stages, stage stabilization, and `cof C_I = ℵ₀` -/

section StageStructure

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The least element of a `Reg` well-order. -/
noncomputable def botI (reg : Reg Ω) : Ω :=
  wellFounded_lt.min Set.univ ⟨(reg ∅ Set.countable_empty).choose, trivial⟩

theorem botI_le (reg : Reg Ω) (x : Ω) : botI reg ≤ x :=
  not_lt.mp (wellFounded_lt.not_lt_min Set.univ (Set.mem_univ x))

theorem Iio_botI_eq_empty (reg : Reg Ω) : Set.Iio (botI reg) = ∅ := by
  ext y
  simp only [Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
  exact not_lt.mpr (botI_le reg y)

theorem Iio_botI_countable (reg : Reg Ω) : (Set.Iio (botI reg)).Countable := by
  rw [Iio_botI_eq_empty]
  exact Set.countable_empty

theorem botI_ordinal : botI reg_ordinal.{u} = (0 : Ordinal.{u}) :=
  le_antisymm (botI_le reg_ordinal.{u} 0) zero_le

theorem not_coreI_botI (reg : Reg Ω) : ¬ CoreI (botI reg) := by
  intro hcore
  obtain ⟨h, -, hlt⟩ := hcore {botI reg}
  exact (not_lt.mpr (botI_le reg (h (botI reg)))) (hlt (botI reg) (Finset.mem_singleton_self _))

/-- Stage 1 on `I`: `S_I = next botI`. -/
noncomputable def stageOneI (reg : Reg Ω) : Ω := next (botI reg)

/-- The unique least core point `C_I` of `ImageCore`, defined as the supremum of `next^[n] botI`. -/
noncomputable def leastCoreI (reg : Reg Ω) : Ω :=
  (stage_core reg (Iio_botI_countable reg)).choose

theorem leastCoreI_spec (reg : Reg Ω) :
    (∀ n, next^[n] (botI reg) ≤ leastCoreI reg) ∧
    (∀ y < leastCoreI reg, ∃ n, y < next^[n] (botI reg)) ∧
    CoreI (leastCoreI reg) ∧
    (Set.Iio (leastCoreI reg)).Countable ∧
    ∀ c', CoreI c' → leastCoreI reg ≤ c' := by
  have h := (stage_core reg (Iio_botI_countable reg)).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun c' hc' => h.2.2.2.2 c' (botI_le reg c') hc'⟩

theorem stageOneI_eq_iterNext_one (reg : Reg Ω) :
    stageOneI reg = next^[1] (botI reg) := rfl

theorem stageOneI_le_leastCoreI (reg : Reg Ω) :
    stageOneI reg ≤ leastCoreI reg :=
  (leastCoreI_spec reg).1 1

theorem botI_lt_stageOneI (reg : Reg Ω) : botI reg < stageOneI reg := by
  have hle : botI reg ≤ stageOneI reg := (next_spec reg (Iio_botI_countable reg)).1
  rcases hle.eq_or_lt with heq | hlt
  · exact absurd ((next_eq_iff reg (Iio_botI_countable reg)).mp heq.symm) (not_coreI_botI reg)
  · exact hlt

/-- **`next` is monotone** on points with countable initial segments. -/
theorem next_mono (reg : Reg Ω) {a b : Ω} (ca : (Set.Iio a).Countable)
    (cb : (Set.Iio b).Countable) (hab : a ≤ b) : next a ≤ next b := by
  obtain ⟨hble, hbcov, -, -⟩ := next_spec reg cb
  exact (next_spec reg ca).2.2.2 (next b) (hab.trans hble) (Covers.mono_left hbcov hab)

/-- If `c ⋖ b`, then `Covers a b` drops strictly down to `Covers a c`. -/
theorem covers_of_covBy (reg : Reg Ω) {a c b : Ω} (hc : c ⋖ b) (hcov : Covers a b) :
    Covers a c := by
  classical
  intro F
  obtain ⟨d, hd⟩ := reg (F : Set Ω) F.countable_toSet
  obtain ⟨h, ch, hlt⟩ := hcov (insert d F)
  have hdb : h d < b := hlt d (Finset.mem_insert_self d F)
  have hdc : h d ≤ c := by
    by_contra! hcd
    exact hc.2 hcd hdb
  refine ⟨h, copy_mono_subset ch (Finset.subset_insert d F), fun p hp => ?_⟩
  exact (ch.1 p (Finset.mem_insert_of_mem hp) d (Finset.mem_insert_self d F) (hd p hp)).trans_le hdc

/-- No core point has an immediate predecessor. -/
theorem coreI_not_covBy (reg : Reg Ω) {c b : Ω} (hcore : CoreI b) : ¬ (c ⋖ b) := by
  intro hc
  have hcov : Covers b c := covers_of_covBy reg hc hcore
  obtain ⟨h, ch, hlt⟩ := hcov {c}
  have hfix : h c = c := ch.2.1 c (Finset.mem_singleton_self c) hc.lt
  have hcc : h c < c := hlt c (Finset.mem_singleton_self c)
  rw [hfix] at hcc
  exact lt_irrefl c hcc

/-- **Every advancing stage `next a` (`a < next a`) is a limit point** (has no immediate
predecessor). -/
theorem next_not_covBy_of_lt (reg : Reg Ω) {a c : Ω} (ca : (Set.Iio a).Countable)
    (hlt : a < next a) : ¬ (c ⋖ next a) := by
  intro hc
  have hac : a ≤ c := by
    by_contra! hca
    exact hc.2 hca hlt
  have hcov : Covers a c := covers_of_covBy reg hc (next_spec reg ca).2.1
  have hle : next a ≤ c := (next_spec reg ca).2.2.2 c hac hcov
  exact (not_lt_of_ge hle) hc.lt

theorem stageOneI_not_covBy (reg : Reg Ω) {c : Ω} : ¬ (c ⋖ stageOneI reg) :=
  next_not_covBy_of_lt reg (Iio_botI_countable reg) (botI_lt_stageOneI reg)

theorem iterNext_countable (reg : Reg Ω) (n : ℕ) :
    (Set.Iio (next^[n] (botI reg))).Countable := by
  induction n with
  | zero => exact Iio_botI_countable reg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (next_spec reg ih).2.2.1

theorem iterNext_le_succ (reg : Reg Ω) (n : ℕ) :
    next^[n] (botI reg) ≤ next^[n + 1] (botI reg) := by
  rw [Function.iterate_succ_apply']
  exact (next_spec reg (iterNext_countable reg n)).1

theorem iterNext_mono (reg : Reg Ω) : Monotone (fun n => next^[n] (botI reg)) :=
  monotone_nat_of_le_succ (iterNext_le_succ reg)

/-- Stage `n` of `next^[n] botI` equals `C_I` iff it is already a core point. -/
theorem iterNext_eq_leastCoreI_iff_coreI (reg : Reg Ω) (n : ℕ) :
    next^[n] (botI reg) = leastCoreI reg ↔ CoreI (next^[n] (botI reg)) := by
  constructor
  · intro heq
    rw [heq]
    exact (leastCoreI_spec reg).2.2.1
  · intro hcore
    exact le_antisymm ((leastCoreI_spec reg).1 n) ((leastCoreI_spec reg).2.2.2.2 _ hcore)

/-- **Stage stabilization theorem for `ImageCore`:** stage `n` reaches `C_I` iff stage `n + 1`
does not strictly advance past stage `n`. -/
theorem iterNext_eq_leastCoreI_iff_succ_eq (reg : Reg Ω) (n : ℕ) :
    next^[n] (botI reg) = leastCoreI reg ↔ next^[n + 1] (botI reg) = next^[n] (botI reg) := by
  rw [iterNext_eq_leastCoreI_iff_coreI reg n, Function.iterate_succ_apply']
  exact (next_eq_iff reg (iterNext_countable reg n)).symm

/-- **Stage-one stopping criterion on `I`:** `S_I = C_I` iff `Covers S_I S_I` iff `next S_I = S_I`. -/
theorem stageOneI_eq_leastCoreI_iff (reg : Reg Ω) :
    stageOneI reg = leastCoreI reg ↔ Covers (stageOneI reg) (stageOneI reg) :=
  iterNext_eq_leastCoreI_iff_coreI reg 1

theorem stageOneI_eq_leastCoreI_iff_next_eq (reg : Reg Ω) :
    stageOneI reg = leastCoreI reg ↔ next (stageOneI reg) = stageOneI reg :=
  iterNext_eq_leastCoreI_iff_succ_eq reg 1

/-- **Dichotomy for the `ω`-stage `ImageCore` hierarchy:** either `next^[n] botI` strictly
increases up to some finite stage `N` where it hits `C_I` and stays constant, or it is strictly
increasing for all `n : ℕ`. -/
theorem iterNext_strictMono_or_stabilizes (reg : Reg Ω) :
    (∃ N : ℕ, (∀ n < N, next^[n] (botI reg) < next^[n + 1] (botI reg)) ∧
        ∀ n ≥ N, next^[n] (botI reg) = leastCoreI reg) ∨
      StrictMono (fun n => next^[n] (botI reg)) := by
  classical
  by_cases hex : ∃ n : ℕ, next^[n] (botI reg) = leastCoreI reg
  · left
    let N := Nat.find hex
    have hN : next^[N] (botI reg) = leastCoreI reg := Nat.find_spec hex
    refine ⟨N, ?_, ?_⟩
    · intro n hn
      rcases (iterNext_le_succ reg n).eq_or_lt with heq | hlt
      · exact absurd ((iterNext_eq_leastCoreI_iff_succ_eq reg n).mpr heq.symm)
          (Nat.find_min hex hn)
      · exact hlt
    · intro n hn
      exact le_antisymm ((leastCoreI_spec reg).1 n) (hN ▸ iterNext_mono reg hn)
  · right
    refine strictMono_nat_of_lt_succ fun n => ?_
    rcases (iterNext_le_succ reg n).eq_or_lt with heq | hlt
    · exact absurd ⟨n, (iterNext_eq_leastCoreI_iff_succ_eq reg n).mpr heq.symm⟩ hex
    · exact hlt

end StageStructure

section OrdinalLimits

theorem coreI_isSuccLimit_ordinal {c : Ordinal.{0}} (hcore : CoreI c) : Order.IsSuccLimit c := by
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_iff.mpr ⟨0, ?_⟩, fun x hxc => coreI_not_covBy reg_ordinal.{0} hcore hxc⟩
  rcases (zero_le (a := c)).eq_or_lt with rfl | hpos
  · exact absurd hcore (botI_ordinal.{0} ▸ not_coreI_botI reg_ordinal.{0})
  · exact hpos

theorem next_isSuccLimit_of_lt_ordinal {a : Ordinal.{0}} (ca : (Set.Iio a).Countable)
    (hlt : a < next a) : Order.IsSuccLimit (next a) := by
  rw [Order.isSuccLimit_iff]
  exact ⟨not_isMin_iff.mpr ⟨a, hlt⟩, fun _ hc => next_not_covBy_of_lt reg_ordinal.{0} ca hlt hc⟩

theorem stageOneI_isSuccLimit_ordinal : Order.IsSuccLimit (stageOneI reg_ordinal.{0}) :=
  next_isSuccLimit_of_lt_ordinal (Iio_botI_countable reg_ordinal.{0})
    (botI_lt_stageOneI reg_ordinal.{0})

/-- On `Ordinal.{0}`, the least core point `C_I` has cofinality `ℵ₀`. -/
theorem leastCoreI_cof_eq_aleph0 :
    Ordinal.cof (leastCoreI reg_ordinal.{0}) = Cardinal.aleph0 := by
  set c : Ordinal.{0} := leastCoreI reg_ordinal.{0}
  have hc_lim : Order.IsSuccLimit c := coreI_isSuccLimit_ordinal (leastCoreI_spec reg_ordinal.{0}).2.2.1
  have hge : Cardinal.aleph0 ≤ c.cof := (Cardinal.isRegular_cof hc_lim).1
  have hc_cnt : (Set.Iio c).Countable := (leastCoreI_spec reg_ordinal.{0}).2.2.2.1
  have hcard : c.card ≤ Cardinal.aleph0 := by
    suffices ∀ x : Ordinal.{0}, (Set.Iio x).Countable → x.card ≤ Cardinal.aleph0 from this c hc_cnt
    intro x hx
    induction x using Ordinal.inductionOn with
    | type α r =>
      have hinj : Function.Injective
          (fun a : α => (⟨Ordinal.typein r a, Ordinal.typein_lt_type r a⟩ : Set.Iio (Ordinal.type r))) :=
        fun a b h => (Ordinal.typein_inj r).mp (congrArg Subtype.val h)
      haveI : Countable (Set.Iio (Ordinal.type r)) := hx.to_subtype
      haveI : Countable α := hinj.countable
      simp [Ordinal.card_type, Cardinal.mk_le_aleph0]
  exact le_antisymm ((Ordinal.cof_le_card c).trans hcard) hge

end OrdinalLimits

/-! ### 2. Exact `LeastTopTypeParam` characterization of `next a` and `S_I` -/

section LeastTopType

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `t` is the least upper bound of a signed copy `Copy a F h` of `F` fixing `F ∩ Iio a`. -/
def LeastTopTypeParam (a : Ω) (F : Finset Ω) (t : Ω) : Prop :=
  (∃ h, Copy a F h ∧ ∀ p ∈ F, h p ≤ t) ∧
    ∀ h, Copy a F h → ∃ p ∈ F, t ≤ h p

theorem leastTopTypeParam_nonempty {a : Ω} {F : Finset Ω} {t : Ω}
    (ht : LeastTopTypeParam a F t) : F.Nonempty := by
  obtain ⟨p, hp, -⟩ := ht.2 id (copy_id a F)
  exact ⟨p, hp⟩

/-- Every nonempty finite set `F` has a `LeastTopTypeParam a F t` in ZFC. -/
theorem exists_leastTopTypeParam {a : Ω} {F : Finset Ω} (hne : F.Nonempty) :
    ∃ t : Ω, LeastTopTypeParam a F t := by
  classical
  let S : Set Ω := {t | ∃ h, Copy a F h ∧ ∀ p ∈ F, h p ≤ t}
  have hS : S.Nonempty := ⟨F.max' hne, id, copy_id a F, fun p hp => Finset.le_max' F p hp⟩
  let t := wellFounded_lt.min S hS
  refine ⟨t, wellFounded_lt.min_mem S hS, fun h ch => ?_⟩
  let m := (F.image h).max' (hne.image h)
  have hmS : m ∈ S := ⟨h, ch, fun p hp => Finset.le_max' (F.image h) (h p) (Finset.mem_image_of_mem h hp)⟩
  have htm : t ≤ m := not_lt.mp (wellFounded_lt.not_lt_min S hmS)
  obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp (Finset.max'_mem (F.image h) (hne.image h))
  exact ⟨p, hp, hpm ▸ htm⟩

theorem leastTopTypeParam_unique {a : Ω} {F : Finset Ω} {t₁ t₂ : Ω}
    (h₁ : LeastTopTypeParam a F t₁) (h₂ : LeastTopTypeParam a F t₂) : t₁ = t₂ := by
  obtain ⟨f₁, cf₁, hf₁⟩ := h₁.1
  obtain ⟨f₂, cf₂, hf₂⟩ := h₂.1
  obtain ⟨p, hp, hp₁⟩ := h₂.2 f₁ cf₁
  obtain ⟨q, hq, hq₂⟩ := h₁.2 f₂ cf₂
  exact le_antisymm (hq₂.trans (hf₂ q hq)) (hp₁.trans (hf₁ p hp))

theorem leastTopTypeParam_lt_of_covers {a b : Ω} (hcov : Covers a b) {F : Finset Ω} {t : Ω}
    (ht : LeastTopTypeParam a F t) : t < b := by
  obtain ⟨h, ch, hlt⟩ := hcov F
  obtain ⟨p, hp, htp⟩ := ht.2 h ch
  exact htp.trans_lt (hlt p hp)

/-- **Exact characterization of `Set.Iio (next a)`** for any advancing stage `a < next a`:
`x < next a` iff `x` is bounded by the `LeastTopTypeParam a F t` of some finite set `F`. -/
theorem Iio_next_eq_leastTopTypeParam (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (hlt : a < next a) (x : Ω) :
    x < next a ↔ ∃ (F : Finset Ω) (t : Ω), LeastTopTypeParam a F t ∧ x ≤ t := by
  constructor
  · intro hx
    let y := max a x
    have hay : a ≤ y := le_max_left a x
    have hy_lt : y < next a := max_lt hlt hx
    have hnot : ¬ Covers a y := fun hcov =>
      (not_lt_of_ge ((next_spec reg ca).2.2.2 y hay hcov)) hy_lt
    unfold Covers at hnot
    push Not at hnot
    obtain ⟨F, hF⟩ := hnot
    have hne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      obtain ⟨p, hp, -⟩ := hF id (copy_id a ∅)
      exact (Finset.notMem_empty p) hp
    obtain ⟨t, ht⟩ := exists_leastTopTypeParam (a := a) hne
    obtain ⟨h, ch, hle⟩ := ht.1
    obtain ⟨p, hp, hyp⟩ := hF h ch
    exact ⟨F, t, ht, (le_max_right a x).trans (hyp.trans (hle p hp))⟩
  · rintro ⟨F, t, ht, hxt⟩
    exact hxt.trans_lt (leastTopTypeParam_lt_of_covers (next_spec reg ca).2.1 ht)

/-- **Exact characterization of `Set.Iio S_I`:** `x < S_I` iff `x` is bounded by the
unparameterized signed `LeastTopType` of some finite set `F`. -/
theorem Iio_stageOneI_eq_leastTopType (reg : Reg Ω) (x : Ω) :
    x < stageOneI reg ↔ ∃ (F : Finset Ω) (t : Ω), LeastTopTypeParam (botI reg) F t ∧ x ≤ t :=
  Iio_next_eq_leastTopTypeParam reg (Iio_botI_countable reg) (botI_lt_stageOneI reg) x

/-- **`I`-side analogue of `stageOne_eq_coreLimit_iff_param_closed`:** `S_I = C_I` iff every
signed finite type with parameters below `S_I` has its least top strictly below `S_I`. -/
theorem stageOneI_eq_leastCoreI_iff_type_closed (reg : Reg Ω) :
    stageOneI reg = leastCoreI reg ↔
      ∀ (F : Finset Ω) (t : Ω), LeastTopTypeParam (stageOneI reg) F t → t < stageOneI reg := by
  rw [stageOneI_eq_leastCoreI_iff reg]
  constructor
  · intro hcov F t ht
    exact leastTopTypeParam_lt_of_covers hcov ht
  · intro hclosed F
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, copy_id _ ∅, by simp⟩
    · obtain ⟨t, ht⟩ := exists_leastTopTypeParam (a := stageOneI reg) hne
      obtain ⟨h, ch, hle⟩ := ht.1
      exact ⟨h, ch, fun p hp => (hle p hp).trans_lt (hclosed F t ht)⟩

end LeastTopType

/-! ### 3. Full signed serial reflection at every advancing stage `next a` (and `S_I`) -/

section SignedSerialReflection

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Full signed serial reflection below any advancing stage `next a`:**
for every `p < next a` and every finite set `F` with `∀ q ∈ F, next a ≤ q`, there is a
complete signed copy `Copy a F h` (preserving and reflecting all `SubtleOmega.Fact`) strictly
inside the open interval `(p, next a)`. -/
theorem signed_serial_reflection_next (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (hlt : a < next a) {p : Ω} (hp : p < next a) (F : Finset Ω)
    (hF : ∀ q ∈ F, next a ≤ q) :
    ∃ h : Ω → Ω, Copy a F h ∧ ∀ q ∈ F, p < h q ∧ h q < next a := by
  classical
  have hncov : ¬ (p ⋖ next a) := next_not_covBy_of_lt reg ca hlt
  have hmid : ∃ p', p < p' ∧ p' < next a := by
    by_contra hno
    push Not at hno
    exact hncov ⟨hp, fun c hpc hcn => (not_lt_of_ge (hno c hpc)) hcn⟩
  obtain ⟨p', hpp', hp'lt⟩ := hmid
  obtain ⟨G, t, ht, hp't⟩ := (Iio_next_eq_leastTopTypeParam reg ca hlt p').mp hp'lt
  obtain ⟨g, cg, hgle⟩ := ht.1
  have htlt : t < next a := leastTopTypeParam_lt_of_covers (next_spec reg ca).2.1 ht
  let G₀ : Finset Ω := G.image g
  have hG₀_lt : ∀ y ∈ G₀, y < next a := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hgle x hx).trans_lt htlt
  let H : Finset Ω := G₀ ∪ F
  obtain ⟨h, ch, hhlt⟩ := (next_spec reg ca).2.1 H
  refine ⟨h, copy_mono_subset ch Finset.subset_union_right, fun q hq => ⟨?_, hhlt q (Finset.mem_union_right _ hq)⟩⟩
  have hcomp : Copy a G (h ∘ g) :=
    cg.comp (fun x hx => Finset.mem_union_left F (Finset.mem_image_of_mem g hx)) ch
  obtain ⟨x, hx, htx⟩ := ht.2 (h ∘ g) hcomp
  have hgx_lt_q : g x < q := (hG₀_lt (g x) (Finset.mem_image_of_mem g hx)).trans_le (hF q hq)
  have hlt_hq : h (g x) < h q :=
    ch.1 (g x) (Finset.mem_union_left F (Finset.mem_image_of_mem g hx))
      q (Finset.mem_union_right G₀ hq) hgx_lt_q
  exact (hpp'.trans_le (hp't.trans htx)).trans hlt_hq

/-- **Full signed serial reflection below `S_I`:** for every `p < S_I` and every finite set `F`
at/above `S_I`, `F` has a complete signed copy (`Copy botI F h`) strictly inside `(p, S_I)`. -/
theorem signed_serial_reflection_stageOneI (reg : Reg Ω) {p : Ω} (hp : p < stageOneI reg)
    (F : Finset Ω) (hF : ∀ q ∈ F, stageOneI reg ≤ q) :
    ∃ h : Ω → Ω, Copy (botI reg) F h ∧ ∀ q ∈ F, p < h q ∧ h q < stageOneI reg :=
  signed_serial_reflection_next reg (Iio_botI_countable reg) (botI_lt_stageOneI reg) hp F hF

end SignedSerialReflection

/-! ### 4. Parameter-monotonicity, Least Failing Successor-Threshold, and Signed Mixed-Fact Obstruction -/

section ThresholdAndObstruction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `Covers` is continuous at every limit parameter `a` (having a point below `a` and no
immediate predecessor). -/
theorem covers_of_forall_lt_covers {a b : Ω} (hne : ∃ p₀, p₀ < a)
    (hlim : ∀ x < a, ∃ p, x < p ∧ p < a) (h : ∀ p < a, Covers p b) : Covers a b := by
  classical
  intro F
  let Flow := F.filter (· < a)
  rcases Flow.eq_empty_or_nonempty with hempty | hFlow_ne
  · obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨g, cg, glt⟩ := h p₀ hp₀ F
    refine ⟨g, ⟨cg.1, fun x hx hxa => ?_, cg.2.2⟩, glt⟩
    have hmem : x ∈ Flow := Finset.mem_filter.mpr ⟨hx, hxa⟩
    rw [hempty] at hmem
    exact absurd hmem (Finset.notMem_empty x)
  · let m := Flow.max' hFlow_ne
    have hma : m < a := (Finset.mem_filter.mp (Finset.max'_mem Flow hFlow_ne)).2
    obtain ⟨p, hmp, hpa⟩ := hlim m hma
    obtain ⟨g, cg, glt⟩ := h p hpa F
    refine ⟨g, ⟨cg.1, fun x hx hxa => ?_, cg.2.2⟩, glt⟩
    have hxm : x ≤ m := Finset.le_max' Flow x (Finset.mem_filter.mpr ⟨hx, hxa⟩)
    exact cg.2.1 x hx (hxm.trans_lt hmp)

/-- **`S_I = C_I` iff every parameter `p < S_I` is covered below `S_I`.** -/
theorem stageOneI_eq_leastCoreI_iff_forall_covers (reg : Reg Ω) :
    stageOneI reg = leastCoreI reg ↔ ∀ p < stageOneI reg, Covers p (stageOneI reg) := by
  rw [stageOneI_eq_leastCoreI_iff reg]
  constructor
  · intro hcov p hp
    exact Covers.mono_left hcov hp.le
  · intro hall
    refine covers_of_forall_lt_covers ⟨botI reg, botI_lt_stageOneI reg⟩ ?_ hall
    intro x hx
    by_contra hno
    push Not at hno
    exact stageOneI_not_covBy reg ⟨hx, fun c hxc hcs => (not_lt_of_ge (hno c hxc)) hcs⟩

/-- **`S_I = C_I` iff `next` is constant equal to `S_I` on `[botI, S_I)`.** -/
theorem stageOneI_eq_leastCoreI_iff_forall_next_eq (reg : Reg Ω) :
    stageOneI reg = leastCoreI reg ↔ ∀ p < stageOneI reg, next p = stageOneI reg := by
  rw [stageOneI_eq_leastCoreI_iff_forall_covers reg]
  have hS_cnt : (Set.Iio (stageOneI reg)).Countable :=
    (next_spec reg (Iio_botI_countable reg)).2.2.1
  constructor
  · intro hall p hp
    have hp_cnt : (Set.Iio p).Countable := hS_cnt.mono (fun y hy => hy.trans hp)
    have hge : stageOneI reg ≤ next p :=
      next_mono reg (Iio_botI_countable reg) hp_cnt (botI_le reg p)
    have hle : next p ≤ stageOneI reg :=
      (next_spec reg hp_cnt).2.2.2 (stageOneI reg) hp.le (hall p hp)
    exact le_antisymm hle hge
  · intro hall p hp
    have hp_cnt : (Set.Iio p).Countable := hS_cnt.mono (fun y hy => hy.trans hp)
    have hcov : Covers p (next p) := (next_spec reg hp_cnt).2.1
    rwa [hall p hp] at hcov

/-- **Least Failing Successor-Threshold Theorem (general `Reg` well-order):**
if `S_I < C_I`, then the least parameter `p* < S_I` failing `Covers p* S_I` exists and has an
immediate predecessor `q ⋖ p*`, with `Covers q S_I`, `¬ Covers p* S_I`, and
`next q = S_I < next p* ≤ next S_I`. -/
theorem exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) :
    ∃ q p : Ω, q ⋖ p ∧ p < stageOneI reg ∧
      Covers q (stageOneI reg) ∧ ¬ Covers p (stageOneI reg) ∧
      next q = stageOneI reg ∧ stageOneI reg < next p ∧ next p ≤ next (stageOneI reg) := by
  classical
  have hnot_all : ¬ ∀ p < stageOneI reg, Covers p (stageOneI reg) := fun hall =>
    (ne_of_lt hlt) ((stageOneI_eq_leastCoreI_iff_forall_covers reg).mpr hall)
  push Not at hnot_all
  let Bad : Set Ω := {p | p < stageOneI reg ∧ ¬ Covers p (stageOneI reg)}
  have hBad : Bad.Nonempty := hnot_all
  let p := wellFounded_lt.min Bad hBad
  have hp_mem : p ∈ Bad := wellFounded_lt.min_mem Bad hBad
  have hp_lt : p < stageOneI reg := hp_mem.1
  have hp_ncov : ¬ Covers p (stageOneI reg) := hp_mem.2
  have hlt_cov : ∀ r < p, Covers r (stageOneI reg) := by
    intro r hr
    by_contra hnc
    exact wellFounded_lt.not_lt_min Bad (show r ∈ Bad from ⟨hr.trans hp_lt, hnc⟩) hr
  have hp_ne_bot : p ≠ botI reg := by
    intro heq
    rw [heq] at hp_ncov
    exact hp_ncov (next_spec reg (Iio_botI_countable reg)).2.1
  have hp_has_below : ∃ r, r < p :=
    ⟨botI reg, lt_of_le_of_ne (botI_le reg p) hp_ne_bot.symm⟩
  have hex_covBy : ∃ q, q ⋖ p := by
    by_contra hno
    push Not at hno
    have hlim : ∀ x < p, ∃ r, x < r ∧ r < p := by
      intro x hx
      by_contra hno'
      push Not at hno'
      exact hno x ⟨hx, fun c hxc hcp => (not_lt_of_ge (hno' c hxc)) hcp⟩
    exact hp_ncov (covers_of_forall_lt_covers hp_has_below hlim hlt_cov)
  obtain ⟨q, hqp⟩ := hex_covBy
  have hS_cnt : (Set.Iio (stageOneI reg)).Countable :=
    (next_spec reg (Iio_botI_countable reg)).2.2.1
  have hq_lt : q < stageOneI reg := hqp.lt.trans hp_lt
  have hq_cnt : (Set.Iio q).Countable := hS_cnt.mono (fun y hy => hy.trans hq_lt)
  have hp_cnt : (Set.Iio p).Countable := hS_cnt.mono (fun y hy => hy.trans hp_lt)
  have hq_cov : Covers q (stageOneI reg) := hlt_cov q hqp.lt
  have hnext_q : next q = stageOneI reg :=
    le_antisymm ((next_spec reg hq_cnt).2.2.2 (stageOneI reg) hq_lt.le hq_cov)
      (next_mono reg (Iio_botI_countable reg) hq_cnt (botI_le reg q))
  have hnext_p_gt : stageOneI reg < next p := by
    have hge : stageOneI reg ≤ next p :=
      next_mono reg (Iio_botI_countable reg) hp_cnt (botI_le reg p)
    rcases hge.eq_or_lt with heq | hgt
    · exact absurd (heq ▸ (next_spec reg hp_cnt).2.1) hp_ncov
    · exact hgt
  have hnext_p_le : next p ≤ next (stageOneI reg) :=
    next_mono reg hp_cnt hS_cnt hp_lt.le
  exact ⟨q, p, hqp, hp_lt, hq_cov, hp_ncov, hnext_q, hnext_p_gt, hnext_p_le⟩

/-- **Least Failing Successor-Threshold Theorem on `Ordinal.{0}`:**
if `S_I < C_I`, there is a unique threshold ordinal `q < S_I` such that `Covers q S_I` and
`¬ Covers (q + 1) S_I` (with `next q = S_I < next (q + 1) ≤ next S_I`). -/
theorem exists_least_failing_param_succ_of_stageOneI_lt_leastCoreI
    (hlt : stageOneI reg_ordinal.{0} < leastCoreI reg_ordinal.{0}) :
    ∃ q : Ordinal.{0}, q < stageOneI reg_ordinal.{0} ∧
      Covers q (stageOneI reg_ordinal.{0}) ∧
      ¬ Covers (q + 1) (stageOneI reg_ordinal.{0}) ∧
      next q = stageOneI reg_ordinal.{0} ∧
      stageOneI reg_ordinal.{0} < next (q + 1) ∧
      next (q + 1) ≤ next (stageOneI reg_ordinal.{0}) := by
  obtain ⟨q, p, hqp, hp_lt, hq_cov, hp_ncov, hnq, hnp_gt, hnp_le⟩ :=
    exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI reg_ordinal.{0} hlt
  have hp_eq : p = q + 1 := by
    rw [← Order.succ_eq_add_one]
    apply le_antisymm
    · by_contra! hlt'
      exact hqp.2 (Order.lt_succ q) hlt'
    · exact Order.succ_le_of_lt hqp.lt
  subst hp_eq
  exact ⟨q, hqp.lt.trans hp_lt, hq_cov, hp_ncov, hnq, hnp_gt, hnp_le⟩

/-- **Witness Pinning at the Threshold Point:** if `q ⋖ p`, `Covers q b`, and a finite set `F`
has no `Copy p F h` strictly below `b`, then `q ∈ F` and `F` contains an element `≥ b`. -/
theorem failing_witness_mem_threshold_and_high {q p b : Ω} (hqp : q ⋖ p) (hq_cov : Covers q b)
    {F : Finset Ω} (hno : ¬ ∃ h, Copy p F h ∧ ∀ x ∈ F, h x < b) :
    q ∈ F ∧ ∃ r ∈ F, b ≤ r := by
  refine ⟨?_, ?_⟩
  · by_contra hq_nmem
    obtain ⟨h, ch, hhlt⟩ := hq_cov F
    refine hno ⟨h, ⟨ch.1, fun x hx hxp => ?_, ch.2.2⟩, hhlt⟩
    have hxq : x < q := by
      rcases lt_trichotomy x q with hlt | rfl | hgt
      · exact hlt
      · exact absurd hx hq_nmem
      · exact absurd hxp (not_lt.mpr (by
          by_contra! hlt'
          exact hqp.2 hgt hlt'))
    exact ch.2.1 x hx hxq
  · by_contra hno_high
    push Not at hno_high
    exact hno ⟨id, copy_id p F, hno_high⟩

/-- **Exact Signed Mixed-Fact Obstruction at `S_I`:**
if a finite set `F` witnesses `¬ Covers S_I S_I` (which exists iff `S_I < C_I`), then:
1. Both `F_low = F.filter (· < S_I)` and `F_high = F.filter (S_I ≤ ·)` are nonempty.
2. There exists a complete signed copy `h_hi` of `F_high` strictly inside `(max F_low, S_I)`.
3. For **every** such signed copy `h_hi` of `F_high` inside `(max F_low, S_I)`, the pasted map
   `h x := if x < S_I then x else h_hi x` is strictly monotone on `F`, fixes `F_low`, maps `F`
   below `S_I`, preserves and reflects all low-only and high-only `Fact`s, and **must** fail
   on some mixed `SubtleOmega.Fact` straddling `S_I` (either a true mixed `Fact` failing or a
   false mixed `Fact` becoming true). -/
theorem exists_mixed_fact_mismatch_of_not_covers_stageOneI (reg : Reg Ω) {F : Finset Ω}
    (hno : ¬ ∃ h, Copy (stageOneI reg) F h ∧ ∀ x ∈ F, h x < stageOneI reg) :
    let S := stageOneI reg
    let Flow := F.filter (· < S)
    let Fhigh := F.filter (S ≤ ·)
    ∃ (hFlow : Flow.Nonempty), Fhigh.Nonempty ∧
      (∃ h_hi, Copy (botI reg) Fhigh h_hi ∧ ∀ q ∈ Fhigh, Flow.max' hFlow < h_hi q ∧ h_hi q < S) ∧
      ∀ h_hi, Copy (botI reg) Fhigh h_hi →
        (∀ q ∈ Fhigh, Flow.max' hFlow < h_hi q ∧ h_hi q < S) →
        let h : Ω → Ω := fun x => if x < S then x else h_hi x
        ∃ (ys : List Ω) (l : ℕ),
          (∀ y ∈ ys, y ∈ F) ∧
          (∃ y ∈ ys, y < S) ∧
          (∃ y ∈ ys, S ≤ y) ∧
          ¬ (Fct ys l ↔ Fct (ys.map h) l) := by
  classical
  dsimp only
  set S := stageOneI reg
  set Flow := F.filter (· < S)
  set Fhigh := F.filter (S ≤ ·)
  have hFlow : Flow.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨h, ch, hhlt⟩ := (next_spec reg (Iio_botI_countable reg)).2.1 F
    refine hno ⟨h, ⟨ch.1, fun x hx hxS => ?_, ch.2.2⟩, hhlt⟩
    have hmem : x ∈ Flow := Finset.mem_filter.mpr ⟨hx, hxS⟩
    rw [hempty] at hmem
    exact absurd hmem (Finset.notMem_empty x)
  have hFhigh : Fhigh.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    refine hno ⟨id, copy_id S F, fun x hx => ?_⟩
    by_contra! hSx
    have hmem : x ∈ Fhigh := Finset.mem_filter.mpr ⟨hx, hSx⟩
    rw [hempty] at hmem
    exact absurd hmem (Finset.notMem_empty x)
  have hm_lt : Flow.max' hFlow < S :=
    (Finset.mem_filter.mp (Finset.max'_mem Flow hFlow)).2
  have hrefl : ∃ h_hi, Copy (botI reg) Fhigh h_hi ∧
      ∀ q ∈ Fhigh, Flow.max' hFlow < h_hi q ∧ h_hi q < S :=
    signed_serial_reflection_stageOneI reg hm_lt Fhigh (fun q hq => (Finset.mem_filter.mp hq).2)
  refine ⟨hFlow, hFhigh, hrefl, fun h_hi ch_hi hbounds => ?_⟩
  let h : Ω → Ω := fun x => if x < S then x else h_hi x
  have hh_mono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := by
    intro p hp q hq pq
    by_cases hpS : p < S <;> by_cases hqS : q < S
    · simp only [h, if_pos hpS, if_pos hqS]; exact pq
    · simp only [h, if_pos hpS, if_neg hqS]
      have hpm : p ≤ Flow.max' hFlow := Finset.le_max' Flow p (Finset.mem_filter.mpr ⟨hp, hpS⟩)
      have hqhi : q ∈ Fhigh := Finset.mem_filter.mpr ⟨hq, not_lt.mp hqS⟩
      exact hpm.trans_lt (hbounds q hqhi).1
    · exact absurd (pq.trans hqS) hpS
    · simp only [h, if_neg hpS, if_neg hqS]
      exact ch_hi.1 p (Finset.mem_filter.mpr ⟨hp, not_lt.mp hpS⟩)
        q (Finset.mem_filter.mpr ⟨hq, not_lt.mp hqS⟩) pq
  have hh_fix : ∀ p ∈ F, p < S → h p = p := fun p _ hpS => if_pos hpS
  have hh_lt : ∀ p ∈ F, h p < S := by
    intro p hp
    by_cases hpS : p < S
    · simp only [h, if_pos hpS]; exact hpS
    · simp only [h, if_neg hpS]
      exact (hbounds p (Finset.mem_filter.mpr ⟨hp, not_lt.mp hpS⟩)).2
  have hfail : ∃ (ys : List Ω) (l : ℕ), (∀ y ∈ ys, y ∈ F) ∧ ¬ (Fct ys l ↔ Fct (ys.map h) l) := by
    by_contra hgood
    apply hno
    refine ⟨h, ⟨hh_mono, hh_fix, fun ys l hys => ?_⟩, hh_lt⟩
    by_contra hne
    exact hgood ⟨ys, l, hys, hne⟩
  obtain ⟨ys, l, hysF, hne_iff⟩ := hfail
  have hhas_low : ∃ y ∈ ys, y < S := by
    by_contra hall_high
    push Not at hall_high
    have hmap : ys.map h = ys.map h_hi :=
      List.map_congr_left fun y hy => if_neg (not_lt.mpr (hall_high y hy))
    have hsub : ∀ y ∈ ys, y ∈ Fhigh := fun y hy =>
      Finset.mem_filter.mpr ⟨hysF y hy, hall_high y hy⟩
    rw [hmap] at hne_iff
    exact hne_iff (ch_hi.2.2 ys l hsub)
  have hhas_high : ∃ y ∈ ys, S ≤ y := by
    by_contra hall_low
    push Not at hall_low
    have hmap : ys.map h = ys := by
      have h1 : ys.map h = ys.map id :=
        List.map_congr_left fun y hy => if_pos (hall_low y hy)
      simpa using h1
    rw [hmap] at hne_iff
    exact hne_iff Iff.rfl
  exact ⟨ys, l, hysF, hhas_low, hhas_high, hne_iff⟩

end ThresholdAndObstruction

/-! ### 5. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaSqAdd2 : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaPowOmegaSq : ONote := ONote.oadd oOmegaSq 1 ONote.zero
private def oOmegaPowOmegaSqEnd : ONote := ONote.oadd oOmegaSq 1 (ONote.oadd oTwo 1 oTwo)

theorem r1check_imagecore_stage_one_below_eps0 :
    endpoint oOmega = oOmegaAdd1 ∧
    endpoint oOmegaSq = oOmegaSqAdd2 ∧
    endpoint oOmegaPowOmegaSq = oOmegaPowOmegaSqEnd ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSq, by decide⟩ ⟨oOmegaPowOmegaSqEnd, by decide⟩ = true := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreStageOne

#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.next_mono
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.covers_of_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.coreI_not_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.next_not_covBy_of_lt
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.stageOneI_not_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.iterNext_eq_leastCoreI_iff_coreI
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.iterNext_eq_leastCoreI_iff_succ_eq
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.stageOneI_eq_leastCoreI_iff
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.stageOneI_eq_leastCoreI_iff_next_eq
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.iterNext_strictMono_or_stabilizes
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.coreI_isSuccLimit_ordinal
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.next_isSuccLimit_of_lt_ordinal
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.stageOneI_isSuccLimit_ordinal
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.leastCoreI_cof_eq_aleph0
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.exists_leastTopTypeParam
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.leastTopTypeParam_unique
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.Iio_next_eq_leastTopTypeParam
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.Iio_stageOneI_eq_leastTopType
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.stageOneI_eq_leastCoreI_iff_type_closed
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.signed_serial_reflection_next
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.signed_serial_reflection_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.covers_of_forall_lt_covers
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.stageOneI_eq_leastCoreI_iff_forall_covers
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.stageOneI_eq_leastCoreI_iff_forall_next_eq
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.exists_least_failing_param_succ_of_stageOneI_lt_leastCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.failing_witness_mem_threshold_and_high
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.exists_mixed_fact_mismatch_of_not_covers_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreStageOne.r1check_imagecore_stage_one_below_eps0
