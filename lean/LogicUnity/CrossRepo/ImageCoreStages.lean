import LogicUnity.CrossRepo.ImageCoreInvariant

/-! Stages of the core of the image system, and agreement between well-orders.

`Covers a b`: every finite set has a copy below `b` with the same facts, fixing its points
below `a`.  `next a` is the least `b ≥ a` with `Covers a b`.  A point is a core point exactly
when `next` fixes it (`next_eq_iff`), and the least core point above a given point is the
least upper bound of the iterates of `next` (`stage_core`).

`certifiable_iff`: two well-orders with bounded countable subsets certify the same patterns;
`cert_of_ordinal`: a certifiable pattern has a certificate among the points with countably
many predecessors. -/

namespace LogicUnity.CrossRepo.ImageCore

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.ImageInvariance

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

section Stages

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every finite set has a copy below `b` with the same facts, fixing its points below `a`. -/
def Covers (a b : Ω) : Prop := ∀ F : Finset Ω, ∃ h, Copy a F h ∧ ∀ p ∈ F, h p < b

theorem coreI_iff_covers (a : Ω) : CoreI a ↔ Covers a a := Iff.rfl

theorem Covers.mono_left {a a' b : Ω} (h : Covers a b) (le : a' ≤ a) : Covers a' b := by
  intro F
  obtain ⟨g, cg, lt⟩ := h F
  exact ⟨g, ⟨cg.1, fun p hp pa => cg.2.1 p hp (pa.trans_le le), cg.2.2⟩, lt⟩

theorem Covers.mono_right {a b b' : Ω} (h : Covers a b) (le : b ≤ b') : Covers a b' := by
  intro F
  obtain ⟨g, cg, lt⟩ := h F
  exact ⟨g, cg, fun p hp => (lt p hp).trans_le le⟩

open Classical in
/-- The next stage: the least `b ≥ a` below which every finite set has a copy fixing its
points below `a`. -/
noncomputable def next (a : Ω) : Ω :=
  if h : ∃ b, a ≤ b ∧ Covers a b then wellFounded_lt.min {b | a ≤ b ∧ Covers a b} h else a

theorem next_spec (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    a ≤ next a ∧ Covers a (next a) ∧ (Set.Iio (next a)).Countable ∧
      ∀ b, a ≤ b → Covers a b → next a ≤ b := by
  obtain ⟨b, ab, cb, cov⟩ := step reg ca
  have hex : ∃ b, a ≤ b ∧ Covers a b := ⟨b, ab.le, cov⟩
  have e : next a = wellFounded_lt.min {b | a ≤ b ∧ Covers a b} hex := by
    unfold next
    rw [dif_pos hex]
  have mem := wellFounded_lt.min_mem {b | a ≤ b ∧ Covers a b} hex
  rw [← e] at mem
  have least : ∀ b', a ≤ b' → Covers a b' → next a ≤ b' := fun b' h1 h2 => by
    rw [e]
    exact not_lt.mp (wellFounded_lt.not_lt_min {b | a ≤ b ∧ Covers a b}
      (show b' ∈ {b | a ≤ b ∧ Covers a b} from ⟨h1, h2⟩))
  exact ⟨mem.1, mem.2, cb.mono fun y hy => lt_of_lt_of_le hy (least b ab.le cov), least⟩

/-- **A point is a core point exactly when the stage map fixes it.** -/
theorem next_eq_iff (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    next a = a ↔ CoreI a := by
  obtain ⟨le, cov, -, least⟩ := next_spec reg ca
  constructor
  · intro e
    rw [e] at cov
    exact cov
  · intro core
    exact le_antisymm (least a le_rfl core) le

/-- **The least core point above `z` is the least upper bound of the stages from `z`.** -/
theorem stage_core (reg : Reg Ω) {z : Ω} (cz : (Set.Iio z).Countable) :
    ∃ c : Ω, (∀ n, next^[n] z ≤ c) ∧ (∀ y < c, ∃ n, y < next^[n] z) ∧ CoreI c ∧
      (Set.Iio c).Countable ∧ ∀ c', z ≤ c' → CoreI c' → c ≤ c' := by
  classical
  have cA : ∀ n, (Set.Iio (next^[n] z)).Countable := by
    intro n
    induction n with
    | zero => exact cz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (next_spec reg ih).2.2.1
  have leA : ∀ n, next^[n] z ≤ next^[n + 1] z := fun n => by
    rw [Function.iterate_succ_apply']
    exact (next_spec reg (cA n)).1
  have cov : ∀ n, Covers (next^[n] z) (next^[n + 1] z) := fun n => by
    rw [Function.iterate_succ_apply']
    exact (next_spec reg (cA n)).2.1
  have Amono : Monotone fun n => next^[n] z := monotone_nat_of_le_succ leA
  let U : Set Ω := {b | ∀ n, next^[n] z ≤ b}
  have ne : U.Nonempty := by
    obtain ⟨b, hb⟩ := reg (Set.range fun n => next^[n] z) (Set.countable_range _)
    exact ⟨b, fun n => (hb _ ⟨n, rfl⟩).le⟩
  have below : ∀ y < wellFounded_lt.min U ne, ∃ n, y < next^[n] z := by
    intro y hy
    have nu : y ∉ U := fun hU => wellFounded_lt.not_lt_min U hU hy
    simp only [U, Set.mem_setOf_eq, not_forall, not_le] at nu
    exact nu
  have upper : ∀ n, next^[n] z ≤ wellFounded_lt.min U ne := wellFounded_lt.min_mem U ne
  refine ⟨wellFounded_lt.min U ne, upper, below, fun F => ?_, ?_, fun c' zc core => ?_⟩
  · have bound : ∃ N, ∀ p ∈ F, p < wellFounded_lt.min U ne → p < next^[N] z := by
      induction F using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert q F _ ih =>
        obtain ⟨N, hN⟩ := ih
        by_cases qc : q < wellFounded_lt.min U ne
        · obtain ⟨n, hn⟩ := below q qc
          refine ⟨max N n, fun p hp pc => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact hn.trans_le (Amono (le_max_right N n))
          · exact (hN p hp pc).trans_le (Amono (le_max_left N n))
        · refine ⟨N, fun p hp pc => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact absurd pc qc
          · exact hN p hp pc
    obtain ⟨N, hN⟩ := bound
    obtain ⟨h, ch, lt⟩ := cov N F
    exact ⟨h, ⟨ch.1, fun p hp pc => ch.2.1 p hp (hN p hp pc), ch.2.2⟩,
      fun p hp => (lt p hp).trans_le (upper (N + 1))⟩
  · refine (Set.countable_iUnion fun n => cA n).mono fun y hy => ?_
    obtain ⟨n, hn⟩ := below y hy
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  · have all : ∀ n, next^[n] z ≤ c' := by
      intro n
      induction n with
      | zero => exact zc
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (next_spec reg (cA n)).2.2.2 c' ih (Covers.mono_left core ih)
    exact not_lt.mp (wellFounded_lt.not_lt_min U (show c' ∈ U from all))

end Stages

section Agreement

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.CrossRepo.ReflectionCertificates

/-- The position of a point, as an ordinal. -/
noncomputable def pos (x : Ω) : Ordinal.{u} := Ordinal.typein (α := Ω) (· < ·) x

theorem pos_mono : StrictMono (pos : Ω → Ordinal.{u}) :=
  fun _ _ h => (Ordinal.typein_lt_typein (· < ·)).mpr h

theorem pos_init (a : Ω) (p : Ordinal.{u}) (h : p < pos a) : p ∈ Set.range (pos : Ω → Ordinal.{u}) :=
  Ordinal.typein_surj (· < ·) (h.trans (Ordinal.typein_lt_type (· < ·) a))

/-- A certificate in `Ω` gives the certificate of its positions in the ordinals. -/
theorem cert_pos (reg : Reg Ω) {P : Pat} {θ : ℕ → Ω} (c : Cert (imageSystem Ω).toSys P θ) :
    Cert (imageSystem Ordinal.{u}).toSys P (fun i => pos (θ i)) := by
  refine ⟨fun i j ij top => pos_mono (c.mono i j ij top), fun r hr => ?_⟩
  have f := (fact_initial pos_mono pos_init (reg_nomax reg) _ _).mp (c.rows r hr)
  rw [List.map_map] at f
  exact f

/-- **A pattern certified in the ordinals is certified in `Ω`**, among the points with
countably many predecessors. -/
theorem cert_of_ordinal (reg : Reg Ω) {P : Pat} {θ : ℕ → Ordinal.{u}}
    (c : Cert (imageSystem Ordinal.{u}).toSys P θ) :
    ∃ θ' : ℕ → Ω, Cert (imageSystem Ω).toSys P θ' ∧ ∀ i, (Set.Iio (θ' i)).Countable := by
  classical
  obtain ⟨z⟩ : Nonempty Ω := by
    obtain ⟨b, -⟩ := reg ∅ Set.countable_empty
    exact ⟨b⟩
  obtain ⟨k, core, ck, -⟩ := exists_least_core reg_ordinal.{u}
  obtain ⟨θ₁, c₁, lt⟩ := cert_below core c
  have cnt : ∀ i, (Set.Iio (θ₁ i)).Countable := fun i =>
    ck.mono fun y hy => lt_trans hy (lt i)
  have rng : ∀ i, θ₁ i ∈ Set.range (pos : Ω → Ordinal.{u}) := fun i =>
    countable_mem_range pos_mono pos_init reg (cnt i)
  have e : ∀ i, pos (inv pos z (θ₁ i)) = θ₁ i := fun i => f_inv z (rng i)
  refine ⟨fun i => inv pos z (θ₁ i), ⟨fun i j ij top => ?_, fun r hr => ?_⟩, fun i => ?_⟩
  · apply pos_mono.lt_iff_lt.mp
    rw [e i, e j]
    exact c₁.mono i j ij top
  · refine (fact_initial pos_mono pos_init (reg_nomax reg) _ _).mpr ?_
    rw [List.map_map]
    have em : r.1.map (pos ∘ fun i => inv pos z (θ₁ i)) = r.1.map θ₁ :=
      List.map_congr_left fun i _ => e i
    rw [em]
    exact c₁.rows r hr
  · have ci : (pos '' Set.Iio (inv pos z (θ₁ i))).Countable :=
      (cnt i).mono (by
        rintro _ ⟨x, hx, rfl⟩
        have := pos_mono hx
        rwa [e i] at this)
    exact Set.countable_of_injective_of_countable_image pos_mono.injective.injOn ci

/-- **Agreement.** Two well-orders with bounded countable subsets certify the same
patterns. -/
theorem certifiable_iff {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ] (regΩ : Reg Ω)
    (regΛ : Reg Λ) (P : Pat) :
    (∃ θ : ℕ → Ω, Cert (imageSystem Ω).toSys P θ) ↔
      (∃ θ : ℕ → Λ, Cert (imageSystem Λ).toSys P θ) := by
  constructor
  · rintro ⟨θ, c⟩
    obtain ⟨θ', c', -⟩ := cert_of_ordinal regΛ (cert_pos regΩ c)
    exact ⟨θ', c'⟩
  · rintro ⟨θ, c⟩
    obtain ⟨θ', c', -⟩ := cert_of_ordinal regΩ (cert_pos regΛ c)
    exact ⟨θ', c'⟩

end Agreement

end LogicUnity.CrossRepo.ImageCore

#print axioms LogicUnity.CrossRepo.ImageCore.next_eq_iff
#print axioms LogicUnity.CrossRepo.ImageCore.stage_core
#print axioms LogicUnity.CrossRepo.ImageCore.cert_of_ordinal
#print axioms LogicUnity.CrossRepo.ImageCore.certifiable_iff
