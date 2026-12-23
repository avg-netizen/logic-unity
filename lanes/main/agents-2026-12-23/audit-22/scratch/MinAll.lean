import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovProg

/-! audit-22: what the list `minCopies` is, along every infinite ordinal. If a pattern has a copy along ω, then along every α ≥ ω its minimal copies
are the same tuples of natural numbers; so one program lists them for all these α. -/
namespace Audit22
open Ordinal Set LogicUnity.CrossRepo.MainMeasMov LogicUnity.CrossRepo.MainMeasCalc
universe u w
variable {ι : Type w} {m : ℕ}

/-- A tuple of numbers as a tuple of indices below α. -/
noncomputable def up {α : Ordinal.{u}} (h : ω ≤ α) (s : Fin m → ℕ) (i : Fin m) : Iio α := ⟨s i, (natCast_lt_omega0 _).trans_le h⟩

theorem up_le {α : Ordinal.{u}} (h : ω ≤ α) {s t : Fin m → ℕ} : up h s ≤ up h t ↔ s ≤ t :=
  forall_congr' fun _ => by rw [← Subtype.coe_le_coe]; exact Nat.cast_le

/-- A copy along ω is a copy along α, and conversely for tuples of numbers. -/
theorem up_copy {α : Ordinal.{u}} (h : ω ≤ α) {G : ι → Fin m → Fin m → Prop} {s : Fin m → ℕ} :
    (StrictMono (up h s) ∧ Ext G (up h s)) ↔ StrictMono s ∧ Ext G s := by
  have st : StrictMono (up h s) ↔ StrictMono s :=
    forall₂_congr fun i j => imp_congr_right fun _ => by rw [← Subtype.coe_lt_coe]; exact Nat.cast_lt
  rw [st]
  refine and_congr_right fun hs => ?_
  rw [ext_iff (st.mpr hs), ext_nat]
  constructor
  · intro H a i j g i' j' g'
    refine ⟨hs.monotone (H a i j g).1, fun l => ?_⟩
    have := (H a i j g).2.2 i' j' g' (hs.le_iff_le.mp l)
    simp only [up] at this
    rw [← Ordinal.natCast_sub, ← Nat.cast_add] at this
    exact Nat.cast_le.mp this
  · intro H a i j g
    refine ⟨hs.le_iff_le.mp (H a i j g i j g).1, ?_, fun i' j' g' l => ?_⟩
    · exact (add_le_add_right (Ordinal.sub_le_self _ _) _).trans (nat_add_omega h _).le
    · simp only [up]
      rw [← Ordinal.natCast_sub, ← Nat.cast_add]
      exact Nat.cast_le.mpr ((H a i j g i' j' g').2 (hs.monotone l))

/-- **Below every copy along α lies a copy by numbers**, if there is a copy along ω at all. -/
theorem below {α : Ordinal.{u}} (h : ω ≤ α) {G : ι → Fin m → Fin m → Prop} (occ : ∃ s : Fin m → ℕ, StrictMono s ∧ Ext G s)
    {ρ : Fin m → Iio α} (hρ : StrictMono ρ) (E : Ext G ρ) : ∃ s : Fin m → ℕ, (StrictMono s ∧ Ext G s) ∧ up h s ≤ ρ := by
  classical
  obtain ⟨g, fix⟩ := nat_occurs_iff.mp occ
  have ex (i : Fin m) : ∃ k : ℕ, (ρ i : Ordinal.{u}) < ω → (ρ i : Ordinal.{u}) = k := by
    by_cases l : (ρ i : Ordinal.{u}) < ω
    · obtain ⟨k, hk⟩ := lt_omega0.mp l; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun k => absurd k l⟩
  choose k hk using ex
  let B : ℕ := (∑ i, k i) + 1
  have kB (i) : k i < B := Nat.lt_succ_of_le (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let s (i : Fin m) : ℕ := if (ρ i : Ordinal.{u}) < ω then k i else B * 2 ^ (i : ℕ)
  have sf {i} (l : (ρ i : Ordinal.{u}) < ω) : s i = k i := if_pos l
  have si {i} (l : ¬ (ρ i : Ordinal.{u}) < ω) : s i = B * 2 ^ (i : ℕ) := if_neg l
  have p2 (n : ℕ) : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have sB (i) : s i ≤ B * 2 ^ (i : ℕ) := by
    by_cases l : (ρ i : Ordinal.{u}) < ω
    · rw [sf l]; exact (kB i).le.trans (Nat.le_mul_of_pos_right _ (p2 _))
    · exact (si l).le
  have half {i j : Fin m} (l : i < j) : 2 * (B * 2 ^ (i : ℕ)) ≤ B * 2 ^ (j : ℕ) := by
    have : 2 ^ ((i : ℕ) + 1) ≤ 2 ^ (j : ℕ) := Nat.pow_le_pow_right (by norm_num) l
    calc 2 * (B * 2 ^ (i : ℕ)) = B * 2 ^ ((i : ℕ) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have pos : 0 < B := Nat.succ_pos _
  have hs : StrictMono s := by
    intro i j l
    have r : (ρ i : Ordinal.{u}) < ρ j := hρ l
    by_cases b : (ρ j : Ordinal.{u}) < ω
    · have a := r.trans b
      rw [sf a, sf b]
      rw [hk i a, hk j b] at r
      exact Nat.cast_lt.mp r
    · rw [si b]
      have := half l; have := sB i
      have : 0 < B * 2 ^ (i : ℕ) := Nat.mul_pos pos (p2 _)
      omega
  refine ⟨s, ⟨hs, ext_nat.mpr fun a i j e i' j' e' => ⟨hs.monotone (g a i j e).1, fun l => ?_⟩⟩, fun i => ?_⟩
  · have l0 := hs.le_iff_le.mp l
    clear l
    rcases l0.lt_or_eq with l | rfl
    · have lj := ((g a i j e).2 i' j' e').mp l
      by_cases b : (ρ j' : Ordinal.{u}) < ω
      · have H := ((ext_iff hρ).mp E a i j e).2.2 i' j' e' l.le
        have fi' : (ρ i' : Ordinal.{u}) < ω := lt_of_le_of_lt (hρ.monotone (g a i' j' e').1) b
        have fi : (ρ i : Ordinal.{u}) < ω := lt_of_le_of_lt (hρ.monotone l.le) fi'
        have fj : (ρ j : Ordinal.{u}) < ω := lt_of_le_of_lt (hρ.monotone lj.le) b
        rw [hk _ b, hk _ fi', hk _ fi, hk _ fj, ← Ordinal.natCast_sub, ← Nat.cast_add] at H
        simp only [sf b, sf fi', sf fi, sf fj]
        exact Nat.cast_le.mp H
      · rcases (g a i' j' e').1.lt_or_eq with l' | rfl
        · simp only []
          rw [si b]
          let t := max i' j
          have lt : t < j' := max_lt l' lj
          have h1 : s i' ≤ B * 2 ^ (t : ℕ) := (hs.monotone (le_max_left i' j)).trans (sB t)
          have h2 : s j ≤ B * 2 ^ (t : ℕ) := (hs.monotone (le_max_right i' j)).trans (sB t)
          have := half lt
          omega
        · obtain rfl := fix a i j i' e e' l
          have := hs l
          simp only []
          omega
    · have : j = j' := le_antisymm (not_lt.mp fun c => lt_irrefl _ (((g a i j' e').2 i j e).mpr c))
        (not_lt.mp fun c => lt_irrefl _ (((g a i j e).2 i j' e').mpr c))
      subst this
      simp
  · rw [← Subtype.coe_le_coe]
    change ((s i : ℕ) : Ordinal.{u}) ≤ ρ i
    by_cases l : (ρ i : Ordinal.{u}) < ω
    · rw [sf l, ← hk i l]
    · exact (natCast_lt_omega0 _).le.trans (not_lt.mp l)

/-- **The minimal copies do not depend on the index order**: for a pattern with a copy along ω, the minimal copies along every α ≥ ω are those along ω. -/
theorem minimal_same {α : Ordinal.{u}} (h : ω ≤ α) {G : ι → Fin m → Fin m → Prop} (occ : ∃ s : Fin m → ℕ, StrictMono s ∧ Ext G s)
    (ρ : Fin m → Iio α) : Minimal (fun ρ => StrictMono ρ ∧ Ext G ρ) ρ ↔
      ∃ s : Fin m → ℕ, ρ = up h s ∧ Minimal (fun s : Fin m → ℕ => StrictMono s ∧ Ext G s) s := by
  constructor
  · intro M
    obtain ⟨s, c, le⟩ := below h occ M.prop.1 M.prop.2
    have e : ρ = up h s := le_antisymm (M.le_of_le ((up_copy h).mpr c) le) le
    refine ⟨s, e, c, fun t ct l => ?_⟩
    have := M.le_of_le ((up_copy h).mpr ct) (e ▸ (up_le h).mpr l)
    rw [e] at this
    exact (up_le h).mp this
  · rintro ⟨s, rfl, M⟩
    refine ⟨(up_copy h).mpr M.prop, fun ρ' c l => ?_⟩
    obtain ⟨t, ct, lt⟩ := below h occ c.1 c.2
    exact ((up_le h).mpr (M.le_of_le ct ((up_le h).mp (lt.trans l)))).trans lt

/-- So `minCopies` lists all minimal copies along every α ≥ ω, for patterns that occur along ω. -/
theorem list_same {α : Ordinal.{u}} (h : ω ≤ α) (D : Data) (occ : Occurs D) (ρ : Fin D.1 → Iio α) :
    Minimal (fun ρ => StrictMono ρ ∧ Ext (rel D) ρ) ρ ↔ ∃ s : Fin D.1 → ℕ, ρ = up h s ∧ List.ofFn s ∈ minCopies D := by
  rw [minimal_same h ((occurs_iff_copy D).mp occ)]
  refine exists_congr fun s => and_congr_right fun _ => ⟨fun M => (minCopies_iff D _).mpr ⟨s, rfl, M⟩, fun H => ?_⟩
  obtain ⟨t, e, M⟩ := (minCopies_iff D _).mp H
  rwa [List.ofFn_injective e]

/-- The list is empty exactly if there is no copy along ω. -/
theorem list_empty (D : Data) : minCopies D = [] ↔ ¬ Occurs D := by
  rw [occurs_iff_copy]
  constructor
  · rintro e ⟨ρ, hρ, E⟩
    obtain ⟨ρ', -, H⟩ := minCopies_below D ρ hρ E
    rw [e] at H; exact List.not_mem_nil H
  · intro no
    refine List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_
    obtain ⟨ρ, -, M⟩ := (minCopies_iff D v).mp hv
    exact no ⟨ρ, M.prop⟩
end Audit22
#print axioms Audit22.list_same
#print axioms Audit22.list_empty
