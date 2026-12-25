import CfxBoth

/-!
# What order and moving maps can see at most

* `from_leastB`: each copy of a pattern of `mrb` is the image of the least copy under an embedding (`EmbB`) of ω^ω. `from_below`: **each finite tuple of points, in any α, is the image of a tuple
  below ω^ω under such an embedding.**
* `ceiling`: **take any property of m-tuples of ordinals that is kept and reflected by the embeddings `EmbB`.** (1) If it holds for some tuple, it holds for one below ω^ω. (2) It is given by a set of
  patterns with places: it holds for ρ iff ρ is such a part of a copy. So it depends only on a finite weak order of steps, the mark, and the places. `ceiling_scales`: the same for the patterns of
  `mrp`, without marks, if the property is kept and reflected by all `Scales`.
* `ceiling_level`: a level whose copies have this property gets nothing new from worlds above ω^ω: each pattern that occurs, occurs along ω^ω, and the points of least copies are below ω^ω.
* `inv_and`, …, `inv_easier`, `inv_tight`, `inv_fixed`, `inv_has`: which properties are of this kind.
-/

namespace LogicUnity.CrossRepo.MainBenchCfx
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos)
open LogicUnity.CrossRepo.MainMeasBoth (plc pl plc_succ pl_dl cast_strict)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe u v

variable {α β : Ordinal.{u}} {m : ℕ}

/-- **Each copy is the image of the least copy under an embedding of ω^ω.** -/
theorem from_leastB {D : Dbt} (G : GoodB D) {c : Fin D.1.1 → Iio α} (hc : CopyB D c) :
    ∃ (γ : Ordinal.{u}) (g : Iio (ω ^ (ω : Ordinal.{u})) → Iio γ), EmbB g ∧ ∀ i : Fin D.1.1, (g ⟨pl (expo D) i, pl_dl (expo D) i⟩ : Ordinal.{u}) = c i := by
  obtain ⟨l0, ε, S, K, M⟩ := (copyB_iff G c).mp hc
  -- the exponents, with 0 for 0
  obtain ⟨H, hH, H0, eH⟩ : ∃ H : ℕ → Ordinal.{u}, StrictMono H ∧ H 0 = 0 ∧ ∀ t < D.1.1 - 1, H ((expo D).getD t 0) = ε t := by
    cases mk : D.2 with
    | true =>
      obtain ⟨H, hH, eH⟩ := exists_exponents (rankOf_spec G.1) K
      refine ⟨H, hH, ?_, fun t ht => by rw [expo_get G ht, mk]; exact eH t ht⟩
      obtain ⟨s, hs, k⟩ := M.mp mk
      have : H 0 ≤ H ((rankOf D.1).getD s 0) := hH.monotone (Nat.zero_le _)
      rw [eH s hs, k] at this; exact nonpos_iff_eq_zero.mp this
    | false =>
      have pos (s : ℕ) (hs : s < D.1.1 - 1) : 1 + (ε s - 1) = ε s := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr fun q => by
        have := M.mpr ⟨s, hs, q⟩; rw [mk] at this; exact absurd this (by decide))
      obtain ⟨H, hH, eH⟩ := exists_exponents (rankOf_spec G.1) (ε := fun s => ε s - 1) fun s hs t ht => by
        rw [← K s hs t ht, ← add_le_add_iff_left (1 : Ordinal.{u}), pos s hs, pos t ht]
      refine ⟨fun n => Nat.casesOn n 0 fun n => 1 + H n, strictMono_nat_of_lt_succ fun n => ?_, rfl, fun t ht => ?_⟩
      · cases n with
        | zero => exact lt_of_lt_of_le one_pos le_self_add
        | succ n => exact (add_lt_add_iff_left _).mpr (hH (Nat.lt_succ_self n))
      · rw [expo_get G ht, mk]; change 1 + H _ = _
        rw [eH t ht, pos t ht]
  -- the first point
  obtain ⟨a, la, ha⟩ : ∃ a : Ordinal.{u}, Lz a ∧ ∀ h : 0 < D.1.1, a = c ⟨0, h⟩ := by
    by_cases h : 0 < D.1.1
    · exact ⟨c ⟨0, h⟩, l0 h, fun _ => rfl⟩
    · exact ⟨0, lz_zero, fun h' => absurd h' h⟩
  obtain ⟨γ, g, ⟨h, h1, h2⟩, val⟩ := exists_replace a hH
  have p0 : (0 : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := pw_pos _
  have g0 (q : 0 < ω ^ (ω : Ordinal.{u})) : (g ⟨0, q⟩ : Ordinal.{u}) = a := by have := val [] q; simpa [sm] using this
  refine ⟨γ, g, embB_of h1 h2 (fun q => by rw [g0]; exact la) fun one => ?_, fun i => ?_⟩
  · have e1 := h2 ⟨0, p0⟩ 0 (by simp)
    have e2 := val [0] (by simp [sm])
    have e : (⟨((⟨0, p0⟩ : Iio (ω ^ (ω : Ordinal.{u}))) : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}), by simp⟩ : Iio (ω ^ (ω : Ordinal.{u}))) = ⟨sm Nat.cast [0], by simp [sm]⟩ :=
      Subtype.ext (by simp [sm])
    rw [e, e2, g0, add_right_inj] at e1
    simp only [sm, add_zero, H0] at e1
    exact ((opow_right_inj one_lt_omega0).mp e1).symm
  · have key : ∀ i (hi : i < D.1.1), a + sm H ((expo D).take i) = c ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro hi; rw [ha hi]; simp [sm]
      | succ i ih =>
        intro hi
        have := plc_succ H (expo D) (show i < (expo D).length by rw [expo_length G]; omega)
        change sm H ((expo D).take (i+1)) = sm H ((expo D).take i) + _ at this
        rw [this, ← add_assoc, ih (by omega), S i hi, eH i (by omega)]
    exact (val ((expo D).take i) (pl_dl (expo D) i)).trans (key i i.2)

/-- Each finite tuple is part of a copy. -/
theorem hull_copyB (ρ : Fin m → Iio α) : ∃ (D : mrb.{u}.Pat) (c : Fin (mrb.size D) → Iio α) (s : Fin m → Fin (mrb.size D)), mrb.Copy D α c ∧ ρ = c ∘ s := by
  obtain ⟨D, c, G, hc, sub⟩ := exists_copyB (Set.finite_range ρ)
  choose s hs using fun i => sub ⟨i, rfl⟩
  exact ⟨⟨D, G⟩, c, s, hc, funext fun i => (hs i).symm⟩

/-- **Each finite tuple of points is the image of a tuple below ω^ω under an embedding.** -/
theorem from_below (ρ : Fin m → Iio α) : ∃ (γ : Ordinal.{u}) (g : Iio (ω ^ (ω : Ordinal.{u})) → Iio γ) (ρ' : Fin m → Iio (ω ^ (ω : Ordinal.{u}))), EmbB g ∧
    ∀ i, (g (ρ' i) : Ordinal.{u}) = ρ i := by
  obtain ⟨D, c, s, hc, rfl⟩ := hull_copyB ρ
  obtain ⟨γ, g, hg, H⟩ := from_leastB D.2 hc
  exact ⟨γ, g, fun i => ⟨pl (expo D.1) (s i).val, pl_dl _ _⟩, hg, fun i => H (s i)⟩

/-! ### Properties that the embeddings keep and reflect -/

/-- A property of m-tuples of points, in all worlds, that depends on the values only, and that the embeddings in E keep and reflect. -/
def Inv (E : ∀ {α β : Ordinal.{u}}, (Iio α → Iio β) → Prop) (R : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop) : Prop :=
  (∀ (α β : Ordinal.{u}) (ρ : Fin m → Iio α) (ρ' : Fin m → Iio β), (∀ i, (ρ i : Ordinal.{u}) = ρ' i) → (R α ρ ↔ R β ρ')) ∧
  ∀ (α β : Ordinal.{u}) (g : Iio α → Iio β), E g → ∀ ρ : Fin m → Iio α, R β (g ∘ ρ) ↔ R α ρ

/-- **The ceiling.** A property of m-tuples that the embeddings keep and reflect (1) holds for a tuple below ω^ω if it holds for any tuple, and (2) is given by a set of patterns with places. -/
theorem ceiling {R : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop} (H : Inv EmbB R) :
    (∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), R α ρ → ∃ ρ' : Fin m → Iio (ω ^ (ω : Ordinal.{u})), R _ ρ') ∧
    ∃ L : Set (Σ D : mrb.{u}.Pat, Fin m → Fin (mrb.size D)), ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α),
      R α ρ ↔ ∃ q ∈ L, ∃ c : Fin (mrb.size q.1) → Iio α, mrb.Copy q.1 α c ∧ ρ = c ∘ q.2 := by
  have same (D : mrb.{u}.Pat) (s : Fin m → Fin (mrb.size D)) {α : Ordinal.{u}} {c : Fin (mrb.size D) → Iio α} (hc : mrb.Copy D α c) :
      R α (c ∘ s) ↔ R (ω ^ (ω : Ordinal.{u})) fun i => ⟨pl (expo D.1) (s i).val, pl_dl _ _⟩ := by
    obtain ⟨γ, g, hg, K⟩ := from_leastB D.2 hc
    rw [← H.2 _ _ g hg]
    exact H.1 _ _ _ _ fun i => (K (s i)).symm
  constructor
  · intro α ρ h
    obtain ⟨D, c, s, hc, rfl⟩ := hull_copyB ρ
    exact ⟨_, (same D s hc).mp h⟩
  · refine ⟨{q | R (ω ^ (ω : Ordinal.{u})) fun i => ⟨pl (expo q.1.1) (q.2 i).val, pl_dl _ _⟩}, fun α ρ => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨D, c, s, hc, rfl⟩ := hull_copyB ρ
      exact ⟨⟨D, s⟩, (same D s hc).mp h, c, hc, rfl⟩
    · rintro ⟨⟨D, s⟩, q, c, hc, rfl⟩
      exact (same D s hc).mpr q

/-- The same for the patterns of `mrp`, without marks. -/
theorem ceiling_scales {R : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop} (H : Inv Scales R) :
    ∃ L : Set (Σ D : mrp.{u}.Pat, Fin m → Fin (mrp.size D)), ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α),
      R α ρ ↔ ∃ q ∈ L, ∃ c : Fin (mrp.size q.1) → Iio α, mrp.Copy q.1 α c ∧ ρ = c ∘ q.2 := by
  have same (D : mrp.{u}.Pat) (s : Fin m → Fin (mrp.size D)) {α : Ordinal.{u}} {c : Fin (mrp.size D) → Iio α} (hc : mrp.Copy D α c) :
      R α (c ∘ s) ↔ R (ω ^ (ω : Ordinal.{u})) fun i => ⟨pl (rankOf D.1) (s i).val, pl_dl _ _⟩ := by
    obtain ⟨γ, g, hg, K⟩ := from_least D.2 (rankOf_spec D.2) hc
    rw [← H.2 _ _ g hg]
    exact H.1 _ _ _ _ fun i => (K (s i)).symm
  refine ⟨{q | R (ω ^ (ω : Ordinal.{u})) fun i => ⟨pl (rankOf q.1.1) (q.2 i).val, pl_dl _ _⟩}, fun α ρ => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨D, c, s, hc, rfl, -⟩ := hull_copy ρ
    exact ⟨⟨D, s⟩, (same D s hc).mp h, c, hc, rfl⟩
  · rintro ⟨⟨D, s⟩, q, c, hc, rfl⟩
    exact (same D s hc).mpr q

/-- **A calculus of points along ordinals whose copies the embeddings keep and reflect gets nothing new above ω^ω**: each pattern that occurs, occurs along ω^ω, and all points of least copies are
below ω^ω. (`size`, `Copy`: any patterns.) -/
theorem ceiling_level {P : Type v} (size : P → ℕ) (Copy : ∀ (p : P) (α : Ordinal.{u}), (Fin (size p) → Iio α) → Prop) (H : ∀ p, Inv EmbB (Copy p)) (p : P) :
    ((∃ α c, Copy p α c) → ∃ c, Copy p (ω ^ (ω : Ordinal.{u})) c) ∧
    ∀ (α : Ordinal.{u}) (c : Fin (size p) → Iio α), Copy p α c → (∀ d, Copy p α d → c ≤ d) → ∀ i, (c i : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := by
  refine ⟨fun ⟨α, c, h⟩ => (ceiling (H p)).1 α c h, fun α c h l i => ?_⟩
  obtain ⟨d, hd⟩ := (ceiling (H p)).1 α c h
  by_cases k : α ≤ ω ^ (ω : Ordinal.{u})
  · exact (c i).2.trans_le k
  · have b (i) : (d i : Ordinal.{u}) < α := (d i).2.trans (not_le.mp k)
    exact (Subtype.coe_le_coe.mpr (l (fun i => ⟨d i, b i⟩) (((H p).1 _ _ d (fun i => ⟨d i, b i⟩) fun _ => rfl).mp hd) i)).trans_lt (d i).2

/-! ### Which properties are of this kind -/

section
variable {E : ∀ {α β : Ordinal.{u}}, (Iio α → Iio β) → Prop} {R R' : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop}

theorem Inv.of_scales (h : Inv Scales R) : Inv EmbB R := ⟨h.1, fun α β g hg => h.2 α β g hg.1⟩
theorem Inv.and (h : Inv E R) (h' : Inv E R') : Inv E fun α ρ => R α ρ ∧ R' α ρ :=
  ⟨fun α β ρ ρ' e => and_congr (h.1 α β ρ ρ' e) (h'.1 α β ρ ρ' e), fun α β g hg ρ => and_congr (h.2 α β g hg ρ) (h'.2 α β g hg ρ)⟩
theorem Inv.not (h : Inv E R) : Inv E fun α ρ => ¬ R α ρ :=
  ⟨fun α β ρ ρ' e => not_congr (h.1 α β ρ ρ' e), fun α β g hg ρ => not_congr (h.2 α β g hg ρ)⟩
theorem Inv.all {ι : Type v} {R : ι → ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop} (h : ∀ i, Inv E (R i)) : Inv E fun α ρ => ∀ i, R i α ρ :=
  ⟨fun α β ρ ρ' e => forall_congr' fun i => (h i).1 α β ρ ρ' e, fun α β g hg ρ => forall_congr' fun i => (h i).2 α β g hg ρ⟩
end

theorem inv_lt (i j : Fin m) : Inv Scales.{u} fun _ ρ => ρ i < ρ j :=
  ⟨fun α β ρ ρ' e => by change ρ i < ρ j ↔ ρ' i < ρ' j; rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, e, e], fun _ _ _ hg _ => (scales_strict hg).lt_iff_lt⟩

/-- Comparison of distances. -/
theorem inv_easier (i j k l : Fin m) : Inv Scales.{u} fun _ ρ => ρ i ≤ ρ j ∧ ρ k ≤ ρ l ∧ Easier (ρ i) (ρ j) (ρ k) (ρ l) := by
  have t {α : Ordinal.{u}} (x x' y y' : Iio α) : (x ≤ x' ∧ y ≤ y' ∧ Easier x x' y y') ↔ (x ≤ x' ∧ y ≤ y' ∧ (x' : Ordinal.{u}) - x ≤ y' - y) :=
    and_congr_right fun a => and_congr_right fun b => easier_iff a b
  refine ⟨fun α β ρ ρ' e => ?_, fun α β g hg ρ => ?_⟩
  · change (ρ i ≤ ρ j ∧ ρ k ≤ ρ l ∧ Easier (ρ i) (ρ j) (ρ k) (ρ l)) ↔ (ρ' i ≤ ρ' j ∧ ρ' k ≤ ρ' l ∧ Easier (ρ' i) (ρ' j) (ρ' k) (ρ' l))
    rw [t, t]; simp only [← Subtype.coe_le_coe, e]
  · change (g (ρ i) ≤ g (ρ j) ∧ g (ρ k) ≤ g (ρ l) ∧ Easier (g (ρ i)) (g (ρ j)) (g (ρ k)) (g (ρ l))) ↔ (ρ i ≤ ρ j ∧ ρ k ≤ ρ l ∧ Easier (ρ i) (ρ j) (ρ k) (ρ l))
    rw [t, t, (scales_strict hg).le_iff_le, (scales_strict hg).le_iff_le]
    exact and_congr_right fun a => and_congr_right fun b => (scales_dist hg a b).symm

/-- One stop between the points. -/
theorem inv_tight (i j : Fin m) : Inv Scales.{u} fun _ ρ => Tight (ρ i) (ρ j) := by
  refine ⟨fun α β ρ ρ' e => ?_, fun α β g hg ρ => ?_⟩
  · change Tight (ρ i) (ρ j) ↔ Tight (ρ' i) (ρ' j); rw [tight_iff, tight_iff, e, e]
  · change Tight (g (ρ i)) (g (ρ j)) ↔ Tight (ρ i) (ρ j)
    obtain ⟨D, c, G, hc, sub⟩ := exists_copy (Set.toFinite ({ρ i, ρ j} : Set (Iio α)))
    obtain ⟨a, ea⟩ := sub (Or.inl rfl); obtain ⟨b, eb⟩ := sub (Or.inr rfl)
    have hd := scales_copy hg G hc
    rw [← ea, ← eb]
    by_cases l : a < b
    · exact (hd.2.2 a b l).symm.trans (hc.2.2 a b l)
    · exact iff_of_false (fun h => l (hd.1.lt_iff_lt.mp h.1)) fun h => l (hc.1.lt_iff_lt.mp h.1)

/-- Finite partial maps between the points that belong to a mover. -/
theorem inv_has (G : Fin m → Fin m → Prop) : Inv Scales.{u} fun _ ρ => Has G ρ := by
  refine ⟨fun α β ρ ρ' e => ?_, fun α β g hg ρ => ?_⟩
  · change Has G ρ ↔ Has G ρ'; simp only [has_iff, e]
  · have := emb_moves (κ := {p : Fin m × Fin m // G p.1 p.2}) hg (fun k => ρ k.1.1) fun k => ρ k.1.2
    exact ⟨fun ⟨σ, a, b⟩ => (this.mpr ⟨σ, a, fun k => b _ _ k.2⟩).imp fun τ h => ⟨h.1, fun i j r => h.2 ⟨(i, j), r⟩⟩,
      fun ⟨σ, a, b⟩ => (this.mp ⟨σ, a, fun k => b _ _ k.2⟩).imp fun τ h => ⟨h.1, fun i j r => h.2 ⟨(i, j), r⟩⟩⟩

/-- 0 or a limit. -/
theorem inv_lz (i : Fin m) : Inv EmbB.{u} fun _ ρ => Lz (ρ i : Ordinal.{u}) :=
  ⟨fun α β ρ ρ' e => by change Lz (ρ i : Ordinal.{u}) ↔ Lz (ρ' i : Ordinal.{u}); rw [e], fun _ _ _ hg ρ => hg.2 (ρ i)⟩

/-- Embeddings go on by natural numbers. -/
theorem embB_add {g : Iio α → Iio β} (hg : EmbB g) : ∀ (n : ℕ) (z y : Iio α), (z : Ordinal.{u}) + n = y → (g z : Ordinal.{u}) + n = g y := by
  obtain ⟨⟨h, h1, h2⟩, hz⟩ := hg
  have s (z y : Iio α) (e : (z : Ordinal.{u}) + 1 = y) : (g z : Ordinal.{u}) + 1 = g y := by
    have r : (z : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}) < α := by rw [opow_zero, e]; exact y.2
    have ey : y = ⟨z + ω ^ (0 : Ordinal.{u}), r⟩ := Subtype.ext (by simpa using e.symm)
    have k := (not_congr (hz y)).mpr (by rw [← e]; simpa using not_lz_succ (z : Ordinal.{u}))
    rw [ey, h2, lz_step_iff, not_not] at k
    rw [ey, h2, k, opow_zero]
  intro n
  induction n with
  | zero => intro z y e; have : z = y := Subtype.ext (by simpa using e); simp [this]
  | succ n ih =>
    intro z y e
    have l : (z : Ordinal.{u}) + n < α := lt_of_le_of_lt (by rw [← e, Nat.cast_succ, ← add_assoc]; exact le_self_add) y.2
    rw [Nat.cast_succ, ← add_assoc, ih z ⟨z + n, l⟩ rfl]
    exact s _ y (by rw [← e, Nat.cast_succ, ← add_assoc])

/-- The points that are fixed with g y are the images of those that are fixed with y. -/
theorem embB_fixed {g : Iio α → Iio β} (hg : EmbB g) (y : Iio α) (z' : Iio β) : Fixed (g y) z' ↔ ∃ z, Fixed y z ∧ g z = z' := by
  constructor
  · intro f
    obtain ⟨n, hn⟩ := fixed_iff.mp f
    -- the last 0 or limit up to y
    obtain ⟨w, ⟨k, hk⟩, mn⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u})) {z | ∃ k : ℕ, z + k = y} ⟨y, 0, by simp⟩
    have lw : Lz w := fun v r e => by
      by_contra p
      refine mn v ⟨r + k, by rw [Nat.cast_add, ← add_assoc, e, hk]⟩ ?_
      rw [← e]; exact lt_add_of_pos_right _ (by exact_mod_cast Nat.pos_of_ne_zero p)
    have wl : w < α := (hk ▸ le_self_add : w ≤ y).trans_lt y.2
    have gw := embB_add hg k ⟨w, wl⟩ y hk
    rw [← gw] at hn
    by_cases nk : n ≤ k
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' nk
      have rl : w + r < α := lt_of_le_of_lt (by rw [← hk, Nat.cast_add, ← add_assoc]; exact le_self_add) y.2
      refine ⟨⟨w + r, rl⟩, fixed_iff.mpr ⟨n, by rw [← hk, Nat.cast_add, ← add_assoc]⟩, Subtype.ext ?_⟩
      rw [← embB_add hg r ⟨w, wl⟩ ⟨w + r, rl⟩ rfl]
      rw [Nat.cast_add, ← add_assoc] at hn
      exact le_antisymm ((Ordinal.add_le_add_iff_right n).mp hn.ge) ((Ordinal.add_le_add_iff_right n).mp hn.le)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_le nk)
      rw [Nat.cast_add, ← add_assoc] at hn
      have := (hg.2 ⟨w, wl⟩).mpr lw _ r (le_antisymm ((Ordinal.add_le_add_iff_right k).mp hn.le) ((Ordinal.add_le_add_iff_right k).mp hn.ge))
      omega
  · rintro ⟨z, f, rfl⟩
    obtain ⟨n, hn⟩ := fixed_iff.mp f
    exact fixed_iff.mpr ⟨n, embB_add hg n z y hn⟩

theorem inv_fixed (i j : Fin m) : Inv EmbB.{u} fun _ ρ => Fixed (ρ i) (ρ j) := by
  refine ⟨fun α β ρ ρ' e => ?_, fun α β g hg ρ => ?_⟩
  · change Fixed (ρ i) (ρ j) ↔ Fixed (ρ' i) (ρ' j); rw [fixed_iff, fixed_iff, e, e]
  · refine (embB_fixed hg (ρ i) _).trans ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨z, f, e⟩
    exact (scales_strict hg.1).injective e ▸ f

/-- **Also the second closure is of this kind.** -/
theorem inv_clF : Inv EmbB.{u} fun _ (ρ : Fin m → _) => ClF (Set.range ρ) := by
  refine ⟨fun α β ρ ρ' e => ?_, fun α β g hg ρ => ?_⟩
  · have t {α β : Ordinal.{u}} {ρ : Fin m → Iio α} {ρ' : Fin m → Iio β} (e : ∀ i, (ρ i : Ordinal.{u}) = ρ' i) (h : ClF (Set.range ρ)) : ClF (Set.range ρ') := by
      rintro _ ⟨i, rfl⟩ z f
      obtain ⟨n, hn⟩ := fixed_iff.mp f
      have l : (z : Ordinal.{u}) < α := lt_of_le_of_lt (by rw [e, ← hn]; exact le_self_add) (ρ i).2
      obtain ⟨j, hj⟩ := h _ ⟨i, rfl⟩ ⟨z, l⟩ (fixed_iff.mpr ⟨n, by rw [e]; exact hn⟩)
      exact ⟨j, Subtype.ext (by rw [← e, hj])⟩
    exact ⟨t e, t fun i => (e i).symm⟩
  · constructor
    · rintro h _ ⟨i, rfl⟩ z f
      obtain ⟨j, hj⟩ := h _ ⟨i, rfl⟩ (g z) ((embB_fixed hg _ _).mpr ⟨z, f, rfl⟩)
      exact ⟨j, (scales_strict hg.1).injective hj⟩
    · rintro h _ ⟨i, rfl⟩ z' f
      obtain ⟨z, f', rfl⟩ := (embB_fixed hg _ _).mp f
      obtain ⟨j, rfl⟩ := h _ ⟨i, rfl⟩ z f'
      exact ⟨j, rfl⟩

/-! ### A relation that is not of this kind -/

/-- z is the first point that can stay when x goes to y. -/
def Fst (x y z : Iio α) : Prop := IsLeast {z | x < z ∧ ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = y ∧ σ z = z} z

/-- From 0 to 1, the first point that can stay is ω. -/
theorem fst_om {x y z : Iio α} (hx : (x : Ordinal.{u}) = 0) (hy : (y : Ordinal.{u}) = 1) (a : ω < α) : Fst x y z ↔ (z : Ordinal.{u}) = ω := by
  have t (z : Iio α) : (x < z ∧ ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = y ∧ σ z = z) ↔ ω ≤ (z : Ordinal.{u}) := by
    constructor
    · rintro ⟨l, h⟩
      have := ((move_two l).mp h).2
      rw [hx, hy, Ordinal.sub_zero] at this
      by_contra q
      obtain ⟨n, hn⟩ := lt_omega0.mp (not_le.mp q)
      rw [hn] at this
      have : 1 + n ≤ n := by exact_mod_cast this
      omega
    · intro h
      have l : x < z := Subtype.coe_lt_coe.mp (by rw [hx]; exact omega0_pos.trans_le h)
      exact ⟨l, (move_two l).mpr ⟨by rw [hx]; exact zero_le, by rw [hx, hy, Ordinal.sub_zero, one_add_of_omega0_le h]⟩⟩
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm (h2 (show (⟨ω, a⟩ : Iio α) ∈ _ from (t _).mpr le_rfl)) ((t _).mp h1)
  · intro e
    exact ⟨(t z).mpr e.ge, fun w hw => Subtype.coe_le_coe.mp (e.trans_le ((t w).mp hw))⟩

/-- **`Fst` is not kept by the embeddings**: it sees that one exponent is the next one. -/
theorem fst_not_inv : ¬ Inv EmbB.{u} fun _ (ρ : Fin 3 → _) => Fst (ρ 0) (ρ 1) (ρ 2) := by
  intro H
  have hH : StrictMono fun n : ℕ => ((2 * n : ℕ) : Ordinal.{u}) := fun a b l => by
    change ((2 * a : ℕ) : Ordinal.{u}) < (2 * b : ℕ); exact_mod_cast Nat.mul_lt_mul_of_pos_left l two_pos
  obtain ⟨γ, g, hg, val⟩ := exists_replace 0 hH
  have lt (n : ℕ) : sm Nat.cast [n] < ω ^ (ω : Ordinal.{u}) := by
    simpa [sm] using (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 n)
  have p0 : sm Nat.cast [] < ω ^ (ω : Ordinal.{u}) := pw_pos _
  have v0 : (g ⟨sm Nat.cast [], p0⟩ : Ordinal.{u}) = 0 := by rw [val]; simp [sm]
  have v1 : (g ⟨sm Nat.cast [0], lt 0⟩ : Ordinal.{u}) = 1 := by rw [val]; simp [sm]
  have v2 : (g ⟨sm Nat.cast [1], lt 1⟩ : Ordinal.{u}) = ω ^ (2 : Ordinal.{u}) := by rw [val]; simp [sm]
  have E : EmbB g := by
    obtain ⟨h, h1, h2⟩ := hg
    refine embB_of h1 h2 (fun a => by change Lz (g ⟨sm Nat.cast [], p0⟩ : Ordinal.{u}); rw [v0]; exact lz_zero) fun one => ?_
    have e1 := h2 ⟨0, pw_pos _⟩ 0 (by simp)
    have e : (⟨((⟨0, pw_pos _⟩ : Iio (ω ^ (ω : Ordinal.{u}))) : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}), by simp⟩ : Iio (ω ^ (ω : Ordinal.{u}))) = ⟨sm Nat.cast [0], lt 0⟩ :=
      Subtype.ext (by simp [sm])
    have v0' : (g ⟨0, pw_pos _⟩ : Ordinal.{u}) = 0 := v0
    rw [e, v1, v0', zero_add] at e1
    exact (opow_right_inj one_lt_omega0).mp (by rw [opow_zero]; exact e1.symm)
  let ρ : Fin 3 → Iio (ω ^ (ω : Ordinal.{u})) := ![⟨sm Nat.cast [], p0⟩, ⟨sm Nat.cast [0], lt 0⟩, ⟨sm Nat.cast [1], lt 1⟩]
  have a : (ω : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := by simpa [sm] using lt 1
  have k : Fst (ρ 0) (ρ 1) (ρ 2) := (fst_om (by simp [ρ, sm]) (by simp [ρ, sm]) a).mpr (by simp [ρ, sm])
  have k' : Fst (g (ρ 0)) (g (ρ 1)) (g (ρ 2)) := (H.2 _ _ g E ρ).mpr k
  have w0 : (g (ρ 0) : Ordinal.{u}) = 0 := v0
  have w1 : (g (ρ 1) : Ordinal.{u}) = 1 := v1
  have w2 : (g (ρ 2) : Ordinal.{u}) = ω ^ (2 : Ordinal.{u}) := v2
  have big : (ω : Ordinal.{u}) < ω ^ (2 : Ordinal.{u}) := by
    conv_lhs => rw [← opow_one ω]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (by norm_num)
  have := (fst_om w0 w1 (big.trans (w2 ▸ (g (ρ 2)).2))).mp k'
  rw [w2] at this
  exact big.ne' this

#print axioms ceiling
#print axioms ceiling_scales
#print axioms ceiling_level
#print axioms from_below
#print axioms inv_easier
#print axioms inv_tight
#print axioms inv_has
#print axioms inv_clF
#print axioms fst_not_inv

end LogicUnity.CrossRepo.MainBenchCfx
