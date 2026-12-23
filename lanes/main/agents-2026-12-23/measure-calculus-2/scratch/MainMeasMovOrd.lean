import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcMove

/-!
# Patterns with movers along well-orders

`Ext G ρ`: the seeds stand at the indices ρ, and every partial map G a between them is part of an increasing map
of the index order into itself. `moves_iff` reduces the patterns of `RoadCrossRootMainMeasCalcMove` to this.
Index orders are the ordinals α, as `Iio α`.

* `ext_iff`: `Ext` in terms of ordinal arithmetic: no seed moves down, no gap shrinks, no end piece shrinks.
* `along_mono`: a pattern that occurs along α occurs along every larger ordinal.
* `along_pow`: a pattern with r + 1 seeds that occurs at all occurs along ω^r. `threshold`: it has a least α.
* `tower_iff`: a pattern with r + 2 seeds that occurs along α iff ω^r < α. `double_iff`: one mover on five
  seeds that occurs along α iff ω·2 ≤ α.
* `minimal_finite`: along every well-order there are finitely many minimal copies, and one below each copy.
-/

namespace LogicUnity.CrossRepo.MainMeasMov
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainMeasCalc

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

variable {ι : Type w} {n m : ℕ}

/-- The seeds stand at ρ and every mover extends to an increasing map of the indices. -/
def Ext {I : Type v} [Preorder I] (G : ι → Fin m → Fin m → Prop) (ρ : Fin m → I) : Prop :=
  ∀ a, ∃ σ : I → I, StrictMono σ ∧ ∀ i j, G a i j → σ (ρ i) = ρ j

/-- No seed moves down, and the order of the seeds is kept. -/
def Good (G : ι → Fin m → Fin m → Prop) : Prop :=
  ∀ a i j, G a i j → i ≤ j ∧ ∀ i' j', G a i' j' → (i < i' ↔ j < j')

/-! ### From points to seeds -/

/-- A mover on points as a relation between the seeds. -/
def onSeeds {θ : Cardinal.{u}} (o : Fin n → Pos θ (Fin m)) (R : ι → Fin n → Fin n → Prop) (a : ι)
    (i j : Fin m) : Prop := ∃ x y, R a x y ∧ idx (o x) = some i ∧ idx (o y) = some j

/-- **Only the seeds matter**: a copy with movers is a copy of the seeds with movers, if the movers keep the
constants and the distances. -/
theorem moves_iff {θ : Cardinal.{u}} {I : Type v} [LinearOrder I] (o : Fin n → Pos θ (Fin m))
    (R : ι → Fin n → Fin n → Prop) (ρ : Fin m → I) :
    Moves (move ρ ∘ o) R ↔ (∀ a x y, R a x y → lab (o x) = lab (o y)) ∧ Ext (onSeeds o R) ρ := by
  constructor
  · intro M
    refine ⟨fun a x y h => ?_, fun a => ?_⟩
    · obtain ⟨σ, -, H⟩ := M a
      have := congrArg lab (H x y h)
      simpa only [Function.comp, lab_move] using this
    · obtain ⟨σ, hσ, H⟩ := M a
      refine ⟨σ, hσ, ?_⟩
      rintro i j ⟨x, y, h, h1, h2⟩
      have := congrArg idx (H x y h)
      simp only [Function.comp, idx_move, h1, h2, Option.map_some] at this
      exact Option.some.inj this
  · rintro ⟨L, E⟩ a
    obtain ⟨σ, hσ, H⟩ := E a
    refine ⟨σ, hσ, fun x y h => ?_⟩
    have L := L a x y h
    refine pos_ext ?_ (by simp only [Function.comp, lab_move, L])
    simp only [Function.comp, idx_move]
    cases h1 : idx (o x) with
    | none => rw [lab_none.mpr (L ▸ lab_none.mp h1)]; rfl
    | some i =>
      cases h2 : idx (o y) with
      | none =>
        have := lab_none.mpr (L.symm ▸ lab_none.mp h2)
        rw [h1] at this
        exact absurd this (Option.some_ne_none i)
      | some j => exact congrArg some (H i j ⟨x, y, h, h1, h2⟩)

theorem Ext.good {I : Type v} [LinearOrder I] [WellFoundedLT I] {G : ι → Fin m → Fin m → Prop} {ρ : Fin m → I}
    (hρ : StrictMono ρ) (E : Ext G ρ) : Good G := by
  intro a i j h
  obtain ⟨σ, hσ, H⟩ := E a
  refine ⟨hρ.le_iff_le.mp (H i j h ▸ hσ.le_apply), fun i' j' h' => ?_⟩
  rw [← hρ.lt_iff_lt, ← hσ.lt_iff_lt, H _ _ h, H _ _ h', hρ.lt_iff_lt]

/-! ### Extending a finite map of an ordinal -/

theorem sub_strict {x a b : Ordinal.{u}} (h : x ≤ a) (l : a < b) : a - x < b - x := by
  rw [← add_lt_add_iff_left x, Ordinal.add_sub_cancel_of_le h, Ordinal.add_sub_cancel_of_le (h.trans l.le)]
  exact l

/-- **Finitely many pairs belong to one increasing map of α into α** iff no pair goes down, no gap shrinks,
and no end piece shrinks. -/
theorem extend_iff {α : Ordinal.{u}} {κ : Type v} [Finite κ] (x y : κ → Iio α) :
    (∃ σ : Iio α → Iio α, StrictMono σ ∧ ∀ c, σ (x c) = y c) ↔
      ∀ c, x c ≤ y c ∧ (y c : Ordinal.{u}) + (α - x c) ≤ α ∧
        ∀ c', x c ≤ x c' → (y c : Ordinal.{u}) + (x c' - x c) ≤ y c' := by
  constructor
  · rintro ⟨σ, hσ, H⟩ c
    have step : ∀ δ (h : (x c : Ordinal.{u}) + δ < α), (y c : Ordinal.{u}) + δ ≤ σ ⟨x c + δ, h⟩ := by
      intro δ
      induction δ using WellFoundedLT.induction with
      | ind δ ih =>
        intro h
        refine le_of_forall_lt fun d hd => ?_
        by_cases l : d < y c
        · refine l.trans_le ?_
          rw [← H c]
          exact Subtype.coe_le_coe.mpr (hσ.monotone (Subtype.coe_le_coe.mp le_self_add))
        · have l := not_lt.mp l
          have e := Ordinal.add_sub_cancel_of_le l
          have lt : d - y c < δ := by rw [← e] at hd; exact (add_lt_add_iff_left _).mp hd
          have h' := ((add_lt_add_iff_left (x c : Ordinal.{u})).mpr lt).trans h
          have := ih _ lt h'
          rw [e] at this
          exact this.trans_lt (Subtype.coe_lt_coe.mpr (hσ (Subtype.coe_lt_coe.mp
            ((add_lt_add_iff_left (x c : Ordinal.{u})).mpr lt))))
    refine ⟨H c ▸ hσ.le_apply, ?_, fun c' h => ?_⟩
    · refine le_of_forall_lt fun d hd => ?_
      by_cases l : d < y c
      · exact l.trans (y c).2
      · have e := Ordinal.add_sub_cancel_of_le (not_lt.mp l)
        have lt : d - y c < α - x c := by rw [← e] at hd; exact (add_lt_add_iff_left _).mp hd
        have h' : (x c : Ordinal.{u}) + (d - y c) < α := by
          have := (add_lt_add_iff_left (x c : Ordinal.{u})).mpr lt
          rwa [Ordinal.add_sub_cancel_of_le (x c).2.le] at this
        have := step _ h'
        rw [e] at this
        exact this.trans_lt (σ _).2
    · have e : (x c : Ordinal.{u}) + (x c' - x c) = x c' := Ordinal.add_sub_cancel_of_le h
      have := step (x c' - x c) (by rw [e]; exact (x c').2)
      have e' : (⟨x c + (x c' - x c), by rw [e]; exact (x c').2⟩ : Iio α) = x c' := Subtype.ext e
      rwa [e', H c'] at this
  · intro H
    classical
    have := Fintype.ofFinite κ
    let T (β : Ordinal.{u}) (c : κ) : Ordinal.{u} := if (x c : Ordinal.{u}) ≤ β then y c + (β - x c) else 0
    let s (β : Ordinal.{u}) : Ordinal.{u} := max β (Finset.univ.sup (T β))
    have ge (β : Ordinal.{u}) (c : κ) : T β c ≤ s β := le_max_of_le_right (Finset.le_sup (Finset.mem_univ c))
    have lt (β γ : Ordinal.{u}) (l : β < γ) (b : Ordinal.{u}) (lb : β < b) (hb : ∀ c, x c ≤ β →
        (y c : Ordinal.{u}) + (γ - x c) ≤ b) : s β < b := by
      refine max_lt lb ((Finset.sup_lt_iff (lt_of_le_of_lt zero_le lb)).mpr fun c _ => ?_)
      by_cases k : (x c : Ordinal.{u}) ≤ β
      · simp only [T, if_pos k]
        exact ((add_lt_add_iff_left _).mpr (sub_strict k l)).trans_le (hb c k)
      · simp only [T, if_neg k]
        exact lt_of_le_of_lt zero_le lb
    refine ⟨fun β => ⟨s β, lt β α β.2 α β.2 fun c _ => (H c).2.1⟩, fun β γ l => ?_, fun c => Subtype.ext ?_⟩
    · change s β < s γ
      refine lt β γ l _ (lt_of_lt_of_le l (le_max_left _ _)) fun c k => ?_
      have := ge γ c
      simp only [T, if_pos (k.trans (show (β : Ordinal.{u}) < γ from l).le)] at this
      exact this
    · refine le_antisymm (max_le (H c).1 (Finset.sup_le fun c' _ => ?_)) ?_
      · by_cases k : (x c' : Ordinal.{u}) ≤ x c
        · simp only [T, if_pos k]; exact (H c').2.2 c k
        · simp only [T, if_neg k]; exact zero_le
      · have := ge (x c) c
        simp only [T, le_refl, if_true, Ordinal.sub_self, add_zero] at this
        exact this

/-- `Ext` along an ordinal. -/
theorem ext_iff {α : Ordinal.{u}} {G : ι → Fin m → Fin m → Prop} {ρ : Fin m → Iio α} (hρ : StrictMono ρ) :
    Ext G ρ ↔ ∀ a i j, G a i j → i ≤ j ∧ (ρ j : Ordinal.{u}) + (α - ρ i) ≤ α ∧
      ∀ i' j', G a i' j' → i ≤ i' → (ρ j : Ordinal.{u}) + (ρ i' - ρ i) ≤ ρ j' := by
  refine forall_congr' fun a => ?_
  have := extend_iff (κ := {p : Fin m × Fin m // G a p.1 p.2}) (fun c => ρ c.1.1) (fun c => ρ c.1.2)
  constructor
  · rintro ⟨σ, hσ, H⟩ i j h
    obtain ⟨h1, h2, h3⟩ := this.mp ⟨σ, hσ, fun c => H _ _ c.2⟩ ⟨(i, j), h⟩
    exact ⟨hρ.le_iff_le.mp h1, h2, fun i' j' h' l => h3 ⟨(i', j'), h'⟩ (hρ.monotone l)⟩
  · intro H
    obtain ⟨σ, hσ, K⟩ := this.mpr fun c => ⟨hρ.monotone (H _ _ c.2).1, (H _ _ c.2).2.1,
      fun c' l => (H _ _ c.2).2.2 _ _ c'.2 (hρ.le_iff_le.mp l)⟩
    exact ⟨σ, hσ, fun i j h => K ⟨(i, j), h⟩⟩

/-! ### Which ordinals carry a copy -/

/-- The seeds with the movers G have a copy along α. -/
def Along (α : Ordinal.{u}) (G : ι → Fin m → Fin m → Prop) : Prop :=
  ∃ ρ : Fin m → Iio α, StrictMono ρ ∧ Ext G ρ

/-- The same with ordinals in place of elements of `Iio α`. -/
theorem along_iff {α : Ordinal.{u}} {G : ι → Fin m → Fin m → Prop} : Along α G ↔
    ∃ ρ : Fin m → Ordinal.{u}, StrictMono ρ ∧ (∀ i, ρ i < α) ∧ ∀ a i j, G a i j → i ≤ j ∧
      ρ j + (α - ρ i) ≤ α ∧ ∀ i' j', G a i' j' → i ≤ i' → ρ j + (ρ i' - ρ i) ≤ ρ j' :=
  ⟨fun ⟨ρ, hρ, E⟩ => ⟨fun i => ρ i, fun _ _ l => hρ l, fun i => (ρ i).2, (ext_iff hρ).mp E⟩,
    fun ⟨ρ, hρ, b, E⟩ => ⟨fun i => ⟨ρ i, b i⟩, fun _ _ l => hρ l, (ext_iff fun _ _ l => hρ l).mpr E⟩⟩

/-- **A longer index order carries at least as many patterns.** -/
theorem along_mono {α β : Ordinal.{u}} {G : ι → Fin m → Fin m → Prop} (l : α ≤ β) (h : Along α G) : Along β G := by
  obtain ⟨ρ, hρ, b, E⟩ := along_iff.mp h
  refine along_iff.mpr ⟨ρ, hρ, fun i => (b i).trans_le l, fun a i j g => ⟨(E a i j g).1, ?_, (E a i j g).2.2⟩⟩
  have e : β - ρ i = (α - ρ i) + (β - α) := by
    refine add_left_cancel (a := ρ i) ?_
    rw [← add_assoc, Ordinal.add_sub_cancel_of_le (b i).le, Ordinal.add_sub_cancel_of_le l,
      Ordinal.add_sub_cancel_of_le ((b i).le.trans l)]
  rw [e, ← add_assoc]
  exact (add_le_add_left (E a i j g).2.1 _).trans (Ordinal.add_sub_cancel_of_le l).le

theorem Along.good {α : Ordinal.{u}} {G : ι → Fin m → Fin m → Prop} (h : Along α G) : Good G := by
  obtain ⟨ρ, hρ, E⟩ := h
  exact E.good hρ

theorem W_le {k l : ℕ} (h : k ≤ l) : W.{u} k ≤ W l :=
  Subtype.coe_le_coe.mpr (wd_strict.monotone h : wd k ≤ wd l)

/-- The indices 0, 1, ω, ω², … -/
noncomputable def spread (i : ℕ) : Ordinal.{u} := if i = 0 then 0 else W (i - 1)

theorem spread_succ (i : ℕ) : spread.{u} (i+1) = W i := by simp [spread]

theorem spread_strict : StrictMono spread.{u} := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [spread_succ]
  cases i with
  | zero => simp [spread, W]
  | succ i => rw [spread_succ]; exact W_strict (Nat.lt_succ_self i)

theorem spread_lt {i r : ℕ} (h : i ≤ r) : spread.{u} i < W r := by
  rw [← spread_succ]; exact spread_strict (Nat.lt_succ_of_le h)

theorem spread_add {i j k : ℕ} (h : i < k) (h' : j ≤ k) : spread.{u} i + spread j ≤ spread k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
  refine (add_le_add_right (spread_strict.monotone h') _).trans ?_
  rw [Nat.succ_eq_add_one, spread_succ]
  exact (absorb (spread_lt (Nat.le_of_lt_succ h)) le_rfl).le

/-- **r + 1 seeds need at most ω^r.** -/
theorem along_pow {r : ℕ} {G : ι → Fin m → Fin m → Prop} (hm : m ≤ r + 1) (g : Good G) :
    Along (W.{u} r) G := by
  have b (i : Fin m) : spread.{u} i < W r := spread_lt (by omega)
  refine along_iff.mpr ⟨fun i => spread i, fun _ _ l => spread_strict l, b, fun a i j h =>
    ⟨(g a i j h).1, ?_, fun i' j' h' l => ?_⟩⟩
  · exact ((add_le_add_right (Ordinal.sub_le_self _ _) _).trans (absorb (b j) le_rfl).le)
  · rcases l.lt_or_eq with l | rfl
    · refine (add_le_add_right (Ordinal.sub_le_self _ _) _).trans ?_
      exact spread_add (((g a i j h).2 i' j' h').mp l) ((g a i' j' h').1)
    · rw [Ordinal.sub_self, add_zero]
      exact spread_strict.monotone (not_lt.mp fun c => lt_irrefl i (((g a i j' h').2 i j h).mpr c))

/-- **The least index order.** A pattern of r + 1 seeds that occurs along some well-order has a least ordinal
along which it occurs, at most ω^r, and occurs along all larger ones. -/
theorem threshold {r : ℕ} {G : ι → Fin m → Fin m → Prop} (hm : m ≤ r + 1) (g : Good G) :
    ∃ o ≤ W.{u} r, ∀ α, Along α G ↔ o ≤ α := by
  let S : Set Ordinal.{u} := {α | Along α G}
  have ne : S.Nonempty := ⟨_, along_pow hm g⟩
  exact ⟨sInf S, csInf_le' (along_pow hm g), fun α => ⟨fun h => csInf_le' h, fun l => along_mono l (csInf_mem ne)⟩⟩

/-- Finite index orders carry only movers that move nothing. -/
theorem omega_le {α : Ordinal.{u}} {G : ι → Fin m → Fin m → Prop} (h : Along α G) {a : ι} {i j : Fin m}
    (g : G a i j) (ne : i ≠ j) : ω ≤ α := by
  obtain ⟨ρ, hρ, b, E⟩ := along_iff.mp h
  obtain ⟨le, t, -⟩ := E a i j g
  have lt := hρ (lt_of_le_of_ne le ne)
  have e : ρ i + ((ρ j - ρ i) + (α - ρ i)) ≤ ρ i + (α - ρ i) := by
    rw [← add_assoc, Ordinal.add_sub_cancel_of_le lt.le, Ordinal.add_sub_cancel_of_le (b i).le]; exact t
  have := add_le_right_iff_mul_omega0_le.mp ((add_le_add_iff_left _).mp e)
  refine le_trans ?_ (this.trans (Ordinal.sub_le_self _ _))
  exact Ordinal.le_mul_right _ (pos_iff_ne_zero.mpr fun z => absurd lt (not_lt.mpr (Ordinal.sub_eq_zero_iff_le.mp z)))

/-! ### Every power of ω is needed -/

/-- r + 2 seeds; for each a < r a mover with 0 ↦ a + 1 and a + 2 ↦ a + 2. -/
def tower (r : ℕ) (a : Fin r) (i j : Fin (r+2)) : Prop :=
  (i.val = 0 ∧ j.val = a.val + 1) ∨ (i.val = a.val + 2 ∧ j.val = a.val + 2)

/-- **`tower r` occurs along α iff ω^r < α.** -/
theorem tower_iff (r : ℕ) (α : Ordinal.{u}) : Along α (tower r) ↔ W r < α := by
  constructor
  · intro h
    obtain ⟨ρ, hρ, b, E⟩ := along_iff.mp h
    have key : ∀ i (hi : i ≤ r), ρ ⟨0, by omega⟩ + W i ≤ ρ ⟨i+1, by omega⟩ := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [W, pow_zero, ← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt (hρ (Fin.mk_lt_mk.mpr Nat.zero_lt_one))
      | succ i ih =>
        intro hi
        have c := (E ⟨i, hi⟩ ⟨0, by omega⟩ ⟨i+1, by omega⟩ (.inl ⟨rfl, rfl⟩)).2.2 ⟨i+2, by omega⟩ ⟨i+2, by omega⟩
          (.inr ⟨rfl, rfl⟩) (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have l : ρ ⟨0, by omega⟩ ≤ ρ ⟨i+2, by omega⟩ := hρ.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have e := Ordinal.add_sub_cancel_of_le l
        have c := (add_le_add_left (ih (by omega)) _).trans c
        rw [add_assoc] at c
        have := add_le_right_iff_mul_omega0_le.mp ((add_le_add_iff_left _).mp (c.trans e.ge))
        refine le_trans ?_ e.le
        rw [W, pow_succ]
        exact (add_le_add_iff_left _).mpr this
    exact (le_add_self.trans (key r le_rfl)).trans_lt (b _)
  · intro h
    have b (i : Fin (r+2)) : spread.{u} i < α := lt_of_le_of_lt (by
      rw [← spread_succ]; exact spread_strict.monotone (by omega)) h
    refine along_iff.mpr ⟨fun i => spread i, fun _ _ l => spread_strict l, b, ?_⟩
    rintro a i j g
    have ha := a.2
    refine ⟨Fin.le_def.mpr (by rcases g with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega), ?_, fun i' j' g' l => ?_⟩
    · rcases g with ⟨e, e'⟩ | ⟨e, e'⟩
      · simp only [e, e']
        refine (add_le_add_right (Ordinal.sub_le_self _ _) _).trans ?_
        exact (absorb (k := a + 1) (spread_lt le_rfl)
          ((W_le (by omega)).trans h.le)).le
      · have := Ordinal.add_sub_cancel_of_le (b i).le
        simp only [e'] at this ⊢
        rw [← e, this]
    · have l : i.val ≤ i'.val := l
      rcases g with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases g' with ⟨k, k'⟩ | ⟨k, k'⟩
      · simp only [e, e', k, k', Ordinal.sub_self, add_zero, le_refl]
      · simp only [e, e', k, k']
        exact (add_le_add_right (Ordinal.sub_le_self _ _) _).trans (spread_add (by omega) le_rfl)
      · omega
      · simp only [e, e', k, k', Ordinal.sub_self, add_zero, le_refl]

/-- Along ω^r the pattern `tower r` does not occur, along ω^(r+1) it does. -/
theorem powers_differ (r : ℕ) : ¬ Along (W.{u} r) (tower r) ∧ Along (W.{u} (r+1)) (tower r) :=
  ⟨fun h => lt_irrefl _ ((tower_iff r _).mp h), (tower_iff r _).mpr (W_strict (Nat.lt_succ_self r))⟩

/-- One mover on five seeds: 0 ↦ 1, 2 ↦ 2, 3 ↦ 4. -/
def double (_ : Unit) (i j : Fin 5) : Prop := (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 4)

/-- **The least index order need not be near a power of ω**: `double` occurs along α iff ω·2 ≤ α. -/
theorem double_iff (α : Ordinal.{u}) : Along α double ↔ ω * 2 ≤ α := by
  have two : (ω : Ordinal.{u}) * 2 = ω + ω := by rw [← one_add_one_eq_two, mul_add, mul_one]
  constructor
  · intro h
    obtain ⟨ρ, hρ, b, E⟩ := along_iff.mp h
    have l01 : ρ 0 < ρ 1 := hρ (by decide)
    have l02 : ρ 0 ≤ ρ 2 := hρ.monotone (by decide)
    have l23 : ρ 2 < ρ 3 := hρ (by decide)
    have l34 : ρ 3 < ρ 4 := hρ (by decide)
    -- if x < y and y + d ≤ x + d, then ω ≤ d
    have big {x y d : Ordinal.{u}} (l : x < y) (c : y + d ≤ x + d) : ω ≤ d := by
      rw [← Ordinal.add_sub_cancel_of_le l.le, add_assoc] at c
      refine le_trans ?_ (add_le_right_iff_mul_omega0_le.mp ((add_le_add_iff_left _).mp c))
      exact Ordinal.le_mul_right _ (pos_iff_ne_zero.mpr fun z =>
        absurd l (not_lt.mpr (Ordinal.sub_eq_zero_iff_le.mp z)))
    have c1 := (E () 0 1 (.inl ⟨rfl, rfl⟩)).2.2 2 2 (.inr (.inl ⟨rfl, rfl⟩)) (by decide)
    have c2 := (E () 3 4 (.inr (.inr ⟨rfl, rfl⟩))).2.1
    have b1 := big l01 (c1.trans (Ordinal.add_sub_cancel_of_le l02).ge)
    have b2 := big l34 (c2.trans (Ordinal.add_sub_cancel_of_le (b 3).le).ge)
    rw [two, ← Ordinal.add_sub_cancel_of_le (b 3).le]
    exact add_le_add ((b1.trans (Ordinal.sub_le_self _ _)).trans l23.le) b2
  · intro h
    refine along_mono h (along_iff.mpr ⟨![0, 1, ω, ω + 1, ω + 2], ?_, ?_, ?_⟩)
    · have h0 : (0 : Ordinal.{u}) < 1 := one_pos
      have h1 : (1 : Ordinal.{u}) < ω := one_lt_omega0
      have h2 : (ω : Ordinal.{u}) < ω + 1 := lt_add_of_pos_right _ one_pos
      have h3 : (ω : Ordinal.{u}) + 1 < ω + 2 := (add_lt_add_iff_left _).mpr one_lt_two
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      fin_cases i
      exacts [h0, h1, h2, h3]
    · have f (k : Ordinal.{u}) (hk : k < ω) : ω + k < ω * 2 := by
        rw [two]; exact (add_lt_add_iff_left _).mpr hk
      have w : ω < (ω : Ordinal.{u}) * 2 := lt_of_eq_of_lt (add_zero _).symm (f 0 omega0_pos)
      intro i
      fin_cases i
      exacts [omega0_pos.trans w, one_lt_omega0.trans w, w, f 1 one_lt_omega0, f 2 (natCast_lt_omega0 2)]
    · have s0 : (ω : Ordinal.{u}) * 2 - 0 = ω * 2 := Ordinal.sub_zero _
      have e1 : (1 : Ordinal.{u}) + ω = ω := one_add_omega0
      have k (c : Ordinal.{u}) (hc : c < ω) : c + ω = ω := by
        obtain ⟨n, rfl⟩ := lt_omega0.mp hc
        exact natCast_add_omega0 n
      have t (c : Ordinal.{u}) (hc : c < ω) : (ω : Ordinal.{u}) * 2 - (ω + c) = ω := by
        rw [two]
        refine add_left_cancel (a := ω + c) ?_
        rw [Ordinal.add_sub_cancel_of_le ((add_le_add_iff_left _).mpr hc.le), add_assoc, k c hc]
      have w : (ω : Ordinal.{u}) ≤ ω * 2 := by rw [two]; exact le_self_add
      rintro - i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨by decide, ?_, ?_⟩
        · change (1 : Ordinal.{u}) + (ω * 2 - 0) ≤ ω * 2
          rw [s0, two, ← add_assoc, e1]
        · rintro i' j' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) -
          · change (1 : Ordinal.{u}) + (0 - 0) ≤ 1
            rw [Ordinal.sub_self, add_zero]
          · change (1 : Ordinal.{u}) + (ω - 0) ≤ ω
            rw [Ordinal.sub_zero, e1]
          · change (1 : Ordinal.{u}) + (ω + 1 - 0) ≤ ω + 2
            rw [Ordinal.sub_zero, ← add_assoc, e1]
            exact (add_le_add_iff_left _).mpr one_le_two
      · refine ⟨le_rfl, ?_, ?_⟩
        · change (ω : Ordinal.{u}) + (ω * 2 - ω) ≤ ω * 2
          rw [Ordinal.add_sub_cancel_of_le w]
        · rintro i' j' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) l
          · exact absurd l (by decide)
          · change (ω : Ordinal.{u}) + (ω - ω) ≤ ω
            rw [Ordinal.sub_self, add_zero]
          · change (ω : Ordinal.{u}) + (ω + 1 - ω) ≤ ω + 2
            rw [Ordinal.add_sub_cancel_of_le le_self_add]
            exact (add_le_add_iff_left _).mpr one_le_two
      · refine ⟨by decide, ?_, ?_⟩
        · change (ω : Ordinal.{u}) + 2 + (ω * 2 - (ω + 1)) ≤ ω * 2
          rw [t 1 one_lt_omega0, add_assoc, k 2 (natCast_lt_omega0 2), two]
        · rintro i' j' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) l
          · exact absurd l (by decide)
          · exact absurd l (by decide)
          · change (ω : Ordinal.{u}) + 2 + (ω + 1 - (ω + 1)) ≤ ω + 2
            rw [Ordinal.sub_self, add_zero]

/-! ### Finitely many minimal copies -/

/-- **Finitely many minimal copies** along every well-order, and one of them below each copy. This is Dickson's
lemma for the product of m copies of the well-order; nothing about movers is used. -/
theorem minimal_finite {I : Type v} [LinearOrder I] [WellFoundedLT I] (G : ι → Fin m → Fin m → Prop) :
    {ρ : Fin m → I | Minimal (fun ρ => StrictMono ρ ∧ Ext G ρ) ρ}.Finite ∧
      ∀ ρ : Fin m → I, StrictMono ρ → Ext G ρ →
        ∃ ρ' ≤ ρ, Minimal (fun ρ => StrictMono ρ ∧ Ext G ρ) ρ' :=
  ⟨WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain _),
    fun ρ h E => exists_minimal_le_of_wellFoundedLT _ ρ ⟨h, E⟩⟩

end LogicUnity.CrossRepo.MainMeasMov
