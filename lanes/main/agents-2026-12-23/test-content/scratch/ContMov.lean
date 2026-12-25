import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothBench

/-!
# What `closedMovers` says along ω

* `closed_om`: a pattern is closed and occurs along ω iff the numbers 0, …, m-1 are already a copy; `place_om`, `least_om`: they are then
  the least copy. `contains_om`: so a closed pattern that contains D is a copy of D along ω, written down.
* `gapD_least`: `Closed` is narrower than "has a least copy". `towD_least`: above ω a closed pattern can have the least copy 0, 1, ω.
* `filled_passes`: along ω every primitive recursive relation passes the test in this way: allow only the patterns that hold for 0, …, m-1.
* `closedMovers_common`: any two worlds of `closedMovers` embed in one.

These are the theorems of audit 33. They say that `closedMovers_passes` gives little along ω; above ω it says more.
-/

namespace LogicUnity.CrossRepo.MainBenchCont

set_option autoImplicit false

open Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm)
open LogicUnity.CrossRepo.MainMeasMov LogicUnity.CrossRepo.MainMeasBoth
open LogicUnity.CrossRepo.MainBench (Level Inf om)
open LogicUnity.CrossRepo.MainMeasCalc (Fit)
universe u

/-- **Along ω the least copy of a closed pattern is 0, 1, …, m-1.** -/
theorem place_om {D : Data} {e : List ℕ} (g : Gaps D e) {τ : Fin D.1 → Iio (ω : Ordinal.{u})} (hτ : StrictMono τ) (E : Ext (rel D) τ) :
    ∀ i < D.1, pl.{u} e i = i := by
  intro i
  induction i with
  | zero => intro _; simp [pl, plc_zero]
  | succ i ih =>
    intro hi
    have h1 : pl.{u} e (i+1) = pl e i + ω ^ ((e.getD i 0 : ℕ) : Ordinal.{u}) := plc_succ _ e (by have := g.1; omega)
    have h2 : pl.{u} e (i+1) < ω := (pl_le g hτ E ⟨i+1, hi⟩).trans_lt (τ ⟨i+1, hi⟩).2
    have z : e.getD i 0 = 0 := by
      by_contra n
      have : (ω : Ordinal.{u}) ≤ ω ^ ((e.getD i 0 : ℕ) : Ordinal.{u}) := by
        conv_lhs => rw [← opow_one ω]
        exact opow_le_opow_right omega0_pos (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n)
      exact absurd ((this.trans le_add_self).trans_lt (h1 ▸ h2)) (lt_irrefl _)
    rw [h1, z, ih (by omega)]; simp

theorem least_om (D : closedMovers.{u}.Pat) {c} (h : closedMovers.LeastCopy D om c) (i : Fin D.1.1) : (c i).1 = (i.val : Ordinal.{u}) := by
  obtain ⟨c', h', e⟩ := least_copy D om ⟨c, h.1⟩
  rw [Level.least_unique h h', e]
  exact place_om (gapsOf_spec D.2) h.1.1 h.1.2 i.val i.2

theorem sm_rep (k : ℕ) : sm.{u} Nat.cast (List.replicate k 0) = k := by
  induction k with
  | zero => simp [sm]
  | succ k ih => rw [List.replicate_succ, sm, ih, Nat.cast_zero, opow_zero, ← Nat.cast_one, ← Nat.cast_add, Nat.add_comm]

/-- **A pattern is closed and occurs along ω iff the numbers 0, …, m-1 are already a copy.** -/
theorem closed_om (D : Data) : (Closed D ∧ ∃ ρ : Fin D.1 → ℕ, StrictMono ρ ∧ Ext (rel D) ρ) ↔ Ext (rel D) (fun i : Fin D.1 => i.val) := by
  constructor
  · rintro ⟨⟨e, -, g⟩, ρ, hρ, E⟩
    let ν := LogicUnity.CrossRepo.MainBench.natIso.{0}
    have E' := (LogicUnity.CrossRepo.MainBench.ext_iso ν (rel D) ρ).mpr E
    obtain ⟨b, st, E2, -⟩ := closed_least g (ν.strictMono.comp hρ) E'
    refine (LogicUnity.CrossRepo.MainBench.ext_iso ν (rel D) _).mp ?_
    have e1 : (ν ∘ fun i : Fin D.1 => i.val) = fun i : Fin D.1 => (⟨pl e i, b i⟩ : Iio (ω : Ordinal.{0})) :=
      funext fun i => Subtype.ext (place_om g (ν.strictMono.comp hρ) E' i.val i.2).symm
    rw [e1]; exact E2
  · intro E
    have F := ext_nat.mp E
    refine ⟨Gaps.closed (e := List.replicate (D.1-1) 0) ⟨by simp, fun i hi => .inl (by simp [List.getD]), fun l hl p hp q hq h1 h2 h3 h4 => ?_⟩, _, Fin.val_strictMono, E⟩
    have f : Fit p q := F ⟨l, hl⟩ ⟨p.1, h1⟩ ⟨p.2, h2⟩ hp ⟨q.1, h3⟩ ⟨q.2, h4⟩ hq
    refine ⟨f.1, fun k => (leB_iff cast_strict.{0} _ _).mpr ?_⟩
    have f2 := f.2 k
    simp only [seg, List.take_replicate, List.drop_replicate, sm_app, sm_rep]
    rw [min_eq_left (show p.2 ≤ D.1 - 1 by omega), min_eq_left (show q.1 ≤ D.1 - 1 by omega), min_eq_left (show q.2 ≤ D.1 - 1 by omega)]
    exact_mod_cast f2

/-- **A closed pattern that contains D and occurs along ω is a copy of D along ω, written down**: the numbers of the seeds of D in it are the copy. -/
theorem contains_om {D Q : Data} {P : Fin D.1 → Fin Q.1} (c : Contains D Q P) (h : Closed Q ∧ ∃ ρ : Fin Q.1 → ℕ, StrictMono ρ ∧ Ext (rel Q) ρ) :
    StrictMono (fun i => (P i).val) ∧ Ext (rel D) (fun i => (P i).val) :=
  c.copy (X := fun i : Fin Q.1 => i.val) Fin.val_strictMono ((closed_om Q).mp h)

/-- A map that moves 0 to 1 and fixes a third seed. -/
def towD : Data := (3, [[(0, 1), (2, 2)]])

/-- **An example above ω**: this pattern is closed, and its least copy is 0, 1, ω. -/
theorem towD_least : Gaps towD [0, 1] ∧ pl.{u} [0, 1] 0 = 0 ∧ pl.{u} [0, 1] 1 = 1 ∧ pl.{u} [0, 1] 2 = ω := by
  refine ⟨⟨rfl, fun i hi => ?_, ?_⟩, by simp [pl, plc_zero], by simp [pl, plc, sm], ?_⟩
  · have hi : i < 2 := hi
    interval_cases i
    · exact .inl rfl
    · exact .inr ⟨_, List.mem_singleton.mpr rfl, by decide, 0, by omega, rfl, 0, by omega, le_rfl, by decide⟩
  · unfold All towD; decide
  · have : (1 : Ordinal.{u}) + ω = ω := one_add_omega0
    simpa [pl, plc, sm] using this

/-- 0 goes to 2, 2 goes to 3. -/
def gapD : Data := (4, [[(0, 2), (2, 3)]])

/-- **`Closed` is narrower than "has a least copy"**: this pattern has the least copy 0, 1, 2, 4 along ω and is not closed. -/
theorem gapD_least : ¬ Closed gapD ∧ (StrictMono (![0, 1, 2, 4] : Fin 4 → ℕ) ∧ Ext (rel gapD) (![0, 1, 2, 4] : Fin 4 → ℕ)) ∧
    ∀ ρ : Fin 4 → ℕ, StrictMono ρ → Ext (rel gapD) ρ → ∀ i, (![0, 1, 2, 4] : Fin 4 → ℕ) i ≤ ρ i := by
  have cp : StrictMono (![0, 1, 2, 4] : Fin 4 → ℕ) ∧ Ext (rel gapD) (![0, 1, 2, 4] : Fin 4 → ℕ) := by
    refine ⟨by decide, ext_nat.mpr ?_⟩
    have key : ∀ i j i' j' : Fin 4, (i.val, j.val) ∈ [(0, 2), (2, 3)] → (i'.val, j'.val) ∈ [(0, 2), (2, 3)] →
        ((![0, 1, 2, 4] : Fin 4 → ℕ) i ≤ (![0, 1, 2, 4] : Fin 4 → ℕ) j ∧ ((![0, 1, 2, 4] : Fin 4 → ℕ) i ≤ (![0, 1, 2, 4] : Fin 4 → ℕ) i' →
          (![0, 1, 2, 4] : Fin 4 → ℕ) j + ((![0, 1, 2, 4] : Fin 4 → ℕ) i' - (![0, 1, 2, 4] : Fin 4 → ℕ) i) ≤ (![0, 1, 2, 4] : Fin 4 → ℕ) j')) := by decide
    rintro ⟨l, hl⟩ i j h i' j' h'
    obtain rfl := List.mem_singleton.mp hl
    exact key i j i' j' h h'
  refine ⟨fun c => ?_, cp, fun ρ hρ E => ?_⟩
  · have E := (closed_om gapD).mp ⟨c, _, cp⟩
    have := ext_nat.mp E ⟨[(0, 2), (2, 3)], List.mem_singleton.mpr rfl⟩ (0 : Fin 4) (2 : Fin 4) (show (0, 2) ∈ [(0, 2), (2, 3)] by decide) (2 : Fin 4) (3 : Fin 4) (show (2, 3) ∈ [(0, 2), (2, 3)] by decide)
    exact absurd (this.2 (by decide)) (by decide)
  · have f := (ext_nat.mp E ⟨[(0, 2), (2, 3)], List.mem_singleton.mpr rfl⟩ (0 : Fin 4) (2 : Fin 4) (show (0, 2) ∈ [(0, 2), (2, 3)] by decide) (2 : Fin 4) (3 : Fin 4) (show (2, 3) ∈ [(0, 2), (2, 3)] by decide)).2
      (hρ.monotone (by decide))
    have h1 := hρ (show (0 : Fin 4) < 1 by decide)
    have h2 := hρ (show (1 : Fin 4) < 2 by decide)
    dsimp only at f
    intro i; fin_cases i <;> simp <;> omega

/-! ### The same for any relation on ℕ -/

section
variable (R : ℕ → ℕ → Prop) [DecidableRel R]

/-- The signed facts hold for the numbers 0, …, m-1 themselves. -/
def Filled (p : ℕ × List ((ℕ × ℕ) × Bool)) : Prop := ∀ f ∈ p.2, f.1.1 < p.1 → f.1.2 < p.1 → decide (R f.1.1 f.1.2) = f.2

instance : DecidablePred (Filled R) := fun p => by unfold Filled; infer_instance

theorem filled_primrec (h : PrimrecRel R) : PrimrecPred (Filled R) := by
  have a : Primrec fun x : (ℕ × List ((ℕ × ℕ) × Bool)) × ((ℕ × ℕ) × Bool) => x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have b : Primrec fun x : (ℕ × List ((ℕ × ℕ) × Bool)) × ((ℕ × ℕ) × Bool) => x.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have m : Primrec fun x : (ℕ × List ((ℕ × ℕ) × Bool)) × ((ℕ × ℕ) × Bool) => x.1.1 := Primrec.fst.comp Primrec.fst
  have d : Primrec fun x : (ℕ × List ((ℕ × ℕ) × Bool)) × ((ℕ × ℕ) × Bool) => decide (R x.2.1.1 x.2.1.2) := (PrimrecRel.decide h).comp a b
  exact pr_all (P := fun (p : ℕ × List ((ℕ × ℕ) × Bool)) f => f.1.1 < p.1 → f.1.2 < p.1 → decide (R f.1.1 f.1.2) = f.2) Primrec.snd
    (pr_imp (pr_lt a m) (pr_imp (pr_lt b m) (Primrec.eq.comp d (Primrec.snd.comp Primrec.snd))))

/-- Order and one relation on ℕ; a pattern must already hold for the numbers 0, …, m-1. -/
def filledLevel (h : PrimrecRel R) : Level.{0, 0} where
  Pat := {p // Filled R p}
  code := Primcodable.subtype (filled_primrec R h)
  size p := p.1.1
  size_comp := letI := Primcodable.subtype (filled_primrec R h); (Primrec.fst.comp (Primrec.subtype_val (hp := filled_primrec R h))).to_comp
  World := Unit
  Pt _ := ℕ
  Copy p _ c := StrictMono c ∧ ∀ f ∈ p.1.2, ∀ (a : f.1.1 < p.1.1) (b : f.1.2 < p.1.1), decide (R (c ⟨_, a⟩) (c ⟨_, b⟩)) = f.2
  Emb _ _ g := StrictMono g ∧ ∀ x y, R (g x) (g y) ↔ R x y

theorem below {m : ℕ} {d : Fin m → ℕ} (hd : StrictMono d) : ∀ i (hi : i < m), i ≤ d ⟨i, hi⟩
  | 0, _ => Nat.zero_le _
  | i+1, hi => (below hd i (by omega)).trans_lt (hd (show (⟨i, by omega⟩ : Fin m) < ⟨i+1, hi⟩ from Nat.lt_succ_self i))

/-- **Along ω every primitive recursive relation passes the test in this way.** -/
theorem filled_passes (h : PrimrecRel R) : (filledLevel R h).Passes := by
  letI := Primcodable.subtype (filled_primrec R h)
  have least (p : (filledLevel R h).Pat) : (filledLevel R h).LeastCopy p () (fun i : Fin p.1.1 => i.val) :=
    ⟨⟨Fin.val_strictMono, p.2⟩, fun d hd i => below hd.1 i.val i.2⟩
  refine Level.passes_of (fun w => LogicUnity.CrossRepo.MainBench.computablePred_of (Computable.const true) fun p => iff_of_true rfl ⟨_, (least p).1⟩)
    ⟨fun q => decide (q.1.2 ≤ q.2.2), ?_, fun w p q _ _ => ⟨_, _, least p, least q, fun i j => decide_eq_true_iff⟩⟩ fun w w' g => ⟨fun H => ?_, ?_⟩
  · exact (Primrec.nat_le.decide.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to_comp
  · have key (x y : ℕ) := H ⟨(max x y + 1, [((x, y), decide (R x y))]), fun f hf _ _ => by obtain rfl := List.mem_singleton.mp hf; rfl⟩
      (fun i => i.val) ⟨Fin.val_strictMono, fun f hf _ _ => by obtain rfl := List.mem_singleton.mp hf; rfl⟩
    refine ⟨fun x y l => ?_, fun x y => ?_⟩
    · exact (key x y).1 (show (⟨x, by omega⟩ : Fin (max x y + 1)) < ⟨y, by omega⟩ from l)
    · have := (key x y).2 _ (List.mem_singleton.mpr rfl) (show x < max x y + 1 by omega) (show y < max x y + 1 by omega)
      simpa using this
  · rintro ⟨h1, h2⟩ p c ⟨k1, k2⟩
    refine ⟨h1.comp k1, fun f hf a b => ?_⟩
    rw [← k2 f hf a b]
    exact decide_eq_decide.mpr (h2 _ _)
end

/-! ### Two worlds embed in one -/

/-- A beginning of an index order follows the shifts. -/
theorem follows_incl {α β : Ordinal.{u}} (l : α ≤ β) : Follows (fun x : Iio α => (⟨x.1, x.2.trans_le l⟩ : Iio β)) := by
  refine (follows_iff _).mpr fun D _ ρ hρ E => ?_
  have st : StrictMono ((fun x : Iio α => (⟨x.1, x.2.trans_le l⟩ : Iio β)) ∘ ρ) := fun i j k => hρ k
  refine ⟨st, (ext_iff st).mpr fun a i j h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (ext_iff hρ).mp E a i j h
  refine ⟨h1, ?_, h3⟩
  change (ρ j : Ordinal.{u}) + (β - ρ i) ≤ β
  have e : β - (ρ i : Ordinal.{u}) = (α - ρ i) + (β - α) := by
    rw [← add_right_inj (ρ i : Ordinal.{u}), Ordinal.add_sub_cancel_of_le ((ρ i).2.le.trans l), ← add_assoc,
      Ordinal.add_sub_cancel_of_le (ρ i).2.le, Ordinal.add_sub_cancel_of_le l]
  rw [e, ← add_assoc]
  exact (add_le_add_left h2 _).trans (Ordinal.add_sub_cancel_of_le l).le

theorem closedMovers_common : (closedMovers.{u}).Common := fun w w' =>
  ⟨⟨max w.1 w'.1, w.2.trans (le_max_left _ _)⟩, _, _, follows_incl (le_max_left _ _), follows_incl (le_max_right _ _)⟩

#print axioms least_om
#print axioms closed_om
#print axioms contains_om
#print axioms towD_least
#print axioms gapD_least
#print axioms filled_passes
#print axioms closedMovers_common
end LogicUnity.CrossRepo.MainBenchCont
