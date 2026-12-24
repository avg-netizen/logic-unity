import ElfLift
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Iterating the step: hereditary Cantor normal forms

`tower n`: order alone, and n times the general step. Its ceiling is `tow n`: ω, ω^ω, ω^(ω^ω), …

* `tower_names`: **the points with names in some stage are exactly the ordinals below ε₀.** `tower_ceiling`: a property that the embeddings of one stage keep and reflect occurs below ε₀ if at all.
* `Noted`, `Noted.lift`, `towerNote`: **the names are the hereditary Cantor normal forms `ONote` of mathlib**, by a recursion on the stage. `tower_cmp`: the program of the calculus gives the same answers as
  the comparison `ONote.cmp`; `tower_all`: each normal form is a name; `tower_pat`: a pattern is the same thing as a finite set of normal forms, those of its least copy.
-/

namespace LogicUnity.CrossRepo.MainBenchElf
open Cardinal Ordinal Set

set_option autoImplicit false

universe u v

/-- The ceilings ω, ω^ω, ω^(ω^ω), … -/
noncomputable def tow : ℕ → Ordinal.{u}
  | 0 => ω
  | n+1 => ω ^ tow n

/-- **The iteration of the step**, from order alone. -/
noncomputable def tower : ∀ n : ℕ, Cal.{u} (tow n)
  | 0 => ord
  | n+1 => lift (tower n)

theorem it_succ (n : ℕ) : (fun a : Ordinal.{u} => ω ^ a)^[n+1] 0 = ω ^ (fun a : Ordinal.{u} => ω ^ a)^[n] 0 := Function.iterate_succ_apply' _ _ _

theorem eps_pw {x : Ordinal.{u}} (h : x < ε₀) : ω ^ x < ε₀ := by
  obtain ⟨n, hn⟩ := lt_epsilon_zero.mp h
  exact (pwlt.mpr hn).trans (it_succ n ▸ iterate_omega0_opow_lt_epsilon_zero (n+1))

theorem eps_succ {x : Ordinal.{u}} (h : x < ε₀) : Order.succ x < ε₀ := by
  obtain ⟨n, hn⟩ := lt_epsilon_zero.mp h
  exact (Order.succ_le_of_lt hn).trans_lt (iterate_omega0_opow_lt_epsilon_zero n)

theorem tow_lt : ∀ n, tow.{u} n < ε₀
  | 0 => omega0_lt_epsilon 0
  | n+1 => eps_pw (tow_lt n)

theorem tow_cof {x : Ordinal.{u}} (h : x < ε₀) : ∃ n, x < tow n := by
  obtain ⟨n, hn⟩ := lt_epsilon_zero.mp h
  refine ⟨n, hn.trans_le ?_⟩
  clear hn
  induction n with
  | zero => exact zero_le
  | succ n ih => rw [it_succ]; exact pwle.mpr ih

/-- The ceilings increase. -/
theorem tow_mono : StrictMono tow.{u} := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  refine lt_of_le_of_ne (right_le_opow _ one_lt_omega0) fun e => ?_
  exact absurd (epsilon_zero_le_of_omega0_opow_le (o := tow n) e.ge) (not_le.mpr (tow_lt n))

/-- **The points with names in some stage are exactly the ordinals below ε₀.** -/
theorem tower_names (z : Ordinal.{u}) : (∃ (n : ℕ) (D : (tower.{u} n).Pat), z ∈ rng ((tower n).size D) ((tower n).low D)) ↔ z < ε₀ := by
  constructor
  · rintro ⟨n, D, h⟩; exact (((tower n).names z).mp ⟨D, h⟩).trans (tow_lt n)
  · intro h
    obtain ⟨n, hn⟩ := tow_cof h
    exact ⟨n, ((tower n).names z).mpr hn⟩

/-- A property of finite tuples that the embeddings of one stage keep and reflect occurs below the ceiling of this stage, so below ε₀, if at all. -/
theorem tower_ceiling (n : ℕ) {m : ℕ} {R : (Fin m → Ordinal.{u}) → Prop} (H : ∀ g, (tower n).Emb (Iio (tow n)) g → ∀ ρ, (∀ i, ρ i < tow n) → (R (g ∘ ρ) ↔ R ρ)) {ρ : Fin m → Ordinal.{u}} (h : R ρ) :
    ∃ ρ', (∀ i, ρ' i < ε₀) ∧ R ρ' := by
  obtain ⟨ρ', l, k⟩ := (tower n).ceiling H h
  exact ⟨ρ', fun i => (l i).trans (tow_lt n), k⟩

/-! ### Normal forms -/

/-- The normal form of a sum of steps. -/
def noteSum (f : ℕ → ONote) : ℕ → ONote
  | 0 => 0
  | i+1 => noteSum f i + ONote.oadd (f i) 1 0

theorem noteSum_spec {f : ℕ → ONote} {φ : ℕ → Ordinal.{0}} (h : ∀ i, (f i).NF ∧ (f i).repr = φ i) : ∀ i, (noteSum f i).NF ∧ (noteSum f i).repr = su φ i
  | 0 => ⟨ONote.NF.zero, rfl⟩
  | i+1 => by
    obtain ⟨a, b⟩ := noteSum_spec h i
    obtain ⟨c, d⟩ := h i
    have := @ONote.NF.oadd_zero (f i) 1 c
    refine ⟨ONote.add_nf _ _, ?_⟩
    rw [noteSum, ONote.repr_add, b, su, ← d]; simp

/-- A translation of the names of a calculus to normal forms. -/
structure Noted {γ : Ordinal.{0}} (C : Cal γ) where
  note : C.Pat → ℕ → ONote
  spec : ∀ D i, (note D i).NF ∧ (note D i).repr = C.low D i

/-- Order alone: natural numbers. -/
noncomputable def ordNote : Noted ord where
  note _ i := ONote.ofNat i
  spec _ i := ⟨ONote.nf_ofNat i, ONote.repr_ofNat i⟩

/-- **The step takes normal forms of the exponents to normal forms of the points.** -/
noncomputable def Noted.lift {γ : Ordinal.{0}} {C : Cal γ} (N : Noted C) : Noted (MainBenchElf.lift C) where
  note p i := noteSum (fun s => N.note p.1.1 (st p.1 s)) i
  spec p i := noteSum_spec (φ := fun s => C.low p.1.1 (st p.1 s)) (fun s => N.spec p.1.1 (st p.1 s)) i

/-- **The names of all stages are hereditary Cantor normal forms.** -/
noncomputable def towerNote : ∀ n, Noted (tower.{0} n)
  | 0 => ordNote
  | n+1 => (towerNote n).lift

theorem cmp_lt {a b : ONote} (ha : a.NF) (hb : b.NF) : ONote.cmp a b = .lt ↔ a.repr < b.repr := by
  have := ONote.cmp_compares a b
  cases h : ONote.cmp a b <;> rw [h] at this
  · exact iff_of_true rfl this
  · exact iff_of_false (by simp) (by rw [show a = b from this]; exact lt_irrefl _)
  · exact iff_of_false (by simp) (lt_asymm (show b < a from this))

/-- **The program of the calculus gives the same answers as the comparison of normal forms.** -/
theorem tower_cmp (n : ℕ) (D D' : (tower.{0} n).Pat) {i j : ℕ} (hi : i < (tower n).size D) (hj : j < (tower n).size D') :
    (tower n).lt (D, i) (D', j) = true ↔ ONote.cmp ((towerNote n).note D i) ((towerNote n).note D' j) = .lt := by
  obtain ⟨a, b⟩ := (towerNote n).spec D i
  obtain ⟨c, d⟩ := (towerNote n).spec D' j
  rw [cmp_lt a c, b, d]; exact (tower n).lt_iff (D, i) (D', j) hi hj

theorem repr_eps : ∀ {o : ONote}, o.NF → o.repr < ε₀
  | .zero, _ => epsilon_pos 0
  | .oadd e n a, h => by
    have := (ONote.NF.below_of_lt (Order.lt_succ e.repr) h).repr_lt
    exact this.trans (eps_pw (eps_succ (repr_eps h.fst)))

/-- **Each normal form is a name.** -/
theorem tower_all {o : ONote} (h : o.NF) : ∃ (n : ℕ) (D : (tower.{0} n).Pat), ∃ i < (tower n).size D, (towerNote n).note D i = o := by
  obtain ⟨n, D, i, hi, e⟩ := (tower_names o.repr).mpr (repr_eps h)
  obtain ⟨a, b⟩ := (towerNote n).spec D i
  exact ⟨n, D, i, hi, ONote.repr_inj.mp (b.trans e)⟩

/-- **A pattern is the same thing as a finite set of normal forms**, those of its least copy. -/
theorem tower_pat (n : ℕ) {D D' : (tower.{0} n).Pat} (h : {o | ∃ i < (tower n).size D, (towerNote n).note D i = o} = {o | ∃ i < (tower n).size D', (towerNote n).note D' i = o}) : D = D' := by
  have im (D : (tower.{0} n).Pat) : rng ((tower n).size D) ((tower n).low D) = ONote.repr '' {o | ∃ i < (tower n).size D, (towerNote n).note D i = o} := by
    ext z; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, ((towerNote n).spec D i).2⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, ((towerNote n).spec D i).2.symm⟩
  exact (tower n).determined (by rw [im, im, h])

#print axioms tower_names
#print axioms tower_ceiling
#print axioms tower_cmp
#print axioms tower_all
#print axioms tower_pat

end LogicUnity.CrossRepo.MainBenchElf
