import LogicUnity.CrossRepo.RoadCrossRootMainOrdParPress
import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysMain

/-!
# Systems with parameters

The first n variables of a system are parameters. They stand for ordinals of the class `Good`: ω^(ω^ω·γ) with γ ≠ 0, in increasing order.
* `SolP n S α x`: x is a solution of S that has the values α 0, …, α (n-1) at the parameters. `MinP`: a minimal one, point by point.
* `valP α v`: a normal form in α. A term (none, l) is ω^(ω^k₁ + ω^k₂ + …) for l = [k₁, k₂, …], a term (some i, l) is α i·ω^(ω^k₁ + …).
* `pullN`: below every solution there is one given by a normal form in the parameters.
-/

namespace LogicUnity.CrossRepo.OrdPar
open Ordinal
open LogicUnity.CrossRepo.OrdSys
open LogicUnity.CrossRepo.MainMeasCalc (Nm val exists_val)
open LogicUnity.CrossRepo.MainMeasSum (Tm sm)
open LogicUnity.CrossRepo.MainMeasOt (place)
open LogicUnity.CrossRepo.MainMeasPat (nmA)

set_option autoImplicit false

universe u

/-- **The parameters**: the ordinals ω^(ω^ω·γ), γ ≠ 0. -/
def Good (α : Ordinal.{u}) : Prop := ∃ γ : Ordinal.{u}, γ ≠ 0 ∧ α = ω ^ (ω ^ (ω : Ordinal.{u}) * γ)

/-- α 0 < … < α (n-1) are such ordinals. -/
def Par (n : ℕ) (α : ℕ → Ordinal.{u}) : Prop := (∀ i < n, Good (α i)) ∧ ∀ j < n, ∀ i < j, α i < α j

/-- x is a solution of S over the parameters α 0, …, α (n-1). -/
def SolP (n : ℕ) (S : Sys) (α x : ℕ → Ordinal.{u}) : Prop := Sol S x ∧ ∀ i < n, x i = α i

/-- **A minimal solution over the parameters.** -/
def MinP (n : ℕ) (S : Sys) (α x : ℕ → Ordinal.{u}) : Prop := SolP n S α x ∧ ∀ y, SolP n S α y → (∀ a, y a ≤ x a) → y = x

/-- The normal form of a list of terms in α. -/
noncomputable def numP (α : ℕ → Ordinal.{u}) (L : List (Option ℕ × List ℕ)) : Ordinal.{u} :=
  (L.map fun t => (match t.1 with | none => 1 | some i => α i) * ω ^ (t.2.map fun k => (ω : Ordinal.{u}) ^ k).sum).sum

/-- A list of normal forms, as values of the variables 0, 1, 2, …; the other variables get 0. -/
noncomputable def valP (α : ℕ → Ordinal.{u}) (v : List (List (Option ℕ × List ℕ))) (a : ℕ) : Ordinal.{u} := numP α (v.getD a [])

/-! ### Parameters are seeds -/

/-- The ordinal of seed i under φ. -/
noncomputable def sd (φ : ℕ → Ordinal.{u}) (i : ℕ) : Ordinal.{u} := ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + φ i))

theorem w_mul {a b : Ordinal.{u}} : ω ^ (ω : Ordinal.{u}) * a < ω ^ (ω : Ordinal.{u}) * b ↔ a < b := mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)

theorem sd_lt {φ : ℕ → Ordinal.{u}} {i j : ℕ} : sd φ i < sd φ j ↔ φ i < φ j := by
  rw [sd, sd, opow_lt_opow_iff_right one_lt_omega0, w_mul, add_lt_add_iff_left]

theorem sd_good (φ : ℕ → Ordinal.{u}) (i : ℕ) : Good (sd φ i) := ⟨_, (zero_lt_one.trans_le le_self_add).ne', rfl⟩

theorem sd_par {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) (n : ℕ) : Par n (sd φ) := ⟨fun i _ => sd_good φ i, fun _ _ _ l => sd_lt.mpr (hφ l)⟩

/-- An increasing finite sequence is the beginning of an increasing infinite one. -/
theorem extend (n : ℕ) (g : ℕ → Ordinal.{u}) (hg : ∀ j < n, ∀ i < j, g i < g j) : ∃ φ : ℕ → Ordinal.{u}, StrictMono φ ∧ ∀ i < n, φ i = g i := by
  classical
  let s : Ordinal.{u} := (Finset.range n).sup g
  refine ⟨fun i => if i < n then g i else s + ((i + 1 : ℕ) : Ordinal.{u}), fun i j l => ?_, fun i hi => if_pos hi⟩
  change (if i < n then g i else s + ((i + 1 : ℕ) : Ordinal.{u})) < if j < n then g j else s + ((j + 1 : ℕ) : Ordinal.{u})
  by_cases hj : j < n
  · rw [if_pos hj, if_pos (l.trans hj)]; exact hg j hj i l
  · rw [if_neg hj]
    by_cases hi : i < n
    · rw [if_pos hi]
      exact (Finset.le_sup (f := g) (Finset.mem_range.mpr hi)).trans_lt (lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos j))
    · rw [if_neg hi]; exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (Nat.succ_lt_succ l))

theorem par_sd {n : ℕ} {α : ℕ → Ordinal.{u}} (h : Par n α) : ∃ φ : ℕ → Ordinal.{u}, StrictMono φ ∧ ∀ i < n, α i = sd φ i := by
  have H (i : ℕ) : ∃ δ : Ordinal.{u}, i < n → α i = ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + δ)) := by
    by_cases hi : i < n
    · obtain ⟨γ, h0, e⟩ := h.1 i hi
      exact ⟨γ - 1, fun _ => by rw [Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0))]; exact e⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose g hg using H
  obtain ⟨φ, m, e⟩ := extend n g fun j hj i l => by
    have := h.2 j hj i l
    rw [hg i (l.trans hj), hg j hj] at this
    exact sd_lt.mp this
  exact ⟨φ, m, fun i hi => by rw [hg i hi, sd, e i hi]⟩

/-- The seeds of a name are among the first n. -/
def Low (n : ℕ) (L : Tm ℕ) : Prop := ∀ t ∈ L, ∀ i, t.1 = some i → i < n

theorem sd_ord (φ : ℕ → Ordinal.{u}) (i : ℕ) : ord φ [((some i, []) : Nm ℕ)] = sd φ i := by
  change ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + φ i) + 0) + 0 = _
  rw [add_zero, add_zero]; rfl

/-- **The ordinal of a name is the normal form in the seeds.** -/
theorem ord_num {n : ℕ} {φ α : ℕ → Ordinal.{u}} (e : ∀ i < n, α i = sd φ i) : ∀ {L : Tm ℕ}, Low n L → ord φ L = numP α L
  | [], _ => rfl
  | (o, l) :: L, h => by
    have ih := ord_num e (L := L) fun t ht => h t (List.mem_cons_of_mem _ ht)
    change ω ^ (ω ^ (ω : Ordinal.{u}) * place φ o + val l) + ord φ L = _
    rw [ih, opow_add, val_sum]
    simp only [numP, List.map_cons, List.sum_cons]
    congr 2
    cases o with
    | none => change ω ^ (ω ^ (ω : Ordinal.{u}) * 0) = 1; rw [mul_zero, opow_zero]
    | some i => exact (e i (h _ List.mem_cons_self i rfl)).symm

/-! ### Every solution can be pulled down to normal forms -/

theorem pullN {n : ℕ} {S : Sys} {J : ℕ} (hJ : Upto S J) {φ x : ℕ → Ordinal.{u}} (hx : SolP n S (sd φ) x) :
    ∃ w : List (Tm ℕ), w.length = max n (wd S) ∧ SolP n S (sd φ) (fun a => ord φ (nmA w a)) ∧ (∀ a, ord φ (nmA w a) ≤ x a) ∧
      ∀ a, Low n (nmA w a) ∧ ∀ t ∈ nmA w a, val.{u} t.2 < ω ^ (J+1) := by
  classical
  let B : Finset Ordinal.{u} := insert 0 ((Finset.range n).image fun i => ω ^ (ω : Ordinal.{u}) * (1 + φ i))
  have hB : ∀ b ∈ B, ω ^ (ω : Ordinal.{u}) ∣ b := fun b hb => by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact dvd_zero _
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb; exact dvd_mul_right _ _
  obtain ⟨y, hy, le, fix, M⟩ := press_sol hJ hx.1 B (Finset.mem_insert_self _ _) hB (le_max_right n (wd S))
  have name : ∀ M : List Ordinal.{u}, (∀ e ∈ M, ∃ b ∈ B, ∃ f < ω ^ (J+1), e = b + f) →
      ∃ L : Tm ℕ, ord φ L = sm id M ∧ Low n L ∧ ∀ t ∈ L, val.{u} t.2 < ω ^ (J+1) := by
    intro M
    induction M with
    | nil => exact fun _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    | cons e M ih =>
      intro H
      obtain ⟨L, e1, l1, l2⟩ := ih fun e he => H e (List.mem_cons_of_mem _ he)
      obtain ⟨b, hb, f, hf, rfl⟩ := H e List.mem_cons_self
      obtain ⟨l, rfl⟩ := exists_val f (hf.trans (w_om _))
      obtain ⟨o, ho, lo⟩ : ∃ o : Option ℕ, ω ^ (ω : Ordinal.{u}) * place φ o = b ∧ ∀ i, o = some i → i < n := by
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ⟨none, mul_zero _, fun _ h => by cases h⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact ⟨some i, rfl, fun j h => by cases h; exact Finset.mem_range.mp hi⟩
      refine ⟨(o, l) :: L, ?_, fun t ht => ?_, fun t ht => ?_⟩
      · change ω ^ (ω ^ (ω : Ordinal.{u}) * place φ o + val l) + ord φ L = ω ^ (b + val l) + sm id M
        rw [ho, e1]
      · rcases List.mem_cons.mp ht with rfl | ht
        exacts [lo, l1 t ht]
      · rcases List.mem_cons.mp ht with rfl | ht
        exacts [hf, l2 t ht]
  choose M e0 e1 e2 using M
  choose L n1 n2 n3 using fun a => name (M a) (e2 a)
  let w : List (Tm ℕ) := (List.range (max n (wd S))).map L
  have wa {a : ℕ} (ha : a < max n (wd S)) : nmA w a = L a := by simp [w, nmA, List.getD_eq_getElem?_getD, List.getElem?_range ha]
  have wb {a : ℕ} (ha : max n (wd S) ≤ a) : nmA w a = [] := List.getD_eq_default _ _ (by simpa [w] using ha)
  have we (a : ℕ) : ord φ (nmA w a) = y a := by
    by_cases ha : a < max n (wd S)
    · rw [wa ha, n1, e0]
    · rw [wb (not_lt.mp ha), e0, e1 a (not_lt.mp ha)]; rfl
  refine ⟨w, by simp [w], ⟨by simpa only [we] using hy, fun i hi => ?_⟩, fun a => (we a).trans_le (le a), fun a => ?_⟩
  · change ord φ (nmA w i) = _
    rw [we]
    exact fix i (hi.trans_le (le_max_left _ _)) _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))) (hx.2 i hi)
  · by_cases ha : a < max n (wd S)
    · rw [wa ha]; exact ⟨n2 a, n3 a⟩
    · rw [wb (not_lt.mp ha)]; exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

end LogicUnity.CrossRepo.OrdPar
