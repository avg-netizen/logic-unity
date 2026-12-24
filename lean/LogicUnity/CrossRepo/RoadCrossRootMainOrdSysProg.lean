import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysMain

/-!
# The programs, and how good the bound is

* `sols_primrec`, `solv_primrec`: the list of the minimal solutions, and the question whether a system has a solution, are primitive recursive.
* `chain_solv`, `chain_ge`, `bound_sharp`: for every J and every δ < ω^(ω^(J+1)) there is a solvable system with numbers j ≤ J, without the atom x = 1, each of whose
  solutions has a value ≥ δ. So the bound ω^(ω^(J+1)) cannot be lowered, and over all systems ω^(ω^ω) cannot.
* `nat_iff`: why products x·y = z of two unknowns are left out.
* `no_least`: the system "not x + y = z" has solutions but no least one.
-/

namespace LogicUnity.CrossRepo.OrdSys
open Ordinal
open LogicUnity.CrossRepo.MainMeasPat (Cd Dat)
open LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

universe u

/-! ### Programs -/

/-- Atoms as a sum of products of numbers. -/
def atomEquiv : Atom ≃ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ ℕ where
  toFun
    | .lt a b => .inl (a, b)
    | .add a b c => .inr (.inl (a, b, c))
    | .mul j a b => .inr (.inr (.inl (j, a, b)))
    | .one a => .inr (.inr (.inr a))
  invFun
    | .inl (a, b) => .lt a b
    | .inr (.inl (a, b, c)) => .add a b c
    | .inr (.inr (.inl (j, a, b))) => .mul j a b
    | .inr (.inr (.inr a)) => .one a
  left_inv f := by cases f <;> rfl
  right_inv p := by rcases p with _ | _ | _ | _ <;> rfl

instance : Primcodable Atom := Primcodable.ofEquiv _ atomEquiv

/-- The code, from the sum. -/
def codeS : (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ ℕ → Cd :=
  Sum.elim (fun p => (0, p.1, p.2, p.1)) (Sum.elim (fun p => (1, p.1, p.2.1, p.2.2)) (Sum.elim (fun p => (p.1 + 5, p.2.1, p.2.2, p.2.1)) fun a => (3, a, a, a)))

theorem elim_primrec {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ] {f : α → σ} {g : β → σ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (Sum.elim f g) :=
  (Primrec.sumCasesOn .id (hf.comp .snd).to₂ (hg.comp .snd).to₂).of_eq fun x => by cases x <;> rfl

theorem code_primrec : Primrec code := by
  have s : Primrec codeS := by
    refine elim_primrec ?_ (elim_primrec ?_ (elim_primrec ?_ ?_))
    · exact (Primrec.const 0).pair (.pair .fst (.pair .snd .fst))
    · exact (Primrec.const 1).pair .id
    · exact (Primrec.nat_add.comp .fst (.const 5)).pair (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (.comp .fst .snd)))
    · exact (Primrec.const 3).pair (.pair .id (.pair .id .id))
  exact (s.comp (Primrec.of_equiv (e := atomEquiv))).of_eq fun f => by cases f <;> rfl

theorem top_code (f : Atom) : f.top = max (code f).2.1 (max (code f).2.2.1 (code f).2.2.2) + 1 := by
  cases f <;> simp only [Atom.top, code] <;> omega

theorem top_primrec : Primrec Atom.top := by
  have c := code_primrec
  have t : Primrec fun c : Cd => max c.2.1 (max c.2.2.1 c.2.2.2) + 1 :=
    Primrec.succ.comp (Primrec.nat_max.comp (.comp .fst .snd) (Primrec.nat_max.comp (.comp .fst (.comp .snd .snd)) (.comp .snd (.comp .snd .snd))))
  exact (t.comp c).of_eq fun f => (top_code f).symm

theorem dat_primrec : Primrec dat := by
  refine Primrec.pair ?_ ?_
  · exact Primrec.list_foldr (f := fun S : Sys => S.map fun f => f.1.top) (g := fun _ => 0) (h := fun _ p => max p.1 p.2)
      (Primrec.list_map .id (top_primrec.comp (.comp .fst .snd)).to₂) (.const 0) (Primrec.nat_max.comp (.comp .fst .snd) (.comp .snd .snd)).to₂
  · exact Primrec.list_map .id (Primrec.pair (code_primrec.comp (.comp .fst .snd)) (.comp .snd .snd)).to₂

/-- **The list of the minimal solutions is primitive recursive.** -/
theorem sols_primrec : Primrec sols := by
  have b : Primrec bare := Primrec.list_map .id (Primrec.list_map .snd (Primrec.snd.comp .snd).to₂).to₂
  exact Primrec.list_map (minCop_primrec.comp dat_primrec) (b.comp .snd).to₂

/-- **Whether a system has a solution in the ordinals is primitive recursive.** -/
theorem solv_primrec : PrimrecPred fun S : Sys => ∃ x : ℕ → Ordinal.{u}, Sol S x := by
  have : PrimrecPred fun S : Sys => 0 < (sols S).length := Primrec.nat_lt.comp (.const 0) (Primrec.list_length.comp sols_primrec)
  exact this.of_eq fun S => (List.length_pos_iff.trans (solv_iff.{u} S).symm)

/-! ### The bound cannot be lowered -/

/-- x₀ ≠ 0 and x_{i+1} = x_i·ω^(ω^J) for i < k. -/
def chain (J k : ℕ) : Sys := (.add 0 0 0, false) :: (List.range k).map fun i => (.mul J i (i+1), true)

theorem chain_iff (J k : ℕ) (x : ℕ → Ordinal.{u}) : Sol (chain J k) x ↔ x 0 ≠ 0 ∧ ∀ i < k, x i * ω ^ (ω ^ J : Ordinal.{u}) = x (i+1) := by
  have z : x 0 + x 0 = x 0 ↔ x 0 = 0 := by
    conv_lhs => rhs; rw [← add_zero (x 0)]
    exact add_right_inj _
  simp only [Sol, chain, List.mem_cons, List.mem_map, List.mem_range, forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Atom.holds, z, iff_true, Bool.false_eq_true, iff_false]

theorem chain_upto (J k : ℕ) : Upto (chain J k) J := by
  intro j a b s h
  rcases List.mem_cons.mp h with h | h
  · simp at h
  · obtain ⟨i, -, e⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq, Atom.mul.injEq] at e
    exact e.1.1.ge

theorem chain_solv (J k : ℕ) : Sol (chain J k) fun i => ω ^ (ω ^ J * i : Ordinal.{u}) := by
  refine (chain_iff J k _).mpr ⟨(opow_pos _ omega0_pos).ne', fun i _ => ?_⟩
  rw [← opow_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

theorem chain_ge {J k : ℕ} {x : ℕ → Ordinal.{u}} (hx : Sol (chain J k) x) : ∀ i ≤ k, ω ^ (ω ^ J * i : Ordinal.{u}) ≤ x i := by
  obtain ⟨h0, h⟩ := (chain_iff J k x).mp hx
  intro i
  induction i with
  | zero => intro _; rw [Nat.cast_zero, mul_zero, opow_zero]; exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0)
  | succ i ih =>
    intro l
    rw [← h i l, Nat.cast_add, Nat.cast_one, mul_add, mul_one, opow_add]
    exact mul_le_mul_left (ih (Nat.le_of_succ_le l)) _

/-- **The bound ω^(ω^(J+1)) is the best one.** -/
theorem bound_sharp (J : ℕ) {δ : Ordinal.{u}} (l : δ < ω ^ (ω ^ (J+1) : Ordinal.{u})) :
    ∃ S : Sys, Upto S J ∧ (∃ x : ℕ → Ordinal.{u}, Sol S x) ∧ ∀ x : ℕ → Ordinal.{u}, Sol S x → ∃ a, δ ≤ x a := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, δ ≤ ω ^ (ω ^ J * k : Ordinal.{u}) := by
    by_cases z : δ = 0
    · exact ⟨0, z ▸ zero_le⟩
    · obtain ⟨k, hk⟩ := w_nat ((lt_opow_iff_log_lt one_lt_omega0 z).mp l)
      exact ⟨k, ((lt_opow_iff_log_lt one_lt_omega0 z).mpr hk).le⟩
  exact ⟨chain J k, chain_upto J k, ⟨_, chain_solv J k⟩, fun x hx => ⟨k, hk.trans (chain_ge hx k le_rfl)⟩⟩

/-- **There need not be a least solution**: "not x₀ + x₁ = x₂" is solvable, and no solution is below all others. -/
theorem no_least : (∃ x : ℕ → Ordinal.{u}, Sol [(.add 0 1 2, false)] x) ∧
    ¬ ∃ x : ℕ → Ordinal.{u}, Sol [(.add 0 1 2, false)] x ∧ ∀ y : ℕ → Ordinal.{u}, Sol [(.add 0 1 2, false)] y → ∀ a, x a ≤ y a := by
  have s (x : ℕ → Ordinal.{u}) : Sol [(.add 0 1 2, false)] x ↔ x 0 + x 1 ≠ x 2 := by simp [Sol, Atom.holds]
  have s1 : Sol [(.add 0 1 2, false)] fun a : ℕ => if a = 0 then (1 : Ordinal.{u}) else 0 := (s _).mpr (by simp)
  have s2 : Sol [(.add 0 1 2, false)] fun a : ℕ => if a = 2 then (1 : Ordinal.{u}) else 0 := (s _).mpr (by simp)
  refine ⟨⟨_, s1⟩, fun ⟨x, hx, H⟩ => (s x).mp hx ?_⟩
  have a0 : x 0 = 0 := by simpa using H _ s2 0
  have a1 : x 1 = 0 := by simpa using H _ s1 1
  have a2 : x 2 = 0 := by simpa using H _ s1 2
  rw [a0, a1, a2, add_zero]

/-! ### Why products of two unknowns are left out -/

/-- x is a natural number iff 1 + x = x + 1. So with products x·y = z among the atoms every polynomial equation in natural numbers would be a system. -/
theorem nat_iff (x : Ordinal.{u}) : 1 + x = x + 1 ↔ x < ω := by
  constructor
  · intro e
    refine not_le.mp fun l => ?_
    rw [one_add_of_omega0_le l] at e
    exact (Order.lt_add_one_iff.mpr (le_refl x)).ne e
  · intro l
    obtain ⟨n, rfl⟩ := lt_omega0.mp l
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.add_comm]

end LogicUnity.CrossRepo.OrdSys
