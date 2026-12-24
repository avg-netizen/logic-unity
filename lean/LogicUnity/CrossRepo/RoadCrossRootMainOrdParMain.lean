import LogicUnity.CrossRepo.RoadCrossRootMainOrdParCopy
import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysProg
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Systems with parameters: solvability does not depend on them

* `solvP_iff`, `solvP_same`: over parameters of the class `Good`, S has a solution iff the list `solsP n S` is not empty; so solvability is the same for all of them.
* `solsP_primrec`, `solvP_primrec`: the programs, in n and S.
* `pullP_lt`: below every solution there is one with values below α_{n-1}·ω^(ω^(J+1)).
* `good_iff`: α is good iff 1 < α and α is closed under each map x ↦ x·ω^(ω^j). `good_max`: iff each system has the same answer over α as over ω^(ω^ω).
* `good_club`, `club_form`, `club_max`: the good ordinals below an uncountable cardinal κ are a club; the statement in the form "there is a club"; for regular κ it is
  the largest club with this property.
-/

namespace LogicUnity.CrossRepo.OrdPar
open Ordinal Cardinal
open LogicUnity.CrossRepo.OrdSys
open LogicUnity.CrossRepo.MainMeasCalc (Nm val val_dl)
open LogicUnity.CrossRepo.MainMeasSum (Tm)
open LogicUnity.CrossRepo.MainMeasOt (place)
open LogicUnity.CrossRepo.MainMeasPat (Cd Dat nmA)
open LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

universe u v

/-! ### Solvability -/

theorem below_minP {n : ℕ} {S : Sys} {α x : ℕ → Ordinal.{u}} (hα : Par n α) (hx : SolP n S α x) : ∃ y, MinP n S α y ∧ ∀ a, y a ≤ x a := by
  obtain ⟨φ, hφ, e⟩ := par_sd hα
  have s (y : ℕ → Ordinal.{u}) : SolP n S α y ↔ SolP n S (sd φ) y := and_congr_right fun _ => forall₂_congr fun i hi => by rw [e i hi]
  let N := max n (wd S)
  let Q : Set (Fin N → Ordinal.{u}) := {z | ∃ y, SolP n S α y ∧ (∀ a, y a ≤ x a) ∧ (∀ a, N ≤ a → y a = 0) ∧ ∀ a : Fin N, y a = z a}
  obtain ⟨w, len, h0, l0, -⟩ := pullN (upto_bj S) ((s x).mp hx)
  have z0 (a : ℕ) (ha : N ≤ a) : ord φ (nmA w a) = 0 := by rw [nmA, List.getD_eq_default _ _ (len ▸ ha)]; rfl
  obtain ⟨z, ⟨y, hy, l, o, e'⟩, H⟩ := (wellFounded_lt (α := Fin N → Ordinal.{u})).has_min Q ⟨_, _, (s _).mpr h0, l0, z0, fun _ => rfl⟩
  refine ⟨y, ⟨hy, fun y' hy' l' => ?_⟩, l⟩
  have o' (a : ℕ) (ha : N ≤ a) : y' a = 0 := nonpos_iff_eq_zero.mp ((l' a).trans (o a ha).le)
  have nl := H (fun a => y' a) ⟨y', hy', fun a => (l' a).trans (l a), o', fun _ => rfl⟩
  have le : (fun a : Fin N => y' a) ≤ z := fun a => (l' a).trans (e' a).le
  have eq : (fun a : Fin N => y' a) = z := (eq_or_lt_of_le le).resolve_right nl
  funext a
  by_cases ha : a < N
  · exact (congrFun eq ⟨a, ha⟩).trans (e' ⟨a, ha⟩).symm
  · rw [o a (not_lt.mp ha), o' a (not_lt.mp ha)]

/-- **S has a solution over the parameters α iff the list is not empty.** -/
theorem solvP_iff {n : ℕ} {α : ℕ → Ordinal.{u}} (hα : Par n α) (S : Sys) : (∃ x, SolP n S α x) ↔ solsP n S ≠ [] := by
  constructor
  · rintro ⟨x, hx⟩ e
    obtain ⟨y, m, -⟩ := below_minP hα hx
    obtain ⟨v, hv, -⟩ := (minP_iff hα S y).mp m
    rw [e] at hv; exact List.not_mem_nil hv
  · intro ne
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨_, ((minP_iff hα S _).mpr ⟨v, hv, rfl⟩).1⟩

/-- **Solvability does not depend on the parameters.** -/
theorem solvP_same {n : ℕ} {α : ℕ → Ordinal.{u}} {β : ℕ → Ordinal.{v}} (hα : Par n α) (hβ : Par n β) (S : Sys) :
    (∃ x, SolP n S α x) ↔ ∃ x, SolP n S β x := (solvP_iff hα S).trans (solvP_iff hβ S).symm

/-! ### Programs -/

theorem datP_primrec : Primrec fun p : ℕ × Sys => datP p.1 p.2 := by
  have d := dat_primrec.comp (Primrec.snd (α := ℕ) (β := Sys))
  have c {k : ℕ} {b : Bool} : Primrec fun i : ℕ => (((k, i, i, i), b) : Cd × Bool) := .pair (.pair (.const k) (.pair .id (.pair .id .id))) (.const b)
  have f1 : Primrec parF := Primrec.list_cons.comp c (Primrec.list_cons.comp c (Primrec.list_cons.comp c (.const [])))
  have f2 : Primrec parL := Primrec.list_map Primrec.list_range
    (Primrec.pair (.pair (.const 0) (.pair .snd (.pair .fst .snd))) (.const true)).to₂
  have r : Primrec fun p : ℕ × Sys => List.range p.1 := Primrec.list_range.comp .fst
  exact (Primrec.nat_max.comp .fst (Primrec.fst.comp d)).pair (Primrec.list_append.comp (Primrec.snd.comp d)
    (Primrec.list_append.comp (Primrec.list_flatMap r (f1.comp .snd).to₂) (Primrec.list_flatMap r (f2.comp .snd).to₂)))

/-- **The list of normal forms is primitive recursive in n and S.** -/
theorem solsP_primrec : Primrec fun p : ℕ × Sys => solsP p.1 p.2 := minCop_primrec.comp datP_primrec

/-- **Solvability over n parameters is primitive recursive in n and S.** -/
theorem solvP_primrec : PrimrecPred fun p : ℕ × Sys => ∀ α : ℕ → Ordinal.{u}, Par p.1 α → ∃ x, SolP p.1 p.2 α x := by
  have : PrimrecPred fun p : ℕ × Sys => 0 < (solsP p.1 p.2).length := Primrec.nat_lt.comp (.const 0) (Primrec.list_length.comp solsP_primrec)
  refine this.of_eq fun p => List.length_pos_iff.trans ⟨fun h α hα => (solvP_iff hα p.2).mpr h, fun h => ?_⟩
  exact (solvP_iff (sd_par nat_mono.{u} p.1) p.2).mp (h _ (sd_par nat_mono p.1))

/-! ### The size of the solutions -/

/-- **Below every solution there is one with values below α_m·ω^(ω^(J+1))**, where α_m is the last parameter. -/
theorem pullP_lt {m : ℕ} {S : Sys} {J : ℕ} (hJ : Upto S J) {α x : ℕ → Ordinal.{u}} (hα : Par (m+1) α) (hx : SolP (m+1) S α x) :
    ∃ y, SolP (m+1) S α y ∧ (∀ a, y a ≤ x a) ∧ ∀ a, y a < α m * ω ^ (ω ^ (J+1) : Ordinal.{u}) := by
  obtain ⟨φ, hφ, e⟩ := par_sd hα
  have s (y : ℕ → Ordinal.{u}) : SolP (m+1) S α y ↔ SolP (m+1) S (sd φ) y := and_congr_right fun _ => forall₂_congr fun i hi => by rw [e i hi]
  obtain ⟨w, -, hw, le, low⟩ := pullN hJ ((s x).mp hx)
  refine ⟨_, (s _).mpr hw, le, fun a => ?_⟩
  rw [e m (Nat.lt_succ_self m), sd, ← opow_add]
  refine MainMeasSum.sm_lt (xp_right hφ) fun t ht => ?_
  obtain ⟨h1, h2⟩ := low a
  refine ((add_lt_add_iff_left _).mpr (h2 t ht)).trans_le (add_le_add_left (mul_le_mul_right ?_ _) _)
  obtain ⟨o, l⟩ := t
  cases o with
  | none => exact zero_le
  | some i => exact add_le_add_right (hφ.monotone (Nat.le_of_lt_succ (h1 _ ht i rfl))) _

/-! ### Which ordinals are the parameters -/

/-- **α is ω^(ω^ω·γ) with γ ≠ 0 iff 1 < α and α is closed under x ↦ x·ω^(ω^j) for all j.** -/
theorem good_iff (α : Ordinal.{u}) : Good α ↔ 1 < α ∧ ∀ j : ℕ, ∀ β < α, β * ω ^ (ω ^ j : Ordinal.{u}) < α := by
  constructor
  · rintro ⟨γ, h0, rfl⟩
    refine ⟨one_lt_opow.mpr ⟨one_lt_omega0, mul_ne_zero (opow_pos _ omega0_pos).ne' h0⟩, fun j β l => ?_⟩
    obtain ⟨L, d, rfl⟩ := exps β
    match L, d, l with
    | [], _, _ => change 0 * _ < _; rw [zero_mul]; exact opow_pos _ omega0_pos
    | a :: L, d, l =>
      rw [sm_mul (φ := id) (List.pairwise_cons.mp d).1 j]
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr (jump (dvd_mul_right _ _) (w_om j)
        ((opow_lt_opow_iff_right one_lt_omega0).mp ((le_self_add : ω ^ a ≤ _).trans_lt l)))
  · rintro ⟨h1, H⟩
    have two (β : Ordinal.{u}) (l : β < α) : β + β < α := by
      refine lt_of_le_of_lt ?_ (H 0 β l)
      have e : β + β = β * ((2 : ℕ) : Ordinal.{u}) := by rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [pow_zero, opow_one, e]
      exact mul_le_mul_right (natCast_lt_omega0 2).le _
    have ad : IsPrincipal (· + ·) α := isPrincipal_add_iff_add_self_lt.mpr two
    rcases isPrincipal_add_iff_zero_or_omega0_opow.mp ad with rfl | ⟨f, e⟩
    · exact absurd h1 not_lt_zero
    replace e : α = ω ^ f := e.symm
    subst e
    have p : (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ≠ 0 := (opow_pos _ omega0_pos).ne'
    have hf : ω ^ (ω : Ordinal.{u}) * (f / ω ^ (ω : Ordinal.{u})) = f := by
      refine le_antisymm (Ordinal.mul_div_le _ _) (not_lt.mp fun l => ?_)
      have g := Ordinal.mod_lt f p
      obtain ⟨j, hj⟩ : ∃ j : ℕ, f % ω ^ (ω : Ordinal.{u}) < ω ^ j := by
        obtain ⟨c, hc, l⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp g
        obtain ⟨j, rfl⟩ := lt_omega0.mp hc
        exact ⟨j, by rwa [opow_natCast] at l⟩
      have := H j _ ((opow_lt_opow_iff_right one_lt_omega0).mpr l)
      rw [← opow_add, opow_lt_opow_iff_right one_lt_omega0] at this
      conv at this => rhs; rw [← Ordinal.div_add_mod f (ω ^ (ω : Ordinal.{u}))]
      exact absurd ((add_lt_add_iff_left _).mp this) hj.not_gt
    refine ⟨_, fun z => ?_, by rw [hf]⟩
    rw [z, mul_zero] at hf
    rw [← hf, opow_zero] at h1
    exact lt_irrefl _ h1

/-- One parameter. -/
theorem par_one {α : Ordinal.{u}} : Par 1 (fun _ => α) ↔ Good α :=
  ⟨fun h => h.1 0 Nat.one_pos, fun h => ⟨fun _ _ => h, fun j hj i hi => absurd (hi.trans hj) (by omega)⟩⟩

/-- **The class cannot be enlarged**: α is in it iff each system with one parameter has the same answer over α as over some fixed member β. -/
theorem good_max {α : Ordinal.{u}} {β : Ordinal.{v}} (hβ : Good β) :
    Good α ↔ ∀ S : Sys, (∃ x, SolP 1 S (fun _ => α) x) ↔ ∃ x, SolP 1 S (fun _ => β) x := by
  refine ⟨fun h => solvP_same (par_one.mpr h) (par_one.mpr hβ), fun H => (good_iff α).mpr ⟨?_, fun j δ l => ?_⟩⟩
  · obtain ⟨x, h1, h2⟩ := (H [(.one 1, true), (.lt 1 0, true)]).mpr ⟨fun a => if a = 0 then β else 1, by
      have := ((good_iff β).mp hβ).1
      simpa [SolP, Sol, Atom.holds] using this⟩
    simp only [Sol, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Atom.holds, iff_true] at h1
    have e : x 0 = α := h2 0 Nat.one_pos
    rw [← e, ← h1.1]; exact h1.2
  · by_contra c
    obtain ⟨x, h1, h2⟩ := (H [(.lt 1 0, true), (.mul j 1 2, true), (.lt 2 0, false)]).mp
      ⟨fun a => if a = 0 then α else if a = 1 then δ else δ * ω ^ (ω ^ j : Ordinal.{u}), by
        simpa [SolP, Sol, Atom.holds] using ⟨l, not_lt.mp c⟩⟩
    simp only [Sol, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Atom.holds, iff_true, Bool.false_eq_true, iff_false] at h1
    obtain ⟨a1, a2, a3⟩ := h1
    have e : x 0 = β := h2 0 Nat.one_pos
    rw [e] at a1 a3
    exact a3 (a2 ▸ ((good_iff β).mp hβ).2 j _ a1)

/-! ### The club -/

section
variable {κ : Cardinal.{u}} (h : ℵ₀ < κ)
include h

theorem opow_lt' {a : Ordinal.{u}} (ha : a < κ.ord) : ω ^ a < κ.ord :=
  isPrincipal_opow_ord h.le (by rw [← ord_aleph0]; exact ord_lt_ord.mpr h) ha

theorem om_lt : (ω : Ordinal.{u}) < κ.ord := by rw [← ord_aleph0]; exact ord_lt_ord.mpr h

/-- **The good ordinals below an uncountable cardinal are a club.** -/
theorem good_club : IsClub {c : Set.Iio κ.ord | Good (c : Ordinal.{u})} := by
  constructor
  · intro d hd ne _ a ha
    have up {β : Ordinal.{u}} (l : β < a) : ∃ c ∈ d, β < (c : Ordinal.{u}) ∧ (c : Ordinal.{u}) ≤ a := by
      obtain ⟨c, hc, l'⟩ := (lt_isLUB_iff ha).mp (show (⟨β, l.trans a.2⟩ : Set.Iio κ.ord) < a from l)
      exact ⟨c, hc, l', ha.1 hc⟩
    obtain ⟨c, hc⟩ := ne
    refine (good_iff _).mpr ⟨((good_iff _).mp (hd hc)).1.trans_le (ha.1 hc), fun j β l => ?_⟩
    obtain ⟨c, hc, l1, l2⟩ := up l
    exact (((good_iff _).mp (hd hc)).2 j β l1).trans_le l2
  · rintro ⟨β, hβ⟩
    have b1 : ω ^ (ω : Ordinal.{u}) * (1 + β) < κ.ord :=
      isPrincipal_mul_ord h.le (opow_lt' h (om_lt h)) (isPrincipal_add_ord h.le (one_lt_omega0.trans (om_lt h)) hβ)
    refine ⟨⟨_, opow_lt' h b1⟩, ⟨1 + β, (zero_lt_one.trans_le le_self_add).ne', rfl⟩, ?_⟩
    change β ≤ ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + β))
    exact (le_add_self : β ≤ 1 + β).trans ((Ordinal.le_mul_right _ (opow_pos _ omega0_pos)).trans (right_le_opow _ one_lt_omega0))

/-- Normal forms in parameters below κ are below κ. -/
theorem numP_lt {n : ℕ} {α : ℕ → Ordinal.{u}} (hα : ∀ i < n, α i < κ.ord) : ∀ {L : Tm ℕ}, Low n L → numP α L < κ.ord
  | [], _ => (zero_le.trans_lt (om_lt h) : (0 : Ordinal.{u}) < κ.ord)
  | (o, l) :: L, H => by
    simp only [numP, List.map_cons, List.sum_cons]
    refine isPrincipal_add_ord h.le ?_ (numP_lt hα (L := L) fun t ht => H t (List.mem_cons_of_mem _ ht))
    refine isPrincipal_mul_ord h.le ?_ ?_
    · cases o with
      | none => exact one_lt_omega0.trans (om_lt h)
      | some i => exact hα i (H _ List.mem_cons_self i rfl)
    · rw [← val_sum]; exact opow_lt' h ((val_dl l).trans (opow_lt' h (om_lt h)))

/-- **The form with a club.** One club C of κ, the same for all systems, and one program `solsP` for all κ: for α₀ < … < α_{n-1} in C the minimal solutions of S are the
normal forms of `solsP n S` in α, they are below κ, and S is solvable, in κ or in the ordinals, iff this list is not empty. -/
theorem club_form : ∃ C : Set (Set.Iio κ.ord), IsClub C ∧ ∀ (n : ℕ) (S : Sys) (α : ℕ → Ordinal.{u}),
    (∀ i < n, ∃ c ∈ C, α i = (c : Ordinal.{u})) → (∀ j < n, ∀ i < j, α i < α j) →
      (∀ x, MinP n S α x ↔ ∃ v ∈ solsP n S, x = valP α v) ∧ (∀ x, MinP n S α x → ∀ a, x a < κ.ord) ∧
      ((∃ x, SolP n S α x) ↔ solsP n S ≠ []) ∧ ((∃ x, SolP n S α x ∧ ∀ a, x a < κ.ord) ↔ solsP n S ≠ []) := by
  refine ⟨_, good_club h, fun n S α h1 h2 => ?_⟩
  have hα : Par n α := ⟨fun i hi => by obtain ⟨c, hc, e⟩ := h1 i hi; exact e ▸ hc, h2⟩
  have lt (x : ℕ → Ordinal.{u}) (m : MinP n S α x) (a : ℕ) : x a < κ.ord := by
    obtain ⟨v, hv, rfl⟩ := (minP_iff hα S x).mp m
    exact numP_lt h (fun i hi => by obtain ⟨c, -, e⟩ := h1 i hi; exact e ▸ c.2) (sols_low hv a)
  refine ⟨minP_iff hα S, lt, solvP_iff hα S, fun ⟨x, hx, _⟩ => (solvP_iff hα S).mp ⟨x, hx⟩, fun ne => ?_⟩
  obtain ⟨x, hx⟩ := (solvP_iff hα S).mpr ne
  obtain ⟨y, m, -⟩ := below_minP hα hx
  exact ⟨y, m.1, lt y m⟩

end

/-- **For regular κ it is the largest such club**: if every system with one parameter has the same answer on all of a club C, then C has only good members. -/
theorem club_max {κ : Cardinal.{u}} (r : κ.IsRegular) (h : ℵ₀ < κ) {C : Set (Set.Iio κ.ord)} (hC : IsClub C)
    (H : ∀ S : Sys, ∀ a ∈ C, ∀ b ∈ C, (∃ x, SolP 1 S (fun _ => (a : Ordinal.{u})) x) ↔ ∃ x, SolP 1 S (fun _ => (b : Ordinal.{u})) x) :
    ∀ c ∈ C, Good (c : Ordinal.{u}) := by
  have cof : Order.cof (Set.Iio κ.ord) ≠ ℵ₀ := by
    have : Order.cof (Set.Iio κ.ord) = Cardinal.lift.{u+1} κ := by rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, r.cof_ord]
    rw [this]; exact fun e => h.ne' (Cardinal.lift_injective (e.trans Cardinal.lift_aleph0.symm))
  obtain ⟨b, ⟨hb, gb⟩, -⟩ := (IsClub.inter cof hC (good_club h)).isCofinal ⟨0, zero_le.trans_lt (om_lt h)⟩
  exact fun c hc => (good_max gb).mpr fun S => H S c hc b hb

end LogicUnity.CrossRepo.OrdPar
