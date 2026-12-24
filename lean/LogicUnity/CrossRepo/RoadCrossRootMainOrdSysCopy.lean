import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysPull

/-!
# Systems are patterns

A system S is read as a pattern `dat S` of the calculus with + and x ↦ x·ω^(ω^j). Over any linear order X with a strictly increasing map φ into the ordinals,
a tuple of names is a copy of the pattern iff its ordinals are a solution of S (`cop_ord`, `isCp_ord`).
`solv_calc`: the calculus alone shows that a solvable system, with values as large as one likes, has a solution below ω^(ω^ω·(1+ω)); this bound is not the best one.
-/

namespace LogicUnity.CrossRepo.OrdSys
open Ordinal Cardinal
open LogicUnity.CrossRepo.MainMeasSum (Tm nrm pt pt_eq_iff cmp_iff iadd iadd_pt imul plus all_named)
open LogicUnity.CrossRepo.MainMeasOt (Onto onto_type onto_nat)
open LogicUnity.CrossRepo.MainMeasPat (Cd Dat In nmA pts holds fact)
open LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

universe u v w

/-- The code of an atom. -/
def code : Atom → Cd
  | .lt a b => (0, a, b, a)
  | .add a b c => (1, a, b, c)
  | .mul j a b => (j + 5, a, b, a)
  | .one a => (3, a, a, a)

/-- **The pattern of a system.** -/
def dat (S : Sys) : Dat := (wd S, S.map fun f => (code f.1, f.2))

theorem code_in {n : ℕ} : ∀ {f : Atom}, f.top ≤ n → In n (code f)
  | .lt a b, h => by have h : max a b + 1 ≤ n := h; exact ⟨show a < n by omega, show b < n by omega, show a < n by omega⟩
  | .add a b c, h => by have h : max a (max b c) + 1 ≤ n := h; exact ⟨show a < n by omega, show b < n by omega, show c < n by omega⟩
  | .mul j a b, h => by have h : max a b + 1 ≤ n := h; exact ⟨show a < n by omega, show b < n by omega, show a < n by omega⟩
  | .one _, h => ⟨h, h, h⟩

section
variable {θ : Cardinal.{w}} (r : θ.IsRegular) (h : ℵ₀ < θ) {X : Type v} [LinearOrder X] {φ : X → Ordinal.{u}}

/-- **An atom is true of names iff it is true of their ordinals.** -/
theorem fact_ord (hφ : StrictMono φ) {n : ℕ} (v : ℕ → Tm X) : ∀ {f : Atom} (hc : In n (code f)),
    fholds r h (fun a : Fin n => pt r h (v a)) (factx (code f) hc) ↔ f.holds fun a => ord φ (v a)
  | .lt a b, _ => (cmp_iff r h _ _).symm.trans (cmp_ord hφ _ _)
  | .add a b c, _ => by
    change iadd r h (pt r h (v a)) (pt r h (v b)) = pt r h (v c) ↔ ord φ (v a) + ord φ (v b) = ord φ (v c)
    rw [iadd_pt, pt_eq_iff, nrm_ord hφ, ord_append]
  | .mul j a b, hc => by
    have e : factx (code (.mul j a b)) hc = .mul j ⟨a, hc.1⟩ ⟨b, hc.2.1⟩ := by
      have h1 : ¬ j + 5 < 4 := by omega
      have h2 : j + 5 ≠ 4 := by omega
      simp only [factx, code, h1, h2, if_false, Nat.add_sub_cancel]
    rw [e]
    change imul r h j (pt r h (v a)) = pt r h (v b) ↔ ord φ (v a) * _ = ord φ (v b)
    rw [imul_name, pt_eq_iff, nrm_ord hφ, ord_mul hφ]
  | .one a, _ => by
    change pt r h (v a) = pt r h [(none, [])] ↔ ord φ (v a) = 1
    rw [pt_eq_iff, nrm_ord hφ, ord_one]

/-- **Copies of the pattern are solutions.** -/
theorem cop_ord (hφ : StrictMono φ) (S : Sys) (v : ℕ → Tm X) :
    Cop r h (patx (dat S)) (fun a => pt r h (v a)) ↔ Sol S fun a => ord φ (v a) := by
  constructor
  · intro H f hf
    have hc : In (dat S).1 (code f.1) := code_in (top_le hf)
    exact (fact_ord r h hφ v hc).symm.trans (H (factx (code f.1) hc, f.2) (mem_patx.mpr ⟨_, List.mem_map_of_mem hf, hc, rfl⟩))
  · intro H g hg
    obtain ⟨c, hf, hc, rfl⟩ := mem_patx.mp hg
    obtain ⟨f, hm, rfl⟩ := List.mem_map.mp hf
    exact (fact_ord r h hφ v hc).trans (H f hm)

end

/-- Seed i of the names over ℕ is ω^(ω^ω·(1+i)). -/
noncomputable abbrev nat (i : ℕ) : Ordinal.{u} := i

theorem nat_mono : StrictMono nat.{u} := fun _ _ l => Nat.cast_lt.mpr l

theorem isCp_ord (S : Sys) (v : List (Tm ℕ)) : IsCp (dat S) v ↔ Sol S fun a => ord nat.{u} (nmA v a) :=
  (isCp_iff isRegular_aleph_one.{0} aleph0_lt_aleph_one (dat S) v).trans (cop_ord _ _ nat_mono S fun a => nmA v a)

/-- Solutions depend only on the variables of the system. -/
theorem sol_congr {S : Sys} {x y : ℕ → Ordinal.{u}} (e : ∀ a < wd S, x a = y a) (hx : Sol S x) : Sol S y := fun f hf => by
  refine Iff.trans ?_ (hx f hf)
  obtain ⟨h1, h2, h3⟩ := code_in (top_le hf)
  obtain ⟨f, s⟩ := f
  cases f <;> simp only [Atom.holds] <;> simp only [code] at h1 h2 h3 <;> rw [e _ h1] <;> first | rw [e _ h2, e _ h3] | rw [e _ h2]

/-- **By the calculus alone**: whatever the size of a solution, and in whatever universe, there is one below ω^(ω^ω·(1+ω)). -/
theorem solv_calc {S : Sys} {x : ℕ → Ordinal.{w}} (hx : Sol S x) :
    ∃ y : ℕ → Ordinal.{u}, Sol S y ∧ ∀ a, y a < ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + ω)) := by
  let α : Ordinal.{w} := max ω (Order.succ (⨆ a, x a))
  have : Infinite α.ToType := by
    rw [← Cardinal.aleph0_le_mk_iff, mk_toType, ← card_omega0]; exact card_le_card (le_max_left _ _)
  have H : Onto (fun a : α.ToType => typein (α := α.ToType) (· < ·) a) α := by
    have := onto_type α.ToType
    rwa [type_toType] at this
  have big (a : ℕ) : x a < ω ^ (ω ^ (ω : Ordinal.{w}) * (1 + α)) := by
    have l : x a < α := (Order.lt_succ_of_le (Ordinal.le_iSup x a)).trans_le (le_max_right _ _)
    refine l.trans_le ((right_le_opow _ one_lt_omega0).trans (opow_le_opow_right omega0_pos ?_))
    exact (le_add_self : α ≤ 1 + α).trans (Ordinal.le_mul_right _ (pw_pos' _))
  choose v hv using fun a => ord_onto H (big a)
  have c := (cop_ord isRegular_aleph_one.{0} aleph0_lt_aleph_one H.1 S v).mpr (by simpa only [hv] using hx)
  obtain ⟨w, -, hw⟩ := (occ_infinite isRegular_aleph_one.{0} aleph0_lt_aleph_one (dat S)).mpr ⟨_, c⟩
  refine ⟨fun a => ord nat (nmA w a), (isCp_ord S w).mp hw, fun a => ?_⟩
  exact ord_lt onto_nat _

end LogicUnity.CrossRepo.OrdSys
