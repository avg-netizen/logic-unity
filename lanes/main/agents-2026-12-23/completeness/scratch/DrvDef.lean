import LogicUnity.CrossRepo.RoadWeakBaseSynDef

/-!
# WEAK BASE: derivations in second-order arithmetic, and soundness

**`Drv Γ φ`**: a natural deduction calculus with twelve rules for the formulas of `RoadWeakBaseSynDef`; Γ is a finite list of assumptions. Formulas and assumptions have the same free variables, n for numbers and k for
sets. `∀`-introduction works with a new variable number 0, and the assumptions are shifted (`upN`, `upS`), so "the variable does not occur in the assumptions" is built in.
No rule mentions truth or structures. A derivation is a finite tree: `Drv` is an inductive predicate, and every rule has at most two premises.

Equality is for numbers only: reflexivity and replacement of equals in any formula. The language has no equality of sets, so there is no rule and no axiom for it; equality of sets would be the abbreviation `∀x (x ∈ X ↔ x ∈ Y)`.
No rule says that a set exists: with k = 0 no set variable is available for `∀`-elimination. This fits structures without sets.

* `Prv T φ`: φ has a derivation from finitely many formulas of T.
* **`Drv.sound`, `Prv.sound`, `Prv.soundS`**: what is derivable from T is true in every model of T, also for two-sorted structures.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-- Room for one more number variable number 0. -/
def Fml.upN {n k : ℕ} (φ : Fml Tm n k) : Fml Tm (n+1) k := φ.sub (fun i => .var i.succ) id
/-- φ(X), for the set variable number 0. -/
def Fml.atS {n k : ℕ} (φ : Fml Tm n (k+1)) (X : Fin k) : Fml Tm n k := φ.sub Tm.var (Fin.cons X id)

/-- **The derivations.** -/
inductive Drv : {n k : ℕ} → List (Fml Tm n k) → Fml Tm n k → Prop
  /-- an assumption -/
  | ax {n k : ℕ} {Γ : List (Fml Tm n k)} {φ : Fml Tm n k} : φ ∈ Γ → Drv Γ φ
  | andI {n k : ℕ} {Γ : List (Fml Tm n k)} {φ ψ : Fml Tm n k} : Drv Γ φ → Drv Γ ψ → Drv Γ (φ ⋏ ψ)
  | andL {n k : ℕ} {Γ : List (Fml Tm n k)} {φ ψ : Fml Tm n k} : Drv Γ (φ ⋏ ψ) → Drv Γ φ
  | andR {n k : ℕ} {Γ : List (Fml Tm n k)} {φ ψ : Fml Tm n k} : Drv Γ (φ ⋏ ψ) → Drv Γ ψ
  /-- if φ leads to a contradiction, then not φ -/
  | notI {n k : ℕ} {Γ : List (Fml Tm n k)} {φ ψ : Fml Tm n k} : Drv (φ :: Γ) ψ → Drv (φ :: Γ) ∼ψ → Drv Γ ∼φ
  /-- if not φ leads to a contradiction, then φ -/
  | raa {n k : ℕ} {Γ : List (Fml Tm n k)} {φ ψ : Fml Tm n k} : Drv (∼φ :: Γ) ψ → Drv (∼φ :: Γ) ∼ψ → Drv Γ φ
  | allI {n k : ℕ} {Γ : List (Fml Tm n k)} {φ : Fml Tm (n+1) k} : Drv (Γ.map Fml.upN) φ → Drv Γ φ.all
  | allE {n k : ℕ} {Γ : List (Fml Tm n k)} {φ : Fml Tm (n+1) k} (t : Tm n) : Drv Γ φ.all → Drv Γ (φ.at t)
  | allSI {n k : ℕ} {Γ : List (Fml Tm n k)} {φ : Fml Tm n (k+1)} : Drv (Γ.map Fml.upS) φ → Drv Γ φ.allS
  | allSE {n k : ℕ} {Γ : List (Fml Tm n k)} {φ : Fml Tm n (k+1)} (X : Fin k) : Drv Γ φ.allS → Drv Γ (φ.atS X)
  | eqI {n k : ℕ} {Γ : List (Fml Tm n k)} (t : Tm n) : Drv Γ (t ≐ t)
  /-- equals may be replaced -/
  | eqE {n k : ℕ} {Γ : List (Fml Tm n k)} {s t : Tm n} (φ : Fml Tm (n+1) k) : Drv Γ (s ≐ t) → Drv Γ (φ.at s) → Drv Γ (φ.at t)

/-- **φ is derivable from T**: from a finite list of formulas of T. -/
def Prv {n k : ℕ} (T : Set (Fml Tm n k)) (φ : Fml Tm n k) : Prop := ∃ Γ : List (Fml Tm n k), (∀ ψ ∈ Γ, ψ ∈ T) ∧ Drv Γ φ

/-! ### Soundness -/

section
variable {𝔐 : Model.{u}} {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}
theorem sat_upN (φ : Fml Tm n k) (x : 𝔐.N) : Sat φ.upN (cns x v) V ↔ Sat φ v V := sat_sub φ _ _ _ _
theorem sat_atS (φ : Fml Tm n (k+1)) (X : Fin k) : Sat (φ.atS X) v V ↔ Sat φ v (cns (V X) V) := by
  refine (sat_sub φ _ _ _ _).trans (iff_of_eq ?_); congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
end

/-- **Soundness.** -/
theorem Drv.sound {𝔐 : Model.{u}} {n k : ℕ} {Γ : List (Fml Tm n k)} {φ : Fml Tm n k} (d : Drv Γ φ) : ∀ (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets), (∀ ψ ∈ Γ, Sat ψ v V) → Sat φ v V := by
  induction d with
  | ax h => exact fun v V H => H _ h
  | andI _ _ a b => exact fun v V H => ⟨a v V H, b v V H⟩
  | andL _ a => exact fun v V H => (a v V H).1
  | andR _ a => exact fun v V H => (a v V H).2
  | notI _ _ a b => exact fun v V H h => b v V (List.forall_mem_cons.mpr ⟨h, H⟩) (a v V (List.forall_mem_cons.mpr ⟨h, H⟩))
  | raa _ _ a b => exact fun v V H => by_contra fun h => b v V (List.forall_mem_cons.mpr ⟨h, H⟩) (a v V (List.forall_mem_cons.mpr ⟨h, H⟩))
  | allI _ a => exact fun v V H x => a _ V (List.forall_mem_map.mpr fun ψ h => (sat_upN ψ x).mpr (H ψ h))
  | allE t _ a => exact fun v V H => (sat_at _ t).mpr (a v V H _)
  | allSI _ a => exact fun v V H X => a v _ (List.forall_mem_map.mpr fun ψ h => (sat_upS ψ X).mpr (H ψ h))
  | allSE X _ a => exact fun v V H => (sat_atS _ X).mpr (a v V H _)
  | eqI t => exact fun v V H => rfl
  | eqE φ _ _ a b => exact fun v V H => (sat_at φ _).mpr ((show ev _ v = ev _ v from a v V H) ▸ (sat_at φ _).mp (b v V H))

theorem Prv.sound {T : Set Sentence} {φ : Sentence} (h : Prv T φ) : Ent.{u} T φ := fun _ m => by
  obtain ⟨Γ, h, d⟩ := h; exact d.sound _ _ fun ψ hψ => m ψ (h ψ hψ)
/-- **Soundness for all two-sorted structures.** -/
theorem Prv.soundS {T : Set Sentence} {φ : Sentence} (h : Prv T φ) (A : Str.{u}) (m : ∀ ψ ∈ T, SatS A ψ nil nil) : SatS A φ nil nil := (ent_iff_str T φ).mp h.sound A m

/-! ### Simple properties -/

theorem Drv.weak {n k : ℕ} {Γ : List (Fml Tm n k)} {φ : Fml Tm n k} (d : Drv Γ φ) : ∀ {Δ : List (Fml Tm n k)}, Γ ⊆ Δ → Drv Δ φ := by
  induction d with
  | ax h => exact fun s => .ax (s h)
  | andI _ _ a b => exact fun s => .andI (a s) (b s)
  | andL _ a => exact fun s => .andL (a s)
  | andR _ a => exact fun s => .andR (a s)
  | notI _ _ a b => exact fun s => .notI (a (List.cons_subset_cons _ s)) (b (List.cons_subset_cons _ s))
  | raa _ _ a b => exact fun s => .raa (a (List.cons_subset_cons _ s)) (b (List.cons_subset_cons _ s))
  | allI _ a => exact fun s => .allI (a (List.map_subset _ s))
  | allE t _ a => exact fun s => .allE t (a s)
  | allSI _ a => exact fun s => .allSI (a (List.map_subset _ s))
  | allSE X _ a => exact fun s => .allSE X (a s)
  | eqI t => exact fun _ => .eqI t
  | eqE φ _ _ a b => exact fun s => .eqE φ (a s) (b s)

/-- A false formula. -/
def fls {n k : ℕ} : Fml Tm n k := ∼(.zero ≐ .zero)

namespace Prv
variable {n k : ℕ} {S S' : Set (Fml Tm n k)} {φ ψ χ : Fml Tm n k}
theorem ax (h : φ ∈ S) : Prv S φ := ⟨[φ], by simpa using h, .ax (by simp)⟩
theorem mono (h : S ⊆ S') : Prv S φ → Prv S' φ := fun ⟨Γ, a, d⟩ => ⟨Γ, fun ψ m => h (a ψ m), d⟩
theorem map (f : ∀ {Γ : List (Fml Tm n k)}, Drv Γ φ → Drv Γ ψ) : Prv S φ → Prv S ψ := fun ⟨Γ, a, d⟩ => ⟨Γ, a, f d⟩
theorem map₂ (f : ∀ {Γ : List (Fml Tm n k)}, Drv Γ φ → Drv Γ ψ → Drv Γ χ) : Prv S φ → Prv S ψ → Prv S χ := fun ⟨Γ, a, d⟩ ⟨Δ, b, e⟩ =>
  ⟨Γ ++ Δ, fun ψ m => (List.mem_append.mp m).elim (a ψ) (b ψ), f (d.weak (List.subset_append_left _ _)) (e.weak (List.subset_append_right _ _))⟩
/-- An assumption that is not in S can be put in front. -/
theorem ins (h : Prv (insert φ S) ψ) : ∃ Γ : List (Fml Tm n k), (∀ χ ∈ Γ, χ ∈ S) ∧ Drv (φ :: Γ) ψ := by
  classical
  obtain ⟨Γ, a, d⟩ := h
  refine ⟨Γ.filter (· ≠ φ), fun χ m => ?_, d.weak fun χ m => ?_⟩
  · have := List.mem_filter.mp m; exact (a χ this.1).resolve_left (by simpa using this.2)
  · by_cases e : χ = φ
    · exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m, by simpa using e⟩)
theorem bot (h : Prv S φ) (k : Prv S ∼φ) : Prv S ψ := map₂ (fun a b => .raa (a.weak (List.subset_cons_self _ _)) (b.weak (List.subset_cons_self _ _))) h k
theorem fls_elim (h : Prv S fls) : Prv S φ := bot ⟨[], by simp, .eqI .zero⟩ h
theorem raa (h : Prv (insert ∼φ S) fls) : Prv S φ := by
  obtain ⟨Γ, a, d⟩ := h.ins; exact ⟨Γ, a, .raa (.eqI .zero) d⟩
theorem notI (h : Prv (insert φ S) fls) : Prv S ∼φ := by
  obtain ⟨Γ, a, d⟩ := h.ins; exact ⟨Γ, a, .notI (.eqI .zero) d⟩

theorem list_img {α β : Type*} {f : α → β} {A : Set α} : ∀ Γ : List β, (∀ y ∈ Γ, y ∈ f '' A) → ∃ Δ : List α, (∀ x ∈ Δ, x ∈ A) ∧ Δ.map f = Γ
  | [], _ => ⟨[], by simp, rfl⟩
  | y :: Γ, h => by
    obtain ⟨x, hx, rfl⟩ := h y List.mem_cons_self
    obtain ⟨Δ, a, rfl⟩ := list_img Γ fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨x :: Δ, List.forall_mem_cons.mpr ⟨hx, a⟩, rfl⟩
theorem allI {φ : Fml Tm (n+1) k} (h : Prv (Fml.upN '' S) φ) : Prv S φ.all := by
  obtain ⟨Γ, a, d⟩ := h; obtain ⟨Δ, b, rfl⟩ := list_img Γ a; exact ⟨Δ, b, .allI d⟩
theorem allSI {φ : Fml Tm n (k+1)} (h : Prv (Fml.upS '' S) φ) : Prv S φ.allS := by
  obtain ⟨Γ, a, d⟩ := h; obtain ⟨Δ, b, rfl⟩ := list_img Γ a; exact ⟨Δ, b, .allSI d⟩
end Prv

#print axioms Prv.soundS
end LogicUnity.CrossRepo.WeakBase.Syn
