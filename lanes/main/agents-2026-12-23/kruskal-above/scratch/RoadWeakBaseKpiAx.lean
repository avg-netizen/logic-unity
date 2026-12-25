import LogicUnity.CrossRepo.RoadWeakBaseFinRec
import LogicUnity.CrossRepo.RoadWeakBaseDrvCmp

/-!
# WEAK BASE: Π¹₁-CA₀ as a set of sentences

* **`PI1`**: the axioms `RCA` and, for each formula θ without set quantifiers (`Arith`), with any number m of number parameters and k of set parameters, the closure of `∃Y ∀a (a ∈ Y ↔ ∀X θ(a, X, p, V))`.
* `PiCA`: the same scheme as a property of a structure. **`pi1_iff`**: a structure is a model of `PI1` iff `RCA0` and `PiCA` hold. `PiCA.sigma`, `pi1_aca`: arithmetical comprehension follows (with a dummy X), so each model
  of `PI1` is a model of `ACA`.
* `pi1_nat`: ℕ with all sets is a model.
* `PiCA.one`: the instance that is used later: the numbers s such that no set X of the model has a certain property.
* `pi1_prv`: what holds in every structure with `RCA0` and `PiCA` is derivable from `PI1`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Kpi
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

set_option autoImplicit false

/-- **The axioms of Π¹₁-CA₀**: RCA₀ and comprehension for ∀X θ, θ without set quantifiers. The bound set variable is number 0 of θ, the variable of the comprehension is the number variable 0. -/
def PI1 : Set Sentence := RCA ∪ {χ | ∃ m k, ∃ θ : Fml Tm (m+1) (k+1), Arith θ ∧ χ = compAx θ.allS}

/-- The scheme in a structure. -/
def PiCA (𝔐 : Model.{u}) : Prop :=
  ∀ (m k : ℕ) (θ : Fml Tm (m+1) (k+1)), Arith θ → ∀ (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N), {a | ∀ X : 𝔐.sets, Sat θ (cns a p) (cns X V)} ∈ 𝔐.sets

variable {𝔐 : Model.{u}}

/-- **A structure is a model of `PI1` iff it satisfies `RCA0` and the scheme.** -/
theorem pi1_iff : Mod 𝔐 PI1 ↔ RCA0 𝔐 ∧ PiCA 𝔐 := by
  constructor
  · exact fun H => ⟨rca_iff.mp fun φ h => H φ (.inl h), fun m k θ hθ V p => (tru_comp θ.allS).mp (H _ (.inr ⟨m, k, θ, hθ, rfl⟩)) V p⟩
  · rintro ⟨R, A⟩ φ (h | ⟨m, k, θ, hθ, rfl⟩)
    · exact rca_iff.mpr R φ h
    · exact (tru_comp θ.allS).mpr fun V p => A m k θ hθ V p

/-- ℕ with all sets is a model. -/
theorem pi1_nat : Mod standard PI1 := pi1_iff.mpr ⟨inferInstance, fun _ _ _ _ _ _ => Set.mem_univ _⟩

theorem arith_sub {n k : ℕ} {φ : Fml Tm n k} (h : Arith φ) : ∀ {m l : ℕ} (σ : Fin n → Tm m) (τ : Fin k → Fin l), Arith (φ.sub σ τ) := by
  induction h with
  | eq s t => exact fun _ _ => .eq _ _
  | lt s t => exact fun _ _ => .lt _ _
  | mem t X => exact fun _ _ => .mem _ _
  | not _ a => exact fun _ _ => .not (a _ _)
  | and _ _ a b => exact fun _ _ => .and (a _ _) (b _ _)
  | all _ a => exact fun _ _ => .all (a _ _)

theorem compr {m k : ℕ} {φ : Fml Tm (m+1) k} (A : PiCA 𝔐) [RCA0 𝔐] (h : Arith φ) (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N) : {a | Sat φ (cns a p) V} ∈ 𝔐.sets := by
  have := A m k φ.upS (arith_sub h _ _) V p
  simp only [sat_upS] at this
  have e : {a | Sat φ (cns a p) V} = {a | ∀ _ : 𝔐.sets, Sat φ (cns a p) V} := by
    ext a; exact ⟨fun h _ => h, fun h => h ⟨_, set0 (P := fun x => x = x) (.eq (.var 0) (.var 0))⟩⟩
  rw [e]; exact this

/-- **Each model of `PI1` is a model of `ACA`.** -/
theorem pi1_aca (h : Mod 𝔐 PI1) : Mod 𝔐 ACA := by
  obtain ⟨R, A⟩ := pi1_iff.mp h
  rintro φ (h | ⟨m, k, φ, hφ, rfl⟩)
  · exact rca_iff.mpr R φ h
  · exact (tru_comp φ).mpr fun V p => compr A hφ V p
theorem PiCA.sigma [R : RCA0 𝔐] (A : PiCA 𝔐) : SigmaCA 𝔐 := (aca_iff.mp (pi1_aca (pi1_iff.mpr ⟨R, A⟩))).2

theorem pi1_prv {φ : Sentence} (h : ∀ (𝔐 : Model.{u}) [RCA0 𝔐], PiCA 𝔐 → Tru 𝔐 φ) : Prv PI1 φ := prv_iff.{u}.mpr fun 𝔐 m => by
  obtain ⟨R, A⟩ := pi1_iff.mp m
  exact h 𝔐 A
/-- What RCA₀ derives, `PI1` derives; modus ponens. -/
theorem pi1_mp {φ ψ : Sentence} (h : Prv RCA (φ ⟹ ψ)) (k : Prv PI1 φ) : Prv PI1 ψ := prv_iff.{0}.mpr fun 𝔐 m =>
  sat_imp.mp (prv_iff.{0}.mp h 𝔐 fun χ c => m χ (.inl c)) (prv_iff.{0}.mp k 𝔐 m)

/-! ### The instance for sequences -/

/-- The term for the pair of two terms. -/
def pT {n : ℕ} (s t : Tm n) : Tm n := .add (.mul (.add s t) (.add s t)) s
theorem ev_pT {n : ℕ} (s t : Tm n) (v : Fin n → 𝔐.N) : ev (pT s t) v = pair (ev s v) (ev t v) := rfl

/-- "X (set 0) is a function with values in T (set 1), without i < j and (Xᵢ, Xⱼ) in E (set 2), and X i = y for each (s, (i, y)) in D (set 3)." -/
def badF {n : ℕ} : Fml Tm (n+1) 4 :=
  .all (.ex (pT v1 v0 ε 0)) ⋏ .all (.all (.all (pT v2 v1 ε 0 ⟹ pT v2 v0 ε 0 ⟹ v1 ≐ v0))) ⋏ .all (.all (pT v1 v0 ε 0 ⟹ v0 ε 1)) ⋏
    .all (.all (.all (.all (v3 ≺ v2 ⟹ pT v3 v1 ε 0 ⟹ pT v2 v0 ε 0 ⟹ ∼(pT v1 v0 ε 2))))) ⋏ .all (.all (pT v2 (pT v1 v0) ε 3 ⟹ pT v1 v0 ε 0))

theorem badF_arith {n : ℕ} : Arith (badF (n := n)) := by
  simp only [badF, Fml.imp, Fml.ex]
  repeat' first | exact .eq _ _ | exact .lt _ _ | exact .mem _ _ | apply Arith.and | apply Arith.not | apply Arith.all

theorem PiCA.one [RCA0 𝔐] (A : PiCA 𝔐) {T E D : Set 𝔐.N} (hT : T ∈ 𝔐.sets) (hE : E ∈ 𝔐.sets) (hD : D ∈ 𝔐.sets) :
    {s | ∃ X, ∃ f : IsFun X, (∀ i, f.val i ∈ T) ∧ (∀ i j, i < j → pair (f.val i) (f.val j) ∉ E) ∧ ∀ i y, pair s (pair i y) ∈ D → f.val i = y} ∈ 𝔐.sets := by
  have := A 0 3 (.not badF) (.not badF_arith) ![⟨T, hT⟩, ⟨E, hE⟩, ⟨D, hD⟩] nil
  have c := set0 (P := fun s => ¬ s ∈ {a | ∀ X : 𝔐.sets, Sat (.not badF) (cns a nil) (cns X ![⟨T, hT⟩, ⟨E, hE⟩, ⟨D, hD⟩])}) (.not (.mem this (.var 0)))
  convert c using 1
  ext s
  simp only [Set.mem_setOf_eq, not_forall, sat_not, not_not]
  constructor
  · rintro ⟨X, f, h1, h2, h3⟩
    refine ⟨⟨X, f.mem⟩, ?_⟩
    simp only [badF, sat_and, sat_all, sat_ex, sat_imp, sat_not, sat_mem, sat_lt, sat_eq, ev_pT, v1_eq, v2_eq, v3_eq, ev_up, ev_v0]
    refine ⟨f.total, f.unique, fun x y h => ?_, fun i j x y l h k => ?_, fun i y h => ?_⟩
    · exact f.val_eq.mpr h ▸ h1 x
    · obtain rfl := f.val_eq.mpr h; obtain rfl := f.val_eq.mpr k; exact h2 i j l
    · exact f.val_eq.mp (h3 i y h)
  · rintro ⟨X, h⟩
    simp only [badF, sat_and, sat_all, sat_ex, sat_imp, sat_not, sat_mem, sat_lt, sat_eq, ev_pT, v1_eq, v2_eq, v3_eq, ev_up, ev_v0] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have f : IsFun X.1 := ⟨X.2, h1, h2⟩
    exact ⟨X.1, f, fun i => h3 _ _ (f.pair_val i), fun i j l => h4 _ _ _ _ l (f.pair_val i) (f.pair_val j), fun i y h => f.val_eq.mpr (h5 i y h)⟩

end LogicUnity.CrossRepo.WeakBase.Kpi
