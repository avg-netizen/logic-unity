import LogicUnity.CrossRepo.RoadCrossRootMainBenchBysMap

/-! check-gemini-2, module 1: `categoricity_orderOne` and `rf_core` restated without the definitions of `RnCategoricity`. -/

namespace CheckGemini2
open Ordinal Set
open Alexander313.Carlson LogicUnity.CrossRepo.RnCategoricity LogicUnity.CrossRepo.MainBenchBys
set_option autoImplicit false
universe u
section
variable {β : Type u} [LinearOrder β]

/-- g is increasing on U and keeps the relation S on U (forward only). -/
def Cov (S : β → β → Prop) (U : Finset β) (g : β → β) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y) ∧ ∀ x ∈ U, ∀ y ∈ U, S x y → S (g x) (g y)

/-- U lies pointwise below each of its images under such maps: a least copy of its own pattern. -/
def Least (S : β → β → Prop) (U : Finset β) : Prop := ∀ g, Cov S U g → ∀ z ∈ U, z ≤ g z

theorem isominimal_iff (B : SoundHierarchy1 β) (U : Finset β) :
    IsominimalInB B.toOrderTwo U ↔ Least B.r₁ U := by
  constructor
  · intro h g c
    exact h.le_of_bCovering ⟨c.1, c.2, fun x _ y _ e => congrArg g e⟩
  · intro h T f e l
    have k : ∀ z ∈ U, f z = z := fun z hz =>
      le_antisymm (l z hz) (h f ⟨e.2.1, fun x hx y hy s => (e.2.2 x hx y hy).1.mp s⟩ z hz)
    have : U.image f = T := e.1
    rw [← this]
    ext z
    simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ha, q⟩ => by rw [k a ha] at q; exact q ▸ ha, fun hz => ⟨z, hz, k z hz⟩⟩

theorem core_iff (B : SoundHierarchy1 β) :
    CorePointB B.toOrderTwo = fun x => ∃ U : Finset β, x ∈ U ∧ Least B.r₁ U := by
  funext x
  simp only [CorePointB, isominimal_iff]

/-- `categoricity_orderOne` in plain words. -/
theorem order_one (B : SoundHierarchy1 β) :
    ∃ γ : Ordinal.{0}, γ ≤ epsilon 0 ∧ ∃ e : {x : β // ∃ U : Finset β, x ∈ U ∧ Least B.r₁ U} ≃o Iio γ,
      ∀ x y, B.r₁ x.1 y.1 ↔ R1Calculator.PureR1.R1 (e x).1 (e y).1 := by
  have h := categoricity_orderOne B
  rw [core_iff] at h
  exact h
end

/-- `rf_core` in plain words. -/
theorem rf_plain (T : Set (Ordinal.{u} → Ordinal.{u})) (mono : ∀ τ ∈ T, StrictMono τ) (one : id ∈ T)
    (comp : ∀ σ ∈ T, ∀ τ ∈ T, σ ∘ τ ∈ T) :
    ∃ γ : Ordinal.{0}, γ ≤ epsilon 0 ∧
      ∃ e : {x : Ordinal.{u} // ∃ U : Finset Ordinal.{u}, x ∈ U ∧ Least (Rf T) U} ≃o Iio γ,
        ∀ x y, Rf T x.1 y.1 ↔ R1Calculator.PureR1.R1 (e x).1 (e y).1 :=
  order_one (rfHier mono one comp)

/-- The relation ≤₁ on the right-hand side, written out. -/
theorem r1_plain (a b : Ordinal.{0}) : R1Calculator.PureR1.R1 a b ↔ a ≤ b ∧
    ∀ F : Finset Ordinal.{0}, (∀ x ∈ F, x < b) → ∃ f : Ordinal.{0} → Ordinal.{0}, (∀ x ∈ F, f x < a) ∧
      (∀ x ∈ F, x < a → f x = x) ∧ R1Calculator.PureR1.PreservesPattern R1Calculator.PureR1.R1 F f :=
  R1Calculator.PureR1.R1_iff_finiteReflection a b

/-- Every natural number is a point of the core, whatever the relation is. -/
theorem nat_core (S : Ordinal.{u} → Ordinal.{u} → Prop) (n : ℕ) :
    ∃ U : Finset Ordinal.{u}, (n : Ordinal.{u}) ∈ U ∧ Least S U := by
  refine ⟨(Finset.range (n + 1)).image fun k : ℕ => (k : Ordinal.{u}), ?_, ?_⟩
  · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr n.lt_succ_self)
  · rintro g ⟨m, -⟩ z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    clear hz
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      have q := m k (Finset.mem_image_of_mem _ hk') _ (Finset.mem_image_of_mem _ hk) (by exact_mod_cast k.lt_succ_self)
      have := (ih hk').trans_lt q
      push_cast
      exact Order.add_one_le_of_lt this

theorem rf_id (x y : Ordinal.{u}) : Rf {id} x y ↔ x = y := by
  rw [rf_iff]
  constructor
  · rintro ⟨h, k⟩
    by_contra n
    obtain ⟨τ, rfl, f, hf, -⟩ := k {x} (by simpa using lt_of_le_of_ne h n)
    have := hf x (by simp)
    have q : f x = x := this.2.2
    exact absurd (q.symm.trans_lt this.1) (lt_irrefl x)
  · rintro rfl
    exact ⟨le_rfl, fun F hF => ⟨id, rfl, id, fun z hz => ⟨hF z hz, fun _ => rfl, rfl⟩, fun _ _ _ _ => Iff.rfl⟩⟩

/-- For T = {id} the core is ω, so the initial segment in `rf_core` can be far below ε₀. -/
theorem id_core (x : Ordinal.{u}) : (∃ U : Finset Ordinal.{u}, x ∈ U ∧ Least (Rf {id}) U) ↔ x < ω := by
  constructor
  · rintro ⟨U, hx, l⟩
    refine (l (fun z => ((U.filter (· < z)).card : Ordinal.{u})) ⟨?_, ?_⟩ x hx).trans_lt (natCast_lt_omega0 _)
    · intro a ha b hb ab
      have : (U.filter (· < a)).card < (U.filter (· < b)).card := by
        apply Finset.card_lt_card
        refine ⟨fun z hz => ?_, fun h => ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.trans ab⟩
        · exact lt_irrefl a (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨ha, ab⟩))).2
      exact Nat.cast_lt.mpr this
    · intro a _ b _ h
      rw [rf_id] at h ⊢
      rw [h]
  · intro h
    obtain ⟨n, rfl⟩ := lt_omega0.mp h
    exact nat_core _ n

#print R1Calculator.PureR1.PreservesPattern
#print axioms order_one
#print axioms rf_plain
#print axioms r1_plain
#print axioms id_core
end CheckGemini2
