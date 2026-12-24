import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmsRep
/-! Test: "the type of a closed tuple decides what the embeddings can do with it" is more than `Meet`. -/
namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
set_option autoImplicit false
universe u

/-- S = ω·ξ: two closed pairs of one type; the first can go to (0, ω^ω), the second cannot. -/
theorem type_not_images {α : Ordinal.{u}} (h : ω ^ (ω + 1 : Ordinal.{u}) < α) : ∃ c d : Fin 2 → Iio α, StrictMono c ∧ StrictMono d ∧
    ClS (fun x : Ordinal.{u} => ω * x) (Set.range c) ∧ ClS (fun x : Ordinal.{u} => ω * x) (Set.range d) ∧ TypeEqS (fun x : Ordinal.{u} => ω * x) c d ∧
    (∃ g : Iio α → Iio α, EmbS (fun x : Ordinal.{u} => ω * x) α α g ∧ ∀ i, g (c i) = c i) ∧
    ¬ ∃ (γ : Ordinal.{u}) (g : Iio α → Iio γ), EmbS (fun x : Ordinal.{u} => ω * x) α γ g ∧ ∀ i, (g (d i) : Ordinal.{u}) = c i := by
  have lt : ω ^ (ω : Ordinal.{u}) < ω ^ (ω + 1 : Ordinal.{u}) := (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right _ zero_lt_one)
  have a0 : 0 < α := zero_le.trans_lt h
  let c (e : Ordinal.{u}) (he : ω ^ e < α) : Fin 2 → Iio α := ![⟨0, a0⟩, ⟨ω ^ e, he⟩]
  have pos (e : Ordinal.{u}) : 0 < ω ^ e := opow_pos e omega0_pos
  have st {e : Ordinal.{u}} (he : ω ^ e < α) : StrictMono (c e he) := Fin.strictMono_iff_lt_succ.mpr fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact pos e
  have tg {e : Ordinal.{u}} (he : ω ^ e < α) : Tight (c e he 0) (c e he 1) := tight_iff.mpr ⟨e, (zero_add _).symm⟩
  have mp {e : Ordinal.{u}} (he : ω ^ e < α) (b : ω ≤ e) (i : Fin 2) : ω * (c e he i : Ordinal.{u}) = c e he i := by
    fin_cases i
    · exact mul_zero _
    · exact pw_fix b
  have cl {e : Ordinal.{u}} (he : ω ^ e < α) (b : ω ≤ e) : ClS (fun x : Ordinal.{u} => ω * x) (Set.range (c e he)) := by
    refine ⟨(cl_tuple (st he)).mpr fun i h => ?_, fun x hx => ⟨0, Subtype.ext hx.symm⟩, ?_⟩
    · obtain rfl : i = 0 := by omega
      exact tg he
    · rintro x _ e' ⟨j, rfl⟩
      exact ⟨j, Subtype.ext (mulS.injective ((mp he b j).trans e'.symm))⟩
  have ty {e : Ordinal.{u}} (he : ω ^ e < α) (b : ω ≤ e) (i j : Fin 2) : ω * (c e he i : Ordinal.{u}) = c e he j ↔ i = j := by
    rw [mp he b]; exact ⟨fun k => (st he).injective (Subtype.ext k), fun k => by rw [k]⟩
  refine ⟨c ω (lt.trans h), c (ω + 1) h, st _, st _, cl _ le_rfl, cl _ le_self_add,
    ⟨pair_type rfl rfl (pos _) (pos _) (iff_of_true (tg _) (tg _)), fun i j => (ty _ le_rfl i j).trans (ty _ le_self_add i j).symm,
      fun i => iff_of_true ⟨_, mp _ le_rfl i⟩ ⟨_, mp _ le_self_add i⟩⟩,
    ⟨id, ⟨⟨id, fun _ _ _ _ l => l, fun _ _ _ => rfl⟩, fun _ h => h, fun _ _ h => h, fun _ h => h⟩, fun _ => rfl⟩, ?_⟩
  rintro ⟨γ, g, hg, k⟩
  have := mover_ge (σ := fun x => (g x : Ordinal.{u})) (fun _ _ l => scales_strict hg.1 l) (c (ω + 1) h 1)
  rw [k 1] at this
  exact absurd lt (not_lt.mpr this)
end LogicUnity.CrossRepo.MainBenchMrp
#print axioms LogicUnity.CrossRepo.MainBenchMrp.type_not_images
