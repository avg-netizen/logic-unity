import LogicUnity.CrossRepo.RealizeOrderLimit
import LogicUnity.CrossRepo.RealizeMixedLogic

/-!
# Larger targets for countable chains of shifts

The linear order colimit of the omega ultrapowers is the mixed iterate
whose indices are the slot colimit. In particular the two descent tests
are equivalent. The universal map may be tested against arbitrary targets.
-/

namespace LogicUnity.CrossRepo.RealizeOrderLimit
open MixedIter RealizeLaverLimit FactLogic SubtleOmega
open TriplesMeasureSeeds (IterUlt shift shift_seed shift_strictMono)
universe u v
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)
  (d : ℕ → ℕ ↪o ℕ)


noncomputable def inclusion (i : ℕ) : ℕ ↪o Limit d :=
  OrderEmbedding.ofStrictMono _ (leg_mono d i)

noncomputable def shifted (i : ℕ) : IterUlt U ↪o IterUlt U :=
  OrderEmbedding.ofStrictMono _ (shift_strictMono U _ (d i).strictMono)

noncomputable def into (i : ℕ) : IterUlt U ↪o Power U (Limit d) :=
  (prefixIso U).toOrderEmbedding.trans (liftIndex U (inclusion d i))

theorem into_seed (i n : ℕ) :
    into U d i (TriplesMeasureSeeds.seed n) = seed (uniform U (Limit d)) (leg d i n) := by
  change liftIndex U (inclusion d i) (prefixIso U (TriplesMeasureSeeds.seed n)) = _
  rw [prefix_seed,lift_seed]
  rfl

theorem into_compatible : Compatible (fun i => shifted U d i) (fun i => into U d i) := by
  intro i x
  change liftIndex U (inclusion d (i+1)) (prefixIso U (shift U (d i) (d i).strictMono x)) =
    liftIndex U (inclusion d i) (prefixIso U x)
  rw [prefix_shift,←lift_comp]
  have e : (OrderEmbedding.ofStrictMono (d i) (d i).strictMono).trans (inclusion d (i+1)) =
      inclusion d i := DFunLike.ext _ _ (compatible d i)
  rw [e]

theorem directed {A : Type*} {B : Type*} {f : ℕ → A → A} {l : ℕ → A → B}
    (h : Compatible f l) : Directed (· ⊆ ·) (fun i => Set.range (l i)) := by
  have m (i j : ℕ) (b : i ≤ j) : Set.range (l i) ⊆ Set.range (l j) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,r,_⟩ := h.push h b x
    exact ⟨y,r⟩
  exact fun i j => ⟨max i j,m _ _ (le_max_left ..),m _ _ (le_max_right ..)⟩

theorem into_full (q : Power U (Limit d)) : ∃ i x, into U d i x = q := by
  obtain ⟨i,h⟩ := common_stage (X := fun _ : ℕ => ℕ) (leg d) (directed (compatible d))
    (full d) (support (uniform U (Limit d)) q)
  obtain ⟨p,e⟩ := (lift_range U (inclusion d i) q).mpr h
  refine ⟨i,(prefixIso U).symm p,?_⟩
  change liftIndex U _ (prefixIso U ((prefixIso U).symm p)) = _
  rw [OrderIso.apply_symm_apply,e]

theorem into_order_colimit {Y : Type v} [LinearOrder Y] (g : ℕ → IterUlt U → Y)
    (a : Compatible (fun i => shifted U d i) g) (m : ∀ i, StrictMono (g i)) :
    ∃! G : Power U (Limit d) → Y, StrictMono G ∧ ∀ i x, G (into U d i x) = g i x := by
  have c := into_compatible U d
  obtain ⟨G,e,u⟩ := c.colimit (fun i => (into U d i).injective) (into_full U d) g a
  exact ⟨G,⟨c.strict (fun i => (into U d i).strictMono) (into_full U d) a m e,e⟩,
    fun H h => u H h.2⟩

section General
variable {X : Type*} [LinearOrder X] {b : ℕ → X ↪o X} {Y : Type*} [LinearOrder Y]

theorem iso_exists {l : ℕ → X → Y} (a : Compatible (fun i => b i) l)
    (m : ∀ i, StrictMono (l i)) (c : ∀ y, ∃ i x, l i x = y) :
    ∃ e : Limit b ≃o Y, ∀ i x, e (leg b i x) = l i x := by
  obtain ⟨G,⟨r,s⟩,_⟩ := order_colimit b l a m
  have onto : Function.Surjective G := by
    intro y
    obtain ⟨i,x,rfl⟩ := c y
    exact ⟨leg b i x,s i x⟩
  exact ⟨RelIso.ofSurjective (OrderEmbedding.ofStrictMono _ r) onto,s⟩

theorem wf_of_target [WellFoundedLT Y] {l : ℕ → X → Y}
    (a : Compatible (fun i => b i) l) (m : ∀ i, StrictMono (l i)) : WellFounded (Down b) := by
  obtain ⟨_,⟨r,_⟩,_⟩ := order_colimit b l a m
  exact (wf_iff b).mp r.wellFoundedLT
end General

theorem limit_iso :
    ∃ e : Limit (shifted U d) ≃o Power U (Limit d), ∀ i x,
      e (leg (shifted U d) i x) = into U d i x :=
  iso_exists (b := shifted U d) (into_compatible U d) (fun i => (into U d i).strictMono)
    (into_full U d)

theorem shifted_wf :
    WellFounded (Down (shifted U d)) ↔ WellFounded (Down d) ∧ WellFoundedLT Ω := by
  obtain ⟨e,_⟩ := limit_iso U d
  rw [←wf_iff,←wf_iff,←wf_exact (uniform U (Limit d))]
  exact ⟨fun _ => e.symm.strictMono.wellFoundedLT,fun _ => e.strictMono.wellFoundedLT⟩

instance : Nonempty (Limit d) := ⟨leg d 0 0⟩

variable [WellFoundedLT Ω] [WellFoundedLT (Limit d)]

theorem into_el (i : ℕ) : Elementary (into U d i) :=
  (emb_el (uniform U ℕ) (uniform U (Limit d)) (inclusion d i).strictMono
    (fun _ => rfl)).comp (prefix_elementary U)

end LogicUnity.CrossRepo.RealizeOrderLimit

#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.into_seed
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.into_order_colimit
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.limit_iso
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.shifted_wf
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.into_el
