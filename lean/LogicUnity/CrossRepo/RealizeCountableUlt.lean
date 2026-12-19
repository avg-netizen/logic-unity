import LogicUnity.CrossRepo.RealizeCountableLimit

/-!
# Exact countable iteration test on the full seed ultrapower

The stage maps can be arbitrary regular profiles. The obstruction is
to every strictly increasing cocone into the original ultrapower.
A bounded diagram has a colimit of that order type, with the application
action and all completion answers transported by its legs.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open Filter RealizeDyadicSlots TriplesMeasureSeeds SubtleOmega ImageMover
open CompletionLos AlgebraGappedShift RealizeSlotLimit

universe u v
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)
variable {x y : Point}

local notation "s" => seed (M:=U)

noncomputable def liftR (r : Regular x) := shift U (render r) (render_mono r)

@[simp] theorem liftR_seed (r : Regular x) (i : ℕ) :
    liftR U r (s i) = s (render r i) := shift_seed U _ _ _

theorem liftR_mono (r : Regular x) : StrictMono (liftR U r) :=
  shift_strictMono U _ (render_mono r)

theorem liftR_split (r : Regular x) (t : Regular y) (z : IterUlt U) :
    liftR U (r.comp t) z = liftR U r (liftR U t z) := by
  unfold liftR
  rw [←shift_comp]
  congr 1
  exact render_split r t

theorem liftR_equal (r : Regular x) (t : Regular y) (e : x = y) : liftR U r = liftR U t := by
  subst y
  rfl

theorem liftR_app (r : Regular x) (t : Regular y) (z : IterUlt U) :
    liftR U ((regular_app r).mpr t) (liftR U r z) = liftR U r (liftR U t z) := by
  rw [←liftR_split,←liftR_split]
  exact congrFun (liftR_equal U _ _ (square x y)) z

variable {f : ℕ → Point} (r : ∀ i, Regular (f i))

theorem liftR_compatible (b : Bounded f) :
    Compatible (fun i => liftR U (r i)) (fun i => liftR U (leg_regular b i)) := by
  intro i z
  change liftR U (leg_regular b (i+1)) (liftR U (r i) z) = _
  rw [←liftR_split]
  exact congrFun (liftR_equal U _ _ (leg_step b i)) z

theorem liftR_fixed (b : Bounded f) (z : IterUlt U) :
    ∀ᶠ i in atTop, liftR U (leg_regular b i) z = z := by
  obtain ⟨n,h⟩ := exhaustive U z
  have e := (eventually_all_finset (Finset.range n)).mpr
    (fun j _ => render_eventually (leg_regular b) (tends_leg b) j)
  filter_upwards [e] with i p
  exact shift_fix_lt_seed U _ _ _ (fun j l => p j (Finset.mem_range.mpr l)) h

theorem liftR_full (b : Bounded f) (z : IterUlt U) :
    ∃ i x, liftR U (leg_regular b i) x = z := by
  obtain ⟨i,h⟩ := (liftR_fixed U b z).exists
  exact ⟨i,z,h⟩

theorem liftR_colimit (b : Bounded f) {Y : Type v} (g : ℕ → IterUlt U → Y)
    (h : Compatible (fun i => liftR U (r i)) g) :
    ∃! G : IterUlt U → Y, ∀ i z, G (liftR U (leg_regular b i) z) = g i z :=
  (liftR_compatible U r b).colimit (fun _ => (liftR_mono U _).injective) (liftR_full U b) _ h

theorem liftR_order_colimit (b : Bounded f) {Y : Type v} [LinearOrder Y]
    (g : ℕ → IterUlt U → Y) (h : Compatible (fun i => liftR U (r i)) g)
    (m : ∀ i, StrictMono (g i)) :
    ∃! G : IterUlt U → Y, StrictMono G ∧ ∀ i z, G (liftR U (leg_regular b i) z) = g i z := by
  obtain ⟨G,t,u⟩ := liftR_colimit U r b g h
  exact ⟨G,⟨(liftR_compatible U r b).strict (fun _ => liftR_mono U _) (liftR_full U b) h m t,t⟩,
    fun T e => u T e.2⟩

variable [WellFoundedLT Ω]

theorem liftR_cocone :
    (∃ g : ℕ → IterUlt U → IterUlt U, (∀ i, StrictMono (g i)) ∧
      Compatible (fun i => liftR U (r i)) g) ↔ Bounded f := by
  refine ⟨?_,fun b => ⟨_,fun _ => liftR_mono U _,liftR_compatible U r b⟩⟩
  rintro ⟨g,m,h⟩
  have e : Compatible (fun i => render (r i)) (fun i j => g i (s j)) := by
    intro i j
    have := h i (s j)
    simpa only [liftR_seed] using this
  rw [bounded_images r]
  intro k
  obtain ⟨n,t⟩ := exhaustive U (g 0 (s (start k)))
  refine ⟨n,fun i => ?_⟩
  have a := slot_run r _ e (start k) i
  rw [render_start] at a
  by_contra! l
  have p := (seed_strictMono U).monotone (l.trans (start_mono.id_le _))
  exact t.not_ge ((p.trans (m i).le_apply).trans_eq a)

theorem liftR_fact (h : Regular x) (xs : List (IterUlt U)) (l : ℕ) :
    SubtleOmega.Fact (xs.map (liftR U h)) l ↔ SubtleOmega.Fact xs l :=
  fact_shift (render_mono h) _ _

theorem liftR_completion (h : Regular x) (t : Regular y) (z : IterUlt U)
    (xs us : List (IterUlt U)) (l : ℕ) :
    let a := liftR U h
    let g := liftR U t
    let w := liftR U ((regular_app h).mpr t)
    (Answer (BelowR SubtleOmega.Fact (a z)) (xs.map a) l (us.map a) ((us.map a).map w) ∧
      SubtleOmega.Fact (fList (xs.map a) (us.map a) ((us.map a).map w) l) (l + us.length)) ↔
    (Answer (BelowR SubtleOmega.Fact z) xs l us (us.map g) ∧
      SubtleOmega.Fact (fList xs us (us.map g) l) (l + us.length)) := by
  intro a g w
  have e : (us.map a).map w = (us.map g).map a := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => liftR_app U h t x
  rw [e]
  exact shift_answer (render_mono h) z xs us _ l

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.liftR_colimit
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.liftR_order_colimit
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.liftR_cocone
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.liftR_fact
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.liftR_completion
