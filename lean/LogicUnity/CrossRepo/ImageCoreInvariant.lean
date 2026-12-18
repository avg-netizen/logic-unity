import LogicUnity.CrossRepo.ImageCoreRanks

/-! The core of the image system is one canonical ordinal.

For an embedding `f` of a well-order onto an initial segment of another, both with bounded
countable subsets:
* `core_fwd`, `core_bwd`: a point with countably many predecessors is a core point exactly when
  its image is;
* `least_core_initial`: the least core point goes to the least core point.
So the least core point is the same ordinal in every such well-order (`least_core_typein`).

Core points are unbounded among the points with countably many predecessors
(`exists_core_above`), a point below which they are cofinal is a core point
(`core_of_cofinal`), and the first point with uncountably many predecessors is a core point
(`core_first_uncountable`). -/

namespace LogicUnity.CrossRepo.ImageCore

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.ImageInvariance

set_option linter.unusedSectionVars false

universe u v

local notation "Fct" => SubtleOmega.Fact

section Initial

variable {Ω : Type u} {Λ : Type v} [LinearOrder Ω] [WellFoundedLT Ω] [LinearOrder Λ]
  [WellFoundedLT Λ] {f : Ω → Λ}

/-- A point of the target with countably many predecessors is in the range. -/
theorem countable_mem_range (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (reg : Reg Ω) {q : Λ} (cq : (Set.Iio q).Countable) : q ∈ Set.range f := by
  by_contra nr
  have sub : Set.range f ⊆ Set.Iio q := by
    rintro _ ⟨x, rfl⟩
    rcases lt_trichotomy (f x) q with l | l | l
    · exact l
    · exact absurd ⟨x, l⟩ nr
    · exact absurd (init x q l) nr
  have cu : (Set.univ : Set Ω).Countable := by
    have ci : (f '' Set.univ).Countable := cq.mono (by rw [Set.image_univ]; exact sub)
    exact Set.countable_of_injective_of_countable_image mono.injective.injOn ci
  obtain ⟨b, hb⟩ := reg Set.univ cu
  exact lt_irrefl b (hb b trivial)

theorem iio_countable (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f) {a : Ω}
    (ca : (Set.Iio a).Countable) : (Set.Iio (f a)).Countable := by
  refine (ca.image f).mono fun p hp => ?_
  obtain ⟨x, rfl⟩ := init a p hp
  exact ⟨x, mono.lt_iff_lt.mp hp, rfl⟩

open Classical in
/-- A left inverse of `f` on its range. -/
noncomputable def inv (f : Ω → Λ) (d : Ω) (q : Λ) : Ω :=
  if hq : q ∈ Set.range f then hq.choose else d

theorem f_inv (d : Ω) {q : Λ} (hq : q ∈ Set.range f) : f (inv f d q) = q := by
  simp only [inv, dif_pos hq]
  exact hq.choose_spec

theorem inv_f (mono : StrictMono f) (d x : Ω) : inv f d (f x) = x :=
  mono.injective (f_inv d ⟨x, rfl⟩)

/-- **A core point with countably many predecessors goes to a core point.** -/
theorem core_fwd (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a : Ω} (ca : (Set.Iio a).Countable) (core : CoreI a) :
    CoreI (f a) := by
  classical
  intro F'
  have fi := fun zs l => fact_initial mono init (reg_nomax regΩ) zs l
  obtain ⟨h₁, c₁, cnt⟩ := reflect regΛ (iio_countable mono init ca) F'
  have r₁ : ∀ p ∈ F', h₁ p ∈ Set.range f := fun p hp =>
    countable_mem_range mono init regΩ (cnt p hp)
  let k : Λ → Ω := fun p => inv f a (h₁ p)
  have fk : ∀ p ∈ F', f (k p) = h₁ p := fun p hp => f_inv a (r₁ p hp)
  let F : Finset Ω := F'.image k
  obtain ⟨h₂, c₂, lt₂⟩ := core F
  refine ⟨fun p => f (h₂ (k p)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    apply mono
    apply c₂.1 _ (Finset.mem_image_of_mem k hp) _ (Finset.mem_image_of_mem k hq)
    apply mono.lt_iff_lt.mp
    rw [fk p hp, fk q hq]
    exact c₁.1 p hp q hq pq
  · intro p hp pa
    have e₁ := c₁.2.1 p hp pa
    obtain ⟨x, rfl⟩ := init a p pa
    have xa : x < a := mono.lt_iff_lt.mp pa
    have kx : k (f x) = x := by
      change inv f a (h₁ (f x)) = x
      rw [e₁, inv_f mono]
    have xm : x ∈ F := Finset.mem_image.mpr ⟨f x, hp, kx⟩
    change f (h₂ (k (f x))) = f x
    rw [kx, c₂.2.1 x xm xa]
  · intro ys m sub
    have e1 : (ys.map k).map f = ys.map h₁ := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => fk p (sub p hp)
    have e2 : ys.map (fun p => f (h₂ (k p))) = ((ys.map k).map h₂).map f := by
      rw [List.map_map, List.map_map]
      rfl
    rw [c₁.2.2 ys m sub, ← e1, ← fi, c₂.2.2 (ys.map k) m (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem k (sub p hp)), fi, e2]
  · intro p hp
    exact mono (lt₂ _ (Finset.mem_image_of_mem k hp))

/-- **A point whose image is a core point is a core point.** -/
theorem core_bwd (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (nomax : ∀ x : Ω, ∃ y, x < y) {a : Ω} (core : CoreI (f a)) : CoreI a := by
  classical
  intro F
  have fi := fun zs l => fact_initial mono init nomax zs l
  obtain ⟨h', c', lt'⟩ := core (F.image f)
  have r : ∀ p ∈ F, h' (f p) ∈ Set.range f := fun p hp =>
    init a _ (lt' _ (Finset.mem_image_of_mem f hp))
  let h : Ω → Ω := fun p => inv f a (h' (f p))
  have fh : ∀ p ∈ F, f (h p) = h' (f p) := fun p hp => f_inv a (r p hp)
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    apply mono.lt_iff_lt.mp
    rw [fh p hp, fh q hq]
    exact c'.1 _ (Finset.mem_image_of_mem f hp) _ (Finset.mem_image_of_mem f hq) (mono pq)
  · intro p hp pa
    apply mono.injective
    rw [fh p hp]
    exact c'.2.1 _ (Finset.mem_image_of_mem f hp) (mono pa)
  · intro ys m sub
    have e : (ys.map f).map h' = (ys.map h).map f := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => (fh p (sub p hp)).symm
    rw [fi ys m, c'.2.2 (ys.map f) m (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem f (sub p hp)), e, ← fi]
  · intro p hp
    apply mono.lt_iff_lt.mp
    rw [fh p hp]
    exact lt' _ (Finset.mem_image_of_mem f hp)

/-- **The least core point goes to the least core point.** -/
theorem least_core_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {c : Ω} (core : CoreI c) (cc : (Set.Iio c).Countable)
    (least : ∀ c', CoreI c' → c ≤ c') : CoreI (f c) ∧ ∀ d : Λ, CoreI d → f c ≤ d := by
  refine ⟨core_fwd mono init regΩ regΛ cc core, fun d cd => ?_⟩
  by_contra nle
  have lt : d < f c := not_le.mp nle
  obtain ⟨x, rfl⟩ := init c d lt
  have xc : x < c := mono.lt_iff_lt.mp lt
  exact absurd (least x (core_bwd mono init (reg_nomax regΩ) cd)) (not_le.mpr xc)

end Initial

section Club

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Core points are unbounded among the points with countably many predecessors.** -/
theorem exists_core_above (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    ∃ c : Ω, a < c ∧ CoreI c ∧ (Set.Iio c).Countable := by
  classical
  let A : ℕ → {a : Ω // (Set.Iio a).Countable} := fun n =>
    Nat.rec ⟨a, ca⟩ (fun _ a => ⟨(step reg a.2).choose, (step reg a.2).choose_spec.2.1⟩) n
  have Alt : ∀ n, (A n).1 < (A (n + 1)).1 := fun n => (step reg (A n).2).choose_spec.1
  have Acopy : ∀ n (F : Finset Ω), ∃ h, Copy (A n).1 F h ∧ ∀ p ∈ F, h p < (A (n + 1)).1 :=
    fun n => (step reg (A n).2).choose_spec.2.2
  have Amono : StrictMono fun n => (A n).1 := strictMono_nat_of_lt_succ Alt
  obtain ⟨c, hc, cc, least⟩ := exists_bound reg (Set.countable_range fun n => (A n).1)
    (by rintro x ⟨n, rfl⟩; exact (A n).2)
  refine ⟨c, hc _ ⟨0, rfl⟩, fun F => ?_, cc⟩
  have bound : ∃ N, ∀ p ∈ F, p < c → p < (A N).1 := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert q F _ ih =>
      obtain ⟨N, hN⟩ := ih
      by_cases qc : q < c
      · obtain ⟨x, ⟨n, rfl⟩, le⟩ := least q qc
        refine ⟨max N (n + 1), fun p hp pc => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact (le.trans_lt (Alt n)).trans_le (Amono.monotone (le_max_right N (n + 1)))
        · exact (hN p hp pc).trans_le (Amono.monotone (le_max_left N (n + 1)))
      · refine ⟨N, fun p hp pc => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact absurd pc qc
        · exact hN p hp pc
  obtain ⟨N, hN⟩ := bound
  obtain ⟨h, ch, lt⟩ := Acopy N F
  exact ⟨h, ⟨ch.1, fun p hp pc => ch.2.1 p hp (hN p hp pc), ch.2.2⟩,
    fun p hp => (lt p hp).trans (hc _ ⟨N + 1, rfl⟩)⟩

/-- **A point below which core points are cofinal is a core point.** -/
theorem core_of_cofinal {a : Ω} (one : ∃ c, CoreI c ∧ c ≤ a)
    (cof : ∀ p < a, ∃ c, CoreI c ∧ p < c ∧ c ≤ a) : CoreI a := by
  intro F
  have key : ∃ c, CoreI c ∧ c ≤ a ∧ ∀ p ∈ F, p < a → p < c := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨c, k, le⟩ := one
      exact ⟨c, k, le, by simp⟩
    | insert q F _ ih =>
      obtain ⟨c, k, le, hc⟩ := ih
      by_cases qa : q < a
      · obtain ⟨c', k', qc, le'⟩ := cof q qa
        rcases le_total c c' with h | h
        · refine ⟨c', k', le', fun p hp pa => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact qc
          · exact (hc p hp pa).trans_le h
        · refine ⟨c, k, le, fun p hp pa => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact qc.trans_le h
          · exact hc p hp pa
      · refine ⟨c, k, le, fun p hp pa => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact absurd pa qa
        · exact hc p hp pa
  obtain ⟨c, k, le, hc⟩ := key
  obtain ⟨h, ch, lt⟩ := k F
  exact ⟨h, ⟨ch.1, fun p hp pa => ch.2.1 p hp (hc p hp pa), ch.2.2⟩,
    fun p hp => (lt p hp).trans_le le⟩

/-- **The first point with uncountably many predecessors is a core point.** -/
theorem core_first_uncountable (reg : Reg Ω) {b : Ω} (unc : ¬ (Set.Iio b).Countable)
    (below : ∀ p < b, (Set.Iio p).Countable) : CoreI b := by
  classical
  intro F
  have cS : {p | p ∈ F ∧ p < b}.Countable := (F.countable_toSet).mono fun p hp => hp.1
  obtain ⟨a, ha, ca, -⟩ := exists_bound reg cS (fun p hp => below p hp.2)
  obtain ⟨h, ch, cnt⟩ := reflect reg ca F
  refine ⟨h, ⟨ch.1, fun p hp pb => ch.2.1 p hp (ha p ⟨hp, pb⟩), ch.2.2⟩, fun p hp => ?_⟩
  by_contra nlt
  exact unc ((cnt p hp).mono fun x hx => lt_of_lt_of_le hx (not_lt.mp nlt))

/-- **The least core point is the same ordinal in every well-order with bounded countable
subsets**: it corresponds to the least core point of the ordinals. -/
theorem least_core_typein (reg : Reg Ω) :
    ∃ c : Ω, CoreI c ∧ (∀ c', CoreI c' → c ≤ c') ∧
      CoreI (Ordinal.typein (α := Ω) (· < ·) c) ∧
      ∀ d : Ordinal.{u}, CoreI d → Ordinal.typein (α := Ω) (· < ·) c ≤ d := by
  haveI : IsWellOrder Ω (· < ·) := {}
  obtain ⟨c, core, cc, least⟩ := exists_least_core reg
  have gmono : StrictMono fun x : Ω => (Ordinal.typein (α := Ω) (· < ·) x : Ordinal.{u}) :=
    fun a b h => (Ordinal.typein_lt_typein (· < ·)).mpr h
  have ginit : ∀ a p, p < (Ordinal.typein (α := Ω) (· < ·) a : Ordinal.{u}) →
      p ∈ Set.range fun x : Ω => (Ordinal.typein (α := Ω) (· < ·) x : Ordinal.{u}) :=
    fun a p h => Ordinal.typein_surj (· < ·) (h.trans (Ordinal.typein_lt_type (· < ·) a))
  obtain ⟨k1, k2⟩ := least_core_initial gmono ginit reg reg_ordinal core cc least
  exact ⟨c, core, least, k1, k2⟩

end Club

end LogicUnity.CrossRepo.ImageCore

#print axioms LogicUnity.CrossRepo.ImageCore.core_fwd
#print axioms LogicUnity.CrossRepo.ImageCore.least_core_initial
#print axioms LogicUnity.CrossRepo.ImageCore.core_first_uncountable
#print axioms LogicUnity.CrossRepo.ImageCore.least_core_typein
