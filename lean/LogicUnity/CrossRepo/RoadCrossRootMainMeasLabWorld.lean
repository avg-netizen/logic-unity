import LogicUnity.CrossRepo.RoadCrossRootMainMeasLabProg
import LogicUnity.CrossRepo.RoadCrossRootMainBenchFinDef

/-!
# Minimal copies along other well-orders

* `shf σ`: the map between iterates that renames the seeds by σ, also between different θ. It keeps the facts of the finite language, true and false (`shf_yh`).
* `low_inf`: along an infinite well-order J every tuple lies above the image of a tuple along ω with the same facts, for the enumeration of the first
  elements of J.
* `min_inf`, `min_names`: **so the minimal copies along J are the images of those along ω**: the list `minY D` with the first elements of J for the seeds.
* `shf_range`, `min_fin`: along an order with k elements they are the ones on the list that use only the seeds below k.
-/

namespace LogicUnity.CrossRepo.MainMeasLab
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainBench (lt_ren eq_ren yh_ren)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

theorem ren_ren {I : Type u} {J : Type v} {K : Type w} (f : J → K) (g : I → J) (L : Tm I) : (L.map (ren g)).map (ren f) = L.map (ren (f ∘ g)) := by
  rw [List.map_map]
  exact List.map_congr_left fun ⟨o, l⟩ _ => by cases o <;> rfl

/-- Names whose seeds are values of σ come from names. -/
theorem pull_ren {I : Type u} {J : Type v} {σ : I → J} : ∀ L : Tm J, (∀ t ∈ L, ∀ j, t.1 = some j → ∃ i, σ i = j) → ∃ L' : Tm I, L'.map (ren σ) = L
  | [], _ => ⟨[], rfl⟩
  | (o, k) :: L, H => by
    obtain ⟨L', e⟩ := pull_ren L fun t ht => H t (List.mem_cons_of_mem _ ht)
    cases o with
    | none => exact ⟨(none, k) :: L', by rw [List.map_cons, e]; rfl⟩
    | some i =>
      obtain ⟨i', e'⟩ := H _ List.mem_cons_self i rfl
      exact ⟨(some i', k) :: L', by rw [List.map_cons, e, ← e']; rfl⟩

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J] {n : ℕ}

/-- **Renaming the seeds**, as a map of points. -/
noncomputable def shf (σ : I → J) (p : (plus r h).Iter I) : (plus r' h').Iter J := pt r' h' ((all_named r h p).choose.map (ren σ))

theorem shf_pt {σ : I → J} (hσ : StrictMono σ) (L : Tm I) : shf r h r' h' σ (pt r h L) = pt r' h' (L.map (ren σ)) :=
  (eq_ren r h r' h' hσ _ _).mpr (all_named r h (pt r h L)).choose_spec

theorem shf_strict {σ : I → J} (hσ : StrictMono σ) : StrictMono (shf r h r' h' σ) := fun p q l => by
  obtain ⟨L, rfl⟩ := all_named r h p
  obtain ⟨M, rfl⟩ := all_named r h q
  rw [shf_pt r h r' h' hσ, shf_pt r h r' h' hσ]
  exact (lt_ren r h r' h' hσ _ _).mpr l

theorem shf_le {σ : I → J} (hσ : StrictMono σ) {x y : Fin n → (plus r h).Iter I} : shf r h r' h' σ ∘ x ≤ shf r h r' h' σ ∘ y ↔ x ≤ y :=
  forall_congr' fun _ => (shf_strict r h r' h' hσ).le_iff_le

theorem shf_inj {σ : I → J} (hσ : StrictMono σ) {x y : Fin n → (plus r h).Iter I} (e : shf r h r' h' σ ∘ x = shf r h r' h' σ ∘ y) : x = y :=
  funext fun a => (shf_strict r h r' h' hσ).injective (congrFun e a)

theorem shf_yh {σ : I → J} (hσ : StrictMono σ) (x : Fin n → (plus r h).Iter I) (c : Cd) (hc : In n c) :
    yh r' h' (shf r h r' h' σ ∘ x) c hc ↔ yh r h x c hc := by
  choose L hL using fun a => all_named r h (x a)
  obtain rfl : (fun a => pt r h (L a)) = x := funext hL
  refine Iff.trans (iff_of_eq ?_) (yh_ren r h r' h' hσ L c hc)
  exact congrArg (fun y => yh r' h' y c hc) (funext fun a => shf_pt r h r' h' hσ (L a))

theorem shf_copy {σ : I → J} (hσ : StrictMono σ) (D : Dat) (x : Fin D.1 → (plus r h).Iter I) : CopY r' h' D (shf r h r' h' σ ∘ x) ↔ CopY r h D x :=
  forall_congr' fun f => forall_congr' fun _ => forall_congr' fun hc => iff_congr (shf_yh r h r' h' hσ x f.1 hc) Iff.rfl

/-- **Every tuple along an infinite well-order lies above the image of a tuple along ω with the same facts.** -/
theorem low_inf [Infinite J] {en : ℕ → J} (hen : First en) (y : Fin n → (plus r' h').Iter J) : ∃ x : Fin n → (plus r h).Iter ℕ,
    (∀ c hc, yh r h x c hc ↔ yh r' h' y c hc) ∧ shf r h r' h' en ∘ x ≤ y := by
  classical
  choose L hL using fun a => all_named r' h' (y a)
  let A : Finset J := Finset.univ.biUnion fun a => supp (L a)
  have mA (a) (t) (ht : t ∈ L a) (j) (e : t.1 = some j) : j ∈ A := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, over_supp _ ht j e⟩
  choose L' hL' using fun a => pull_ren (σ := (Subtype.val : A → J)) (L a) fun t ht j e => ⟨⟨j, mA a t ht j e⟩, rfl⟩
  have sv : StrictMono (Subtype.val : A → J) := fun _ _ l => l
  have sr : StrictMono fun i : A => rk A i.1 := fun i i' l => rk_lt i.2 l
  have es := MainBench.First.strict hen
  refine ⟨fun a => pt r h ((L' a).map (ren fun i : A => rk A i.1)), fun c hc => ?_, fun a => ?_⟩
  · refine (yh_ren r h r h sr L' c hc).trans ((yh_ren r h r' h' sv L' c hc).symm.trans (iff_of_eq ?_))
    exact congrArg (fun y => yh r' h' y c hc) (funext fun a => by rw [hL']; exact hL a)
  · change shf r h r' h' en (pt r h _) ≤ y a
    rw [shf_pt r h r' h' es, ren_ren, ← hL a, ← hL' a]
    let f (j : J) : J := if H : ∃ i : A, en (rk A i.1) = j then H.choose.1 else j
    have hf (i : A) : f (en (rk A i.1)) = i.1 := by
      have H : ∃ i' : A, en (rk A i'.1) = en (rk A i.1) := ⟨i, rfl⟩
      simp only [f, dif_pos H]
      exact congrArg Subtype.val (sr.injective (es.injective H.choose_spec))
    have := ren_ge r' h' (σ := f) (K := (L' a).map (ren (en ∘ fun i : A => rk A i.1))) fun t ht j e => by
      obtain ⟨⟨o, l⟩, -, rfl⟩ := List.mem_map.mp ht
      cases o with
      | none => exact absurd e (by simp [ren])
      | some i =>
        obtain rfl := Option.some.inj e
        rw [Function.comp, hf i]; exact (hen A).1 _ i.2
    rw [ren_ren] at this
    exact this.trans_eq (by rw [show f ∘ en ∘ (fun i : A => rk A i.1) = Subtype.val from funext hf])

/-- **The minimal copies along an infinite well-order are the images of those along ω.** -/
theorem min_inf [Infinite J] {en : ℕ → J} (hen : First en) (D : Dat) (y : Fin D.1 → (plus r' h').Iter J) :
    Minimal (CopY r' h' D) y ↔ ∃ x, Minimal (CopY r h D) x ∧ y = shf r h r' h' en ∘ x := by
  have es := MainBench.First.strict hen
  have low {y : Fin D.1 → (plus r' h').Iter J} (H : CopY r' h' D y) : ∃ x, CopY r h D x ∧ shf r h r' h' en ∘ x ≤ y := by
    obtain ⟨x, e, l⟩ := low_inf r h r' h' hen y
    exact ⟨x, fun f hf hc => (e _ hc).trans (H f hf hc), l⟩
  constructor
  · intro M
    obtain ⟨x, hx, l⟩ := low M.prop
    obtain ⟨z, lz, Mz⟩ := below_min r h D hx
    have l2 := ((shf_le r h r' h' es).mpr lz).trans l
    exact ⟨z, Mz, le_antisymm (M.le_of_le ((shf_copy r h r' h' es D z).mpr Mz.prop) l2) l2⟩
  · rintro ⟨x, M, rfl⟩
    refine ⟨(shf_copy r h r' h' es D x).mpr M.prop, fun z hz l => ?_⟩
    obtain ⟨x', hx', l'⟩ := low hz
    exact ((shf_le r h r' h' es).mpr (M.le_of_le hx' ((shf_le r h r' h' es).mp (l'.trans l)))).trans l'

/-- **The same names for all infinite well-orders and all θ**: the list `minY D`, with the first elements for the seeds. -/
theorem min_names [Infinite J] {en : ℕ → J} (hen : First en) (D : Dat) (y : Fin D.1 → (plus r' h').Iter J) :
    Minimal (CopY r' h' D) y ↔ ∃ v ∈ minY D, y = fun a : Fin D.1 => pt r' h' ((nmA v a).map (ren en)) := by
  have es := MainBench.First.strict hen
  rw [min_inf r' h' r' h' hen]
  constructor
  · rintro ⟨x, M, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (minY_iff r' h' D x).mp M
    exact ⟨v, hv, funext fun a => shf_pt r' h' r' h' es _⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, (minY_iff r' h' D _).mpr ⟨v, hv, rfl⟩, (funext fun a => shf_pt r' h' r' h' es _).symm⟩

/-- The values of a shift onto the seeds below k are the points below seed k. -/
theorem shf_range {σ : J → ℕ} (hσ : StrictMono σ) {k : ℕ} (hk : ∀ m, m < k ↔ ∃ j, σ j = m) (p : (plus r h).Iter ℕ) :
    p < pt r h [(some k, [])] ↔ ∃ q, shf r' h' r h σ q = p := by
  constructor
  · intro l
    obtain ⟨L, rfl⟩ := all_named r h p
    obtain ⟨L', e⟩ := pull_ren (σ := σ) L fun t ht j e => (hk j).mp ((before_iff r h L k).mp l t ht j e)
    exact ⟨pt r' h' L', by rw [shf_pt r' h' r h hσ, e]⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨L, rfl⟩ := all_named r' h' q
    rw [shf_pt r' h' r h hσ, before_iff]
    intro t ht j e
    obtain ⟨⟨o, l⟩, -, rfl⟩ := List.mem_map.mp ht
    cases o with
    | none => exact absurd e (by simp [ren])
    | some i => exact (hk j).mpr ⟨i, Option.some.inj e⟩

theorem shf_ranges {σ : J → ℕ} (hσ : StrictMono σ) {k : ℕ} (hk : ∀ m, m < k ↔ ∃ j, σ j = m) (x : Fin n → (plus r h).Iter ℕ) :
    (∀ a, x a < pt r h [(some k, [])]) ↔ ∃ y, shf r' h' r h σ ∘ y = x := by
  constructor
  · intro H
    choose y hy using fun a => (shf_range r h r' h' hσ hk (x a)).mp (H a)
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩ a
    exact (shf_range r h r' h' hσ hk _).mpr ⟨y a, rfl⟩

/-- **Along a finite order the minimal copies are the ones along ω that fit.** -/
theorem min_fin {σ : J → ℕ} (hσ : StrictMono σ) {k : ℕ} (hk : ∀ m, m < k ↔ ∃ j, σ j = m) (D : Dat) (y : Fin D.1 → (plus r' h').Iter J) :
    Minimal (CopY r' h' D) y ↔ Minimal (CopY r h D) (shf r' h' r h σ ∘ y) := by
  constructor
  · intro M
    refine ⟨(shf_copy r' h' r h hσ D y).mpr M.prop, fun z hz l => ?_⟩
    obtain ⟨z, rfl⟩ := (shf_ranges r h r' h' hσ hk z).mp fun a => (l a).trans_lt ((shf_ranges r h r' h' hσ hk _).mpr ⟨y, rfl⟩ a)
    exact (shf_le r' h' r h hσ).mpr (M.le_of_le ((shf_copy r' h' r h hσ D z).mp hz) ((shf_le r' h' r h hσ).mp l))
  · intro M
    exact ⟨(shf_copy r' h' r h hσ D y).mp M.prop, fun z hz l =>
      (shf_le r' h' r h hσ).mp (M.le_of_le ((shf_copy r' h' r h hσ D z).mpr hz) ((shf_le r' h' r h hσ).mpr l))⟩

end

/-- A finite order as a beginning of ω. -/
theorem exists_begin (J : Type v) [LinearOrder J] [Finite J] : ∃ (k : ℕ) (σ : J → ℕ), StrictMono σ ∧ ∀ m, m < k ↔ ∃ j, σ j = m := by
  have := Fintype.ofFinite J
  let e : Fin (Fintype.card J) ≃o J := Fintype.orderIsoFinOfCardEq J rfl
  exact ⟨Fintype.card J, fun j => (e.symm j).1, fun _ _ l => e.symm.strictMono l, fun m => ⟨fun hm => ⟨e ⟨m, hm⟩, by simp⟩, by rintro ⟨j, rfl⟩; exact (e.symm j).2⟩⟩

end LogicUnity.CrossRepo.MainMeasLab

#print axioms LogicUnity.CrossRepo.MainMeasLab.min_names
#print axioms LogicUnity.CrossRepo.MainMeasLab.min_fin
