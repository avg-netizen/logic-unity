import LogicUnity.CrossRepo.MeasuredChain

/-! Measurable points are indiscernible for order and facts.

`Λ` is a well-order with a normal measure.  A point `b` is *measurable* (`MeasPt b`) when the
order below `b` carries a normal measure.

`at_seeds`: let `a` be a measurable point with measure `Ma` below it, and `K` an increasing
list of measurable points at or above `a`.  A formula with parameters below `a` holds of `K` in
`Λ` exactly when it holds for `Ma × … × Ma`-almost every tuple below `a`.

`indiscernible`: so any two increasing lists of measurable points of the same length satisfy the
same formulas with parameters below both.

`same_theory`: any two well-orders with normal measures satisfy the same sentences.

Proof.  Iterate the order below `a` along the index set `Λ`; the result is `Λ` (`chain_iso`).
Under that isomorphism the first seed is `a` (`seed_min`), and the seed with index `b` is `b`
for every measurable `b` above `a` (`seed_fixed`): the part of the iteration below that seed is
the iteration along the indices below `b`, which is the order below `b` by `chain_iso` again.
Tuples of seeds satisfy what holds almost everywhere (`seeds_sat`, A-R1560). -/

namespace LogicUnity.CrossRepo.MeasuredChain

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MixedIter
open LogicUnity.CrossRepo.MeasuresAgree
open LogicUnity.CrossRepo.FactLogic (Fm Sat bd sat_congr push)
open LogicUnity.CrossRepo.TriplesMeasureSeeds (nonempty_of_normalMeasure)

set_option linter.unusedSectionVars false

universe u

section Points

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {Λ : Type u} [LinearOrder Λ]
  [WellFoundedLT Λ] (S : Λ → NormalMeasure Ω)

/-- The measures at the indices below `b`. -/
abbrev below (b : Λ) : Set.Iio b → NormalMeasure Ω := fun j => S j.1

theorem val_mono (b : Λ) : StrictMono (Subtype.val : Set.Iio b → Λ) := fun _ _ h => h

/-- The iteration along the indices below `b`, inside the whole iteration. -/
noncomputable def inc (b : Λ) : Ult (below S b) → Ult S :=
  emb (below S b) S (val_mono b) (fun _ => rfl)

theorem inc_strictMono (b : Λ) : StrictMono (inc S b) :=
  emb_strictMono (below S b) S (val_mono b) (fun _ => rfl)

theorem inc_lt (b : Λ) (q : Ult (below S b)) : inc S b q < seed S b := by
  obtain ⟨g, rfl⟩ : ∃ g, q = mk _ g := ⟨out _ q, (mk_out _ q).symm⟩
  change emb (below S b) S (val_mono b) (fun _ => rfl) (mk _ g) < seed S b
  rw [emb_mk]
  refine lt_seed_of_sup S fun j hj => ?_
  obtain ⟨j0, -, rfl⟩ := Finset.mem_image.mp hj
  exact j0.2

/-- Everything below the seed `b` comes from the iteration along the indices below `b`. -/
theorem inc_onto (b : Λ) {p : Ult S} (hp : p < seed S b) : ∃ q, inc S b q = p := by
  classical
  obtain ⟨g, rfl, lo⟩ := below_seed S hp
  let up : (Set.Iio b → Ω) → Λ → Ω := fun s j => if h : j < b then s ⟨j, h⟩ else dflt S j
  refine ⟨mk _ ⟨fun s => g.f (up s), g.F.subtype (fun j => j ∈ Set.Iio b), ?_⟩, ?_⟩
  · intro s s' a
    refine g.sup _ _ fun j hj => ?_
    have jb : j < b := lo j hj
    simp only [up, dif_pos jb]
    exact a ⟨j, jb⟩ (Finset.mem_subtype.mpr hj)
  · change emb (below S b) S (val_mono b) (fun _ => rfl) (mk _ _) = mk S g
    rw [emb_mk]
    refine (mk_eq S).mpr (ae_of_forall S fun s => ?_)
    change g.f (up (s ∘ Subtype.val)) = g.f s
    refine g.sup _ _ fun j hj => ?_
    have jb : j < b := lo j hj
    simp only [up, dif_pos jb]
    rfl

/-- **The seed with a measurable index `b` above `a` is the point `b`.** -/
theorem seed_fixed {ι : Ω → Λ} (hι : StrictMono ι) {a : Λ} (rng : ∀ y, y ∈ Set.range ι ↔ y < a)
    (h : Ult S ≃o Λ) {b : Λ} (ab : a < b) (Nb : NormalMeasure (Set.Iio b)) :
    h (seed S b) = b := by
  classical
  let ι' : Ω → Set.Iio b := fun x => ⟨ι x, ((rng _).mp ⟨x, rfl⟩).trans ab⟩
  have rng' : ∀ y : Set.Iio b, y ∈ Set.range ι' ↔ y < (⟨a, ab⟩ : Set.Iio b) := by
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      exact (rng _).mp ⟨x, rfl⟩
    · intro hy
      obtain ⟨x, hx⟩ := (rng y.1).mpr hy
      exact ⟨x, Subtype.ext hx⟩
  obtain ⟨hb, -⟩ := chain_iso Nb (below S b) (ι := ι') (fun _ _ l => hι l) rng'
  have le_b : b ≤ h (seed S b) := (h.strictMono.comp (seed_strictMono S)).le_apply
  let f : Ult S → Λ := fun x =>
    if hx : x < seed S b then (hb (inc_onto S b hx).choose).1 else h x
  have fs : StrictMono f := by
    intro x y xy
    by_cases hy : y < seed S b
    · have hx : x < seed S b := xy.trans hy
      simp only [f, dif_pos hx, dif_pos hy]
      have lt : (inc_onto S b hx).choose < (inc_onto S b hy).choose :=
        (inc_strictMono S b).lt_iff_lt.mp (by
          rw [(inc_onto S b hx).choose_spec, (inc_onto S b hy).choose_spec]
          exact xy)
      exact hb.strictMono lt
    · by_cases hx : x < seed S b
      · simp only [f, dif_pos hx, dif_neg hy]
        have l1 : (hb (inc_onto S b hx).choose).1 < b := (hb _).2
        exact lt_of_lt_of_le l1 (le_b.trans (h.monotone (not_lt.mp hy)))
      · simp only [f, dif_neg hx, dif_neg hy]
        exact h.strictMono xy
  refine iso_point h fs (seed_strictMono S) (fun x hx => ?_) (fun y hy => seed_strictMono S hy)
  simp only [f, dif_pos hx]
  exact (hb _).2

/-- **The first seed is the point `a`.** -/
theorem seed_min {ι : Ω → Λ} {a : Λ} (rng : ∀ y, y ∈ Set.range ι ↔ y < a)
    (h : Ult S ≃o Λ) (hk : ∀ c, h (konst S c) = ι c) {i0 : Λ} (hmin : ∀ j : Λ, ¬ j < i0) :
    h (seed S i0) = a := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := h.surjective a
    by_contra no
    have lt : p < seed S i0 := by
      by_contra n2
      exact no (hp ▸ h.monotone (not_lt.mp n2))
    obtain ⟨g, rfl, lo⟩ := below_seed S lt
    have e : g.F = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => hmin j (lo j hj)
    rw [mk_empty S e, hk] at hp
    exact absurd ((rng _).mp ⟨_, hp⟩) (lt_irrefl a)
  · by_contra no
    obtain ⟨c, hc⟩ := (rng _).mpr (not_le.mp no)
    have e : konst S c = seed S i0 := h.injective ((hk c).trans hc)
    have l := konst_lt_seed S c i0
    rw [e] at l
    exact lt_irrefl _ l

end Points

section Indiscernible

variable {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]

/-- A point below which there is a normal measure. -/
def MeasPt (b : Λ) : Prop := Nonempty (NormalMeasure (Set.Iio b))

/-- **Truth at measurable points is truth almost everywhere below the first of them.** -/
theorem at_seeds (W : NormalMeasure Λ) {a : Λ} (Ma : NormalMeasure (Set.Iio a)) {K : List Λ}
    (pw : K.Pairwise (· < ·)) (ge : ∀ b ∈ K, a ≤ b) (ms : ∀ b ∈ K, a < b → MeasPt b)
    (φ : Fm) (v : ℕ → Set.Iio a) :
    Sat φ (K.foldr push (fun k => (v k).1)) ↔
      AEL (List.replicate K.length Ma) (fun xs => Sat φ (xs.foldr push v)) := by
  classical
  haveI : Nonempty Λ := nonempty_of_normalMeasure W
  let S : Λ → NormalMeasure (Set.Iio a) := fun _ => Ma
  have hι : StrictMono (Subtype.val : Set.Iio a → Λ) := fun _ _ l => l
  have rng : ∀ y, y ∈ Set.range (Subtype.val : Set.Iio a → Λ) ↔ y < a := fun y =>
    ⟨by rintro ⟨x, rfl⟩; exact x.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  obtain ⟨h, hk⟩ := chain_iso W S hι rng
  obtain ⟨i0, -, hmin0⟩ := wellFounded_lt.has_min (Set.univ : Set Λ) ⟨a, trivial⟩
  have hmin : ∀ j : Λ, ¬ j < i0 := fun j => hmin0 j trivial
  let idx : Λ → Λ := fun b => if b = a then i0 else b
  have hseed : ∀ b ∈ K, h (seed S (idx b)) = b := by
    intro b hb
    by_cases e : b = a
    · simp only [idx, if_pos e]
      rw [e]
      exact seed_min S rng h hk hmin
    · simp only [idx, if_neg e]
      have ab : a < b := lt_of_le_of_ne (ge b hb) (Ne.symm e)
      obtain ⟨Nb⟩ := ms b hb ab
      exact seed_fixed S hι rng h ab Nb
  have pwI : (K.map idx).Pairwise (· < ·) := by
    refine List.pairwise_map.mpr (pw.imp_of_mem ?_)
    intro b b' hb _ l
    have ab' : a < b' := (ge b hb).trans_lt l
    have e' : idx b' = b' := if_neg (ne_of_gt ab')
    change idx b < idx b'
    rw [e']
    by_cases e : b = a
    · simp only [idx, if_pos e]
      exact (not_lt.mp (hmin a)).trans_lt ab'
    · simp only [idx, if_neg e]
      exact l
  have eS : (K.map idx).map S = List.replicate K.length Ma :=
    List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      rfl⟩
  have eK : ((K.map idx).map (seed S)).map h = K := by
    rw [List.map_map, List.map_map]
    conv_rhs => rw [← List.map_id K]
    exact List.map_congr_left fun b hb => hseed b hb
  have nm : ∀ p : Ult S, ∃ q, p < q := fun p => by
    obtain ⟨i, hi⟩ := lt_some_seed W S p
    exact ⟨_, hi⟩
  have ev : (fun k => h (konst S (v k))) = fun k => (v k).1 := funext fun k => hk _
  rw [← eS, ← seeds_sat S (K.map idx) pwI φ v, sat_iso h nm φ, foldr_push_map, eK, ev]

/-- **Measurable points are indiscernible.**  Increasing lists of measurable points of the same
length satisfy the same formulas, with parameters below all of them. -/
theorem indiscernible (W : NormalMeasure Λ) {L L' : List Λ} (pw : L.Pairwise (· < ·))
    (pw' : L'.Pairwise (· < ·)) (len : L.length = L'.length) (hL : ∀ b ∈ L, MeasPt b)
    (hL' : ∀ b ∈ L', MeasPt b) (φ : Fm) (v : ℕ → Λ) (hv : ∀ k, ∀ b ∈ L, v k < b)
    (hv' : ∀ k, ∀ b ∈ L', v k < b) : Sat φ (L.foldr push v) ↔ Sat φ (L'.foldr push v) := by
  cases L with
  | nil =>
    have e : L' = [] := List.length_eq_zero_iff.mp len.symm
    subst e
    exact Iff.rfl
  | cons x xs =>
    cases L' with
    | nil => simp at len
    | cons y ys =>
      have hx := hL x (by simp)
      have hy := hL' y (by simp)
      have ma : MeasPt (min x y) := by
        rcases min_choice x y with e | e
        · rw [e]; exact hx
        · rw [e]; exact hy
      obtain ⟨Ma⟩ := ma
      have gex : ∀ b ∈ x :: xs, min x y ≤ b := by
        intro b hb
        rcases List.mem_cons.mp hb with e | hb
        · rw [e]; exact min_le_left _ _
        · exact (min_le_left _ _).trans (List.rel_of_pairwise_cons pw hb).le
      have gey : ∀ b ∈ y :: ys, min x y ≤ b := by
        intro b hb
        rcases List.mem_cons.mp hb with e | hb
        · rw [e]; exact min_le_right _ _
        · exact (min_le_right _ _).trans (List.rel_of_pairwise_cons pw' hb).le
      let v' : ℕ → Set.Iio (min x y) := fun k =>
        ⟨v k, lt_min (hv k x (by simp)) (hv' k y (by simp))⟩
      have A := at_seeds W Ma pw gex (fun b hb _ => hL b hb) φ v'
      have B := at_seeds W Ma pw' gey (fun b hb _ => hL' b hb) φ v'
      rw [len] at A
      exact A.trans B.symm

end Indiscernible

section Theory

variable {Ω Λ : Type u} [LinearOrder Ω] [WellFoundedLT Ω] [LinearOrder Λ] [WellFoundedLT Λ]

theorem same_theory_of_le (M : NormalMeasure Ω) (W : NormalMeasure Λ)
    (le : Ordinal.type (α := Ω) (· < ·) ≤ Ordinal.type (α := Λ) (· < ·)) (φ : Fm)
    (hφ : bd φ = 0) (v : ℕ → Ω) (v' : ℕ → Λ) : Sat φ v ↔ Sat φ v' := by
  obtain ⟨f⟩ := Ordinal.type_le_iff.mp le
  have closed : ∀ w : ℕ → Λ, Sat φ w ↔ Sat φ v' := fun w =>
    sat_congr φ fun i hi => absurd hi (by rw [hφ]; exact Nat.not_lt_zero i)
  rcases f.eq_or_principal with sur | ⟨b, hb⟩
  · let h : Ω ≃o Λ := OrderIso.ofRelIsoLT (RelIso.ofSurjective f.toRelEmbedding sur)
    have nm : ∀ x : Ω, ∃ y, x < y := fun x => by
      obtain ⟨y, -, hy⟩ := M.above Filter.univ_mem x
      exact ⟨y, hy⟩
    exact (sat_iso h nm φ v).trans (closed _)
  · exact (elementary W M (ι := f) (fun _ _ l => f.map_rel_iff.mpr l) hb φ v).trans (closed _)

/-- **Any two well-orders with normal measures satisfy the same sentences** over order and the
facts of the image system with completion. -/
theorem same_theory (M : NormalMeasure Ω) (W : NormalMeasure Λ) (φ : Fm) (hφ : bd φ = 0)
    (v : ℕ → Ω) (v' : ℕ → Λ) : Sat φ v ↔ Sat φ v' := by
  rcases le_total (Ordinal.type (α := Ω) (· < ·)) (Ordinal.type (α := Λ) (· < ·)) with le | le
  · exact same_theory_of_le M W le φ hφ v v'
  · exact (same_theory_of_le W M le φ hφ v' v).symm

end Theory

end LogicUnity.CrossRepo.MeasuredChain

#print axioms LogicUnity.CrossRepo.MeasuredChain.seed_fixed
#print axioms LogicUnity.CrossRepo.MeasuredChain.at_seeds
#print axioms LogicUnity.CrossRepo.MeasuredChain.indiscernible
#print axioms LogicUnity.CrossRepo.MeasuredChain.same_theory
