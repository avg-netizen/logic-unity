import LogicUnity.CrossRepo.ImageInvarianceHull
import LogicUnity.CrossRepo.CompletionLosSeeds

/-! Initial segments, and a certificate in the countable ordinals.

`closed_of_initial`: a strictly increasing map whose range is an initial segment, from a
well-order with no greatest point, is closed.  So the facts of the image system with
completion do not change along it (`fact_initial`).

`countable_imageCert`: if a normal measure exists on some well-order, there is a sequence of
countable ordinals that certifies every valid pattern in the largest image system of the
ordinals, completion included. -/

namespace LogicUnity.CrossRepo.ImageInvariance

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.CompletionLos (Resp bad bad_spec seed_imageCert)
open LogicUnity.CrossRepo.TriplesMeasureSeeds

set_option linter.unusedSectionVars false

universe u v

local notation "Fct" => SubtleOmega.Fact

theorem le_last {γ : Type*} [LinearOrder γ] {L : List γ} (pw : L.Pairwise (· < ·)) {d : γ}
    (top : L.getLast? = some d) : ∀ x ∈ L, x ≤ d := by
  intro x hx
  obtain ⟨L', rfl⟩ := List.getLast?_eq_some_iff.mp top
  rcases List.mem_append.mp hx with h | h
  · exact ((List.pairwise_append.mp pw).2.2 x h d (by simp)).le
  · rw [List.mem_singleton] at h
    exact h.le

section Initial

variable {α : Type u} {β : Type v} [LinearOrder α] [WellFoundedLT α] [LinearOrder β]
  [WellFoundedLT β] {f : α → β}

/-- **An initial-segment embedding of an order with no greatest point is closed.** -/
theorem closed_of_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (nomax : ∀ a : α, ∃ b, a < b) : ClosedI f := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro xs c l F ⟨h', hm, hf, hp, hk⟩
    let g : β → α := fun q => if hq : q ∈ Set.range f then hq.choose else c
    have fg : ∀ q, q ∈ Set.range f → f (g q) = q := fun q hq => by
      simp only [g, dif_pos hq]
      exact hq.choose_spec
    have gf : ∀ a, g (f a) = a := fun a => mono.injective (fg (f a) ⟨a, rfl⟩)
    let above : α → α := fun a => (nomax a).choose
    have ab : ∀ a, a < above a := fun a => (nomax a).choose_spec
    have itm : ∀ a, StrictMono fun n : ℕ => above^[n] a := fun a =>
      strictMono_nat_of_lt_succ fun n => by
        rw [Function.iterate_succ_apply']
        exact ab _
    let Lo : Finset α := F.filter fun p => h' (f p) ∈ Set.range f
    let b₀ : α := (insert c (Lo.image fun p => g (h' (f p)))).max' (Finset.insert_nonempty _ _)
    have hb₀ : ∀ p ∈ F, h' (f p) ∈ Set.range f → h' (f p) ≤ f b₀ := by
      intro p hp hr
      have le : g (h' (f p)) ≤ b₀ :=
        Finset.le_max' (insert c (Lo.image fun p => g (h' (f p)))) _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hr⟩, rfl⟩))
      rw [← fg _ hr]
      exact mono.monotone le
    let idx : α → ℕ := fun p => (F.filter (· < p)).card
    have idxm : ∀ y ∈ F, ∀ z, y < z → idx y < idx z := by
      intro y hy z yz
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun sub => ?_⟩
      · obtain ⟨hxF, hxy⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxF, hxy.trans yz⟩
      · have := sub (Finset.mem_filter.mpr ⟨hy, yz⟩)
        exact lt_irrefl y (Finset.mem_filter.mp this).2
    let h'' : β → β := fun q =>
      if q ∈ F.image f ∧ h' q ∉ Set.range f then f (above^[idx (g q) + 1] b₀) else h' q
    have inr : ∀ q, h' q ∈ Set.range f → h'' q = h' q := fun q hr => by
      simp only [h'', hr, not_true_eq_false, and_false, if_false]
    have outr : ∀ p ∈ F, h' (f p) ∉ Set.range f → h'' (f p) = f (above^[idx p + 1] b₀) := by
      intro p hp hr
      simp only [h'', Finset.mem_image_of_mem f hp, hr, not_false_eq_true, and_self, if_true, gf]
    have base : ∀ n, b₀ < above^[n + 1] b₀ := fun n => itm b₀ (Nat.succ_pos n)
    refine ⟨h'', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro y' hy' z' hz' yz'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
      have yz : y < z := mono.lt_iff_lt.mp yz'
      have lt' := hm _ hy' _ hz' yz'
      by_cases ry : h' (f y) ∈ Set.range f
      · by_cases rz : h' (f z) ∈ Set.range f
        · rw [inr _ ry, inr _ rz]
          exact lt'
        · rw [inr _ ry, outr z hz rz]
          exact (hb₀ y hy ry).trans_lt (mono (base _))
      · by_cases rz : h' (f z) ∈ Set.range f
        · obtain ⟨a, ha⟩ := rz
          exact absurd (init a _ (ha ▸ lt')) ry
        · rw [outr y hy ry, outr z hz rz]
          exact mono (itm b₀ (Nat.succ_lt_succ (idxm y hy z yz)))
    · intro y' hy' below
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      have e := hf _ hy' below
      have r : h' (f y) ∈ Set.range f := by rw [e]; exact ⟨y, rfl⟩
      rw [inr _ r, e]
    · intro i a' b' ha' hb' bF
      have e := hp i a' b' ha' hb' bF
      have ar : a' ∈ Set.range f := by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? ha')
        exact ⟨a, rfl⟩
      have r : h' b' ∈ Set.range f := by rw [e]; exact ar
      rw [inr _ r, e]
    · intro ys' m low sub
      have keep := hk ys' m low sub
      obtain ⟨fa, lt⟩ := keep
      have eq : ys'.map h'' = ys'.map h' := by
        refine List.map_congr_left fun y' hy' => inr _ ?_
        cases hl : (ys'.map h').getLast? with
        | none =>
          have e : ys'.map h' = [] := List.getLast?_eq_none_iff.mp hl
          rw [List.map_eq_nil_iff] at e
          rw [e] at hy'
          simp at hy'
        | some d =>
          have le := le_last (fact_shape fa).1 hl _ (List.mem_map_of_mem hy')
          exact init c _ (le.trans_lt (lt d hl))
      rw [eq]
      exact ⟨fa, lt⟩
    · intro p hp
      by_cases r : h' (f p) ∈ Set.range f
      · rw [inr _ r]
        exact r
      · rw [outr p hp r]
        exact ⟨_, rfl⟩
  · intro xs c l nr
    obtain ⟨lt, no⟩ := bad_spec nr
    let g : β → α := fun q => if hq : q ∈ Set.range f then hq.choose else c
    have fg : ∀ q, q ∈ Set.range f → f (g q) = q := fun q hq => by
      simp only [g, dif_pos hq]
      exact hq.choose_spec
    let F' := bad (BelowR Fct (f c)) (xs.map f) (f c) l
    have eF : (F'.image g).image f = F' := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := F')]
      exact Finset.image_congr fun q hq => fg q (init c q (lt q hq))
    refine ⟨F'.image g, fun y hy => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      apply mono.lt_iff_lt.mp
      rw [fg q (init c q (lt q hq))]
      exact lt q hq
    · rw [eF]
      exact no
  · rintro ws us c k tp suit ⟨ys', ans, fl⟩
    let g : β → α := fun q => if hq : q ∈ Set.range f then hq.choose else c
    have fg : ∀ q, q ∈ Set.range f → f (g q) = q := fun q hq => by
      simp only [g, dif_pos hq]
      exact hq.choose_spec
    have cmem : f c ∈ (ws.map f).drop (2 * k) := by
      apply List.mem_of_getLast?
      rw [List.getLast?_drop, if_neg (by rw [List.length_map, suit.1]; omega), top_map tp]
    have e : (ys'.map g).map f = ys' := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id ys']
      exact List.map_congr_left fun q hq => fg q (init c q ((ans.2.2.1 q hq).2 _ cmem))
    refine ⟨ys'.map g, ?_⟩
    rw [e]
    exact ⟨ans, fl⟩
  · intro ws c k tp inS basic
    obtain ⟨suit', req', -⟩ := choice_spec inS basic
    let g : β → α := fun q => if hq : q ∈ Set.range f then hq.choose else c
    have fg : ∀ q, q ∈ Set.range f → f (g q) = q := fun q hq => by
      simp only [g, dif_pos hq]
      exact hq.choose_spec
    have cmem : f c ∈ (ws.map f).drop k := by
      apply List.mem_of_getLast?
      rw [List.getLast?_drop, if_neg (by rw [suit'.1]; omega), top_map tp]
    refine ⟨(choice (f c) (ws.map f, k)).map g, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (choice (f c) (ws.map f, k))]
    exact List.map_congr_left fun q hq => fg q (init c q ((req'.2.2 q hq).2 _ cmem))

/-- **Facts do not change along an initial-segment embedding.** -/
theorem fact_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (nomax : ∀ a : α, ∃ b, a < b) (zs : List α) (l : ℕ) : Fct zs l ↔ Fct (zs.map f) l :=
  fact_closed' mono (closed_of_initial mono init nomax) zs l

end Initial

section Countable

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed in
open LogicUnity.CrossRepo.ReflectionCertificates in
/-- **A certificate in the countable ordinals.** If a normal measure exists on some
well-order, a sequence of countable ordinals certifies every valid pattern in the largest
image system of the ordinals, completion included. -/
theorem countable_imageCert (M : NormalMeasure Ω) :
    ∃ θ : ℕ → Ordinal.{u}, (∀ i, θ i < (Cardinal.aleph 1).ord) ∧
      ∀ P : Pat, Valid P → Cert (imageSystem Ordinal.{u}).toSys P θ := by
  classical
  have Unm : ∀ p : IterUlt M, ∃ q, p < q := by
    intro p
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    exact ⟨seed a.arity, arity_le_lt_seed M a.fn⟩
  obtain ⟨B, AB, Bc, cl, nm⟩ := hull_closed (Λ := IterUlt M)
    (A := Set.range (seed (M := M))) (Set.countable_range _)
  haveI : Countable B := Bc.to_subtype
  have Bnm : ∀ b : B, ∃ b' : B, b < b' := by
    intro b
    obtain ⟨y, hy, lt⟩ := nm b.1 b.2 (Unm b.1)
    exact ⟨⟨y, hy⟩, lt⟩
  haveI : IsWellOrder B (· < ·) := {}
  let g : B → Ordinal.{u} := fun b => Ordinal.typein (· < ·) b
  have gmono : StrictMono g := fun a b h => (Ordinal.typein_lt_typein (· < ·)).mpr h
  have ginit : ∀ a p, p < g a → p ∈ Set.range g := fun a p h =>
    Ordinal.typein_surj (· < ·) (h.trans (Ordinal.typein_lt_type (· < ·) a))
  let θB : ℕ → B := fun i => ⟨seed i, AB ⟨i, rfl⟩⟩
  have small : Ordinal.type (α := B) (· < ·) < (Cardinal.aleph 1).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_type]
    exact (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt Cardinal.aleph0_lt_aleph_one
  refine ⟨fun i => g (θB i), fun i => (Ordinal.typein_lt_type (· < ·) (θB i)).trans small,
    fun P v => ⟨fun i j ij _ => gmono (seed_strictMono M ij), fun r hr => ?_⟩⟩
  have f0 := (seed_imageCert M v).rows r hr
  have f1 : Fct (r.1.map θB) r.2 := by
    refine (hull_fact cl _ _).mpr ?_
    rw [List.map_map]
    exact f0
  have f2 := (fact_initial gmono ginit Bnm _ _).mp f1
  rw [List.map_map] at f2
  exact f2

end Countable

end LogicUnity.CrossRepo.ImageInvariance

#print axioms LogicUnity.CrossRepo.ImageInvariance.closed_of_initial
#print axioms LogicUnity.CrossRepo.ImageInvariance.fact_initial
#print axioms LogicUnity.CrossRepo.ImageInvariance.countable_imageCert
