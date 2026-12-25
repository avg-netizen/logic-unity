import LogicUnity.CrossRepo.RoadRankBNarrow
import LogicUnity.CrossRepo.SubtleLongPlay
import LogicUnity.CrossRepo.ImageCoreStages
import Mathlib.Order.Shrink

/-!
# Finite charts with long extensions give displays of every finite size

The hypothesis of `ranked_of_longCharts` (A-R1360) implies that of `ranked_of_available`.

* `chart_move`: a chart with long extensions stays one when the well-order is made longer.  This
  removes the case of a greatest point (`chart_tail`).
* `chart_facts`: every sublist of such a chart is a fact of the largest image system at every
  legal step (`long_fact`).
* `full_at`: these facts come down to a countable suborder (`hull_fact`) and from there to the
  ordinals (`fact_initial`).
* `full_of_longCharts`, `available_of_longCharts`.
-/

namespace LogicUnity.CrossRepo.DisplayLongChart
open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.BOPath.Interval
open JointPinsFullDemandReduction

universe u
variable {Ω Λ : Type u} [LinearOrder Ω] [LinearOrder Λ]

/-! ### Long charts move to a longer well-order -/

section Move
variable {f : Ω → Λ} (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)

/-- An assignment read along `f`. -/
def back (f : Ω → Λ) (A : List Λ → Set (List Λ × ℕ)) (zs : List Ω) : Set (List Ω × ℕ) :=
  {q | (q.1.map f, q.2) ∈ A (zs.map f)}

omit [LinearOrder Ω] [LinearOrder Λ] in
theorem lift {L : List Λ} (h : ∀ p ∈ L, p ∈ Set.range f) : ∃ K : List Ω, K.map f = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons a L ih =>
    obtain ⟨b, rfl⟩ := h a (by simp)
    obtain ⟨K, rfl⟩ := ih fun p m => h p (by simp [m])
    exact ⟨b :: K, rfl⟩

include mono init in
theorem homog_move {A : List Λ → Set (List Λ × ℕ)} {xs : List Ω} (H : HomogFin (back f A) xs) :
    HomogFin A (xs.map f) := by
  refine ⟨List.pairwise_map.mpr (H.1.imp fun h => mono h), ?_⟩
  intro s t hs ht le x hd p n lo mem
  obtain ⟨s', hs', rfl⟩ := List.sublist_map_iff.mp hs
  obtain ⟨t', ht', rfl⟩ := List.sublist_map_iff.mp ht
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at le
  rw [List.head?_map, Option.map_eq_some_iff] at hd
  obtain ⟨y, hy, rfl⟩ := hd
  obtain ⟨p', rfl⟩ := lift (f := f) fun z hz => init y z (lo z hz)
  exact H.2 s' t' hs' ht' (le.imp fun _ _ h => mono.le_iff_le.mp h) y hy p' n
    (fun z hz => mono.lt_iff_lt.mp (lo _ (List.mem_map_of_mem hz))) mem

include mono init in
theorem long_move {A : List Λ → Set (List Λ × ℕ)} {α : Ordinal.{u}} : ∀ {xs : List Ω},
    Long (back f A) Set.univ α xs → Long A Set.univ α (xs.map f) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro xs h
  obtain ⟨a, b⟩ := long_iff.mp h
  refine long_iff.mpr ⟨homog_move mono init a, fun β hβ => ?_⟩
  obtain ⟨y, -, lt, hy⟩ := b β hβ
  refine ⟨f y, trivial, ?_, by simpa using ih β hβ hy⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact mono (lt x hx)

include mono init in
theorem cap_move (c : Ω) : cap (f c) ≤ cap c := by
  apply Cardinal.ord_le_ord.mpr
  apply Order.succ_le_succ
  let g : Set.Iio (f c) → Ω := fun p => (init c p.1 p.2).choose
  have hg : ∀ p, f (g p) = p.1 := fun p => (init c p.1 p.2).choose_spec
  have hl : ∀ p, g p < c := fun p => mono.lt_iff_lt.mp (by rw [hg]; exact p.2)
  refine Cardinal.mk_le_of_injective (f := Sum.map id fun p => (⟨g p, hl p⟩ : Set.Iio c))
    (Function.Injective.sumMap Function.injective_id fun p q e => ?_)
  have e' : g p = g q := congrArg Subtype.val e
  exact Subtype.ext (by rw [← hg p, ← hg q, e'])

include mono init in
/-- A chart with long extensions stays one in every longer order. -/
theorem chart_move {N : ℕ} (h : LongChart (Set.univ : Set Ω) N) :
    LongChart (Set.univ : Set Λ) N := by
  intro A
  obtain ⟨xs, len, -, lng⟩ := h (back f A)
  refine ⟨xs.map f, by simpa using len, fun _ _ => trivial, ?_⟩
  intro c hc α hα
  rw [List.getLast?_map, Option.map_eq_some_iff] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  exact long_move mono init (lng d hd α (hα.trans_le (cap_move mono init d)))

end Move

/-! ### The facts on a chart -/

section Facts
variable [WellFoundedLT Ω] {N : ℕ}

theorem chart_facts (h : LongChart (Set.univ : Set Ω) N) :
    ∃ xs : List Ω, xs.length = N ∧ xs.Pairwise (· < ·) ∧
      ∀ (s : List Ω) (l : ℕ), s.Sublist xs → 0 < l → l < s.length → SubtleOmega.Fact s l := by
  obtain ⟨xs, len, -, lng⟩ := h assign
  rcases eq_or_ne xs [] with rfl | ne
  · exact ⟨[], len, .nil, fun s l sub lp ll => by
      have : s = [] := List.sublist_nil.mp sub
      subst this
      simp at ll⟩
  set c := xs.getLast ne with hc
  have top : xs.getLast? = some c := List.getLast?_eq_some_getLast ne
  have c0 : (0 : Ordinal.{u}) < cap c :=
    (Cardinal.lt_ord (o := 0) (c := Order.succ (Cardinal.mk (ℕ ⊕ Set.Iio c)))).mpr (by simp)
  have pw := (lng c top 0 c0).homog.1
  refine ⟨xs, len, pw, fun s l sub lp ll => ?_⟩
  have neR : s ≠ [] := by rintro rfl; simp at ll
  have le : s.getLast neR ≤ c :=
    ImageInvariance.le_last pw top _ (sub.subset (List.getLast_mem neR))
  exact long_fact (List.getLast?_eq_some_getLast neR)
    (fun α hα => (lng c top α (hα.trans_le (cap_mono le))).sublist sub) lp ll

/-- In an order with no greatest point the facts come down to countable ordinals. -/
theorem full_at [NoMaxOrder Ω] {k : ℕ} (h : LongChart (Set.univ : Set Ω) (k+1)) :
    ∃ v : Fin (k+1) → Ordinal.{0}, RealizesFact (FullFactDemand k) v := by
  classical
  obtain ⟨xs, len, pw, facts⟩ := chart_facts h
  obtain ⟨B, AB, Bc, cl, nm⟩ := ImageInvariance.hull_closed (Λ := Ω) (A := {x | x ∈ xs})
    (List.finite_toSet xs).countable
  haveI := Bc.to_subtype
  haveI : Small.{0} B := Countable.toSmall B
  let e : B ≃o Shrink.{0} B := orderIsoShrink B
  haveI : WellFoundedLT (Shrink.{0} B) :=
    ⟨Subrelation.wf (fun {_ _} h => e.symm.lt_iff_lt.mpr h) (InvImage.wf e.symm wellFounded_lt)⟩
  have nmB : ∀ b : B, ∃ b' : B, b < b' := fun b => by
    obtain ⟨y, hy, lt⟩ := nm b.1 b.2 (exists_gt b.1)
    exact ⟨⟨y, hy⟩, lt⟩
  have nmC : ∀ b : Shrink.{0} B, ∃ b', b < b' := fun b => by
    obtain ⟨b', lt⟩ := nmB (e.symm b)
    exact ⟨e b', by simpa using e.lt_iff_lt.mpr lt⟩
  let b : Fin (k+1) → B := fun i => ⟨xs[i.1]'(by omega), AB (List.getElem_mem _)⟩
  have bm : StrictMono b := fun i j l =>
    List.pairwise_iff_getElem.mp pw i.1 j.1 (by omega) (by omega) l
  refine ⟨fun i => ImageCore.pos (e (b i)), fun i j l => ImageCore.pos_mono (e.lt_iff_lt.mpr (bm l)), ?_⟩
  intro r hr
  obtain ⟨hp, hpos, hlen⟩ := mem_fullFactDemand_iff.mp hr
  have sub : ((r.1.map b).map Subtype.val).Sublist xs := by
    have s := (sublist_range (f := xs.length) (w := r.1.map Fin.val)
      (List.pairwise_map.mpr (hp.imp fun h => h))
      (fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact i.2.trans_eq len.symm)).map (xs.getD · (b 0).1)
    rw [range_map_getD] at s
    convert s using 1
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, b]
    rw [List.getD_eq_getElem _ _ (by omega)]
  have f0 := facts _ r.2 sub hpos (by simpa using hlen)
  have f1 := (ImageInvariance.hull_fact cl (r.1.map b) r.2).mpr f0
  have f2 := (ImageInvariance.fact_initial e.strictMono (fun _ p _ => e.surjective p) nmB _ _).mp f1
  have f3 := (ImageInvariance.fact_initial ImageCore.pos_mono ImageCore.pos_init nmC _ _).mp f2
  rw [List.map_map, List.map_map] at f3
  exact f3

end Facts

/-! ### An order with a greatest point -/

/-- `Ω` followed by a copy of the natural numbers. -/
abbrev Tail (Ω : Type u) := Ω ⊕ₗ ULift.{u} ℕ

theorem chart_tail {N : ℕ} (h : LongChart (Set.univ : Set Ω) N) :
    LongChart (Set.univ : Set (Tail Ω)) N := by
  refine chart_move (f := fun a => Sum.inlₗ a) (fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h) ?_ h
  intro a p hp
  rcases p with p | p
  · exact ⟨p, rfl⟩
  · exact absurd hp (Sum.Lex.not_inr_lt_inl)

/-- **Finite charts with long extensions give displays of every finite size, in the largest image
system of the ordinals**; each size may use its own well-order, in any universe. -/
theorem full_of_longCharts (supply : ∀ N : ℕ, ∃ (Ω : Type u) (_ : LinearOrder Ω)
    (_ : WellFoundedLT Ω), LongChart (Set.univ : Set Ω) N) : Full := by
  intro k
  obtain ⟨Ω, o, w, H⟩ := supply (k+1)
  haveI : WellFoundedLT (Tail Ω) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  haveI : NoMaxOrder (Tail Ω) := ⟨fun p => by
    rcases p with p | p
    · exact ⟨Sum.inrₗ ⟨0⟩, Sum.Lex.inl_lt_inr _ _⟩
    · exact ⟨Sum.inrₗ ⟨p.down+1⟩, Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self p.down)⟩⟩
  exact full_at (chart_tail H)

/-- The hypothesis of A-R1360 implies that of `ranked_of_available`. -/
theorem available_of_longCharts (supply : ∀ N : ℕ, ∃ (Ω : Type u) (_ : LinearOrder Ω)
    (_ : WellFoundedLT Ω), LongChart (Set.univ : Set Ω) N) : Bare.Available :=
  Bare.available (full_of_longCharts supply).feasible

end LogicUnity.CrossRepo.DisplayLongChart

#print axioms LogicUnity.CrossRepo.DisplayLongChart.full_of_longCharts
#print axioms LogicUnity.CrossRepo.DisplayLongChart.available_of_longCharts
