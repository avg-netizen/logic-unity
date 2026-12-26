-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreGenInit; 78 of 115 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadChainsTwo
import LogicUnity.CrossRepo.RoadCoreGenRel

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Generated sets are initial segments of the core

`Good S H`: the relations on `H` are given by reflection in `H`, and `H` is generated from small parts: each finite part of `H` lies in a least set
`V ⊆ H` such that `H` has a map that keeps the order and fixes `V` into every reflecting set that contains `V`. If each least set lies in a good
set, then every good set is an initial segment of the core (`Good.init`), and the core is the union of good sets that contain chains
(`core_eq_union`), so its order type is the supremum of theirs (`type_union`).
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore

variable {S : Rows} {H H' H'' K : Set O} {V : Finset O} {r r' : O → O} {x y : O}

lemma exists_ini {g : O → O} (hg : ∀ x ∈ H, g x ∈ H') (gm : ∀ x ∈ H, ∀ y ∈ H, x < y → g x < g y) : ∃ r, Ini H H' r := by
  have e : ((· < ·) : H → H → Prop) ↪r ((· < ·) : H' → H' → Prop) :=
    RelEmbedding.ofMonotone (fun x => ⟨g x.1, hg x.1 x.2⟩) fun x y l => gm x.1 x.2 y.1 y.2 l
  obtain ⟨f⟩ := Ordinal.type_le_iff.1 (Ordinal.type_le_iff'.2 ⟨e⟩)
  let r : O → O := fun x => if h : x ∈ H then (f ⟨x, h⟩).1 else x
  have er : ∀ x (h : x ∈ H), r x = (f ⟨x, h⟩).1 := fun x h => dif_pos h
  refine ⟨r, fun x hx => by rw [er x hx]; exact (f _).2, fun x hx y hy l => ?_, fun x hx y hy l => ?_⟩
  · rw [er x hx, er y hy]
    exact f.map_rel_iff.2 (show (⟨x, hx⟩ : H) < ⟨y, hy⟩ from l)
  · rw [er x hx] at l
    obtain ⟨w, hw⟩ := f.mem_range_of_rel (show (⟨y, hy⟩ : H') < f ⟨x, hx⟩ from l)
    have : f w < f ⟨x, hx⟩ := by rw [hw]; exact l
    exact ⟨w.1, w.2, f.map_rel_iff.1 this, by rw [er w.1 w.2, hw]⟩

namespace Ini

lemma comp (i : Ini H H' r) (j : Ini H' H'' r') : Ini H H'' fun x => r' (r x) :=
  ⟨fun x hx => j.map _ (i.map x hx), fun x hx y hy l => j.mono _ (i.map x hx) _ (i.map y hy) (i.mono x hx y hy l), fun x hx y hy l => by
    obtain ⟨u, hu, l1, rfl⟩ := j.init _ (i.map x hx) y hy l
    obtain ⟨w, hw, l2, rfl⟩ := i.init x hx u hu l1
    exact ⟨w, hw, l2, rfl⟩⟩

lemma unique (i : Ini H H' r) (j : Ini H H' r') (hx : x ∈ H) : r x = r' x :=
  (i.least j.map j.mono x hx).antisymm (j.least i.map i.mono x hx)

/-- On a least set `r` goes nowhere down. -/
lemma le_of_minSet (hS : presents (· ≤ 2) true S) (i : Ini H H' r) (g : Gen S H) (g' : Gen S H') (hV : MinSet S 2 V) (VH : (V : Set O) ⊆ H) :
    ∀ x ∈ V, x ≤ r x :=
  RoadChainsTwo.le_cov hS le_rfl (by omega) hV ⟨fun x hx y hy => i.mono x (VH hx) y (VH hy), fun _ => i.zero g.toCl g'.toCl,
    fun x hx y hy z _ e => by rw [← i.add g.toCl g'.toCl (VH hx) y (VH hy), e], fun x hx => (i.ind g.toCl g'.toCl (VH hx)).2,
    fun x hx y hy k k1 k2 => (i.row hS g g' y (VH hy) x (VH hx) k k1 k2).1⟩

end Ini

/-- Reflecting, and generated from least sets. -/
structure Good (S : Rows) (H : Set O) : Prop where
  gen : Gen S H
  ext : ∀ F : Finset O, (F : Set O) ⊆ H → ∃ V, MinSet S 2 V ∧ F ⊆ V ∧ (V : Set O) ⊆ H ∧ ∀ H', Gen S H' → (V : Set O) ⊆ H' →
    ∃ g : O → O, (∀ x ∈ H, g x ∈ H') ∧ (∀ x ∈ H, ∀ y ∈ H, x < y → g x < g y) ∧ ∀ x ∈ V, g x = x

lemma Good.core (g : Good S H) (hx : x ∈ H) : Core S 2 x := by
  obtain ⟨V, hV, FV, -, -⟩ := g.ext {x} (by simpa using hx)
  exact ⟨V, hV, FV (by simp)⟩

/-- A least set that contains `x`, on which all isomorphisms onto initial segments are the identity. -/
lemma Good.fix (hS : presents (· ≤ 2) true S) (g : Good S H) (hx : x ∈ H) : ∃ V, MinSet S 2 V ∧ x ∈ V ∧
    ∀ H', Gen S H' → (V : Set O) ⊆ H' → ∃ r, Ini H H' r ∧ r x = x := by
  obtain ⟨V, hV, FV, VH, e⟩ := g.ext {x} (by simpa using hx)
  have xV : x ∈ V := FV (by simp)
  refine ⟨V, hV, xV, fun H' g' VH' => ?_⟩
  obtain ⟨f, f1, f2, f3⟩ := e H' g' VH'
  obtain ⟨r, i⟩ := exists_ini f1 f2
  exact ⟨r, i, ((i.least f1 f2 x hx).trans_eq (f3 x xV)).antisymm (i.le_of_minSet hS g.gen g' hV VH x xV)⟩

/-- **Good sets are initial segments of the core.** -/
theorem Good.init (hS : presents (· ≤ 2) true S) (ex : ∀ U, MinSet S 2 U → ∃ H, Good S H ∧ (U : Set O) ⊆ H) (g : Good S H) (hy : y ∈ H)
    (hx : Core S 2 x) (l : x < y) : x ∈ H := by
  obtain ⟨V, hV, yV, e⟩ := g.fix hS hy
  obtain ⟨V₁, hV₁, xV₁⟩ := hx
  obtain ⟨H', g', UH'⟩ := ex _ (minSet_union hV₁ hV)
  obtain ⟨r, i, ry⟩ := e H' g'.gen fun z hz => UH' (Finset.mem_union_right _ hz)
  have hx' : x ∈ H' := UH' (Finset.mem_union_left _ xV₁)
  obtain ⟨w, hw, -, rw'⟩ := i.init y hy x hx' (by rwa [ry])
  obtain ⟨V₂, hV₂, -, e₂⟩ := g.fix hS hw
  obtain ⟨V₃, hV₃, -, e₃⟩ := g'.fix hS hx'
  obtain ⟨H'', g'', UH''⟩ := ex _ (minSet_union hV₂ hV₃)
  obtain ⟨p, ip, pw⟩ := e₂ H'' g''.gen fun z hz => UH'' (Finset.mem_union_left _ hz)
  obtain ⟨q, iq, qx⟩ := e₃ H'' g''.gen fun z hz => UH'' (Finset.mem_union_right _ hz)
  have := ip.unique (i.comp iq) hw
  simp only [rw', qx, pw] at this
  exact this ▸ hw

/-- **The core is the union of good sets with longer and longer chains.** -/
theorem core_iff_union (hS : presents (· ≤ 2) true S) (ex : ∀ U, MinSet S 2 U → ∃ H, Good S H ∧ (U : Set O) ⊆ H) {C : ℕ → Set O}
    (hC : ∀ k, Good S (C k)) (ch : ∀ L, ∃ k g, PatMat.Add.Chain S 2 L g ∧ g (L - 1) ∈ C k) : Core S 2 x ↔ ∃ k, x ∈ C k := by
  refine ⟨fun hx => ?_, fun ⟨k, hk⟩ => (hC k).core hk⟩
  obtain ⟨L, hL⟩ := RoadChainsTwo.core_lt_chain hS le_rfl (by omega) hx
  obtain ⟨k, g, hg, m⟩ := ch L
  exact ⟨k, (hC k).init hS ex m hx (hL g hg)⟩

/-- The type of a union of initial segments. -/
theorem type_union {κ : Type} {C : κ → Set O} (hK : ∀ x, x ∈ K ↔ ∃ k, x ∈ C k) (ini : ∀ k, ∀ y ∈ C k, ∀ x ∈ K, x < y → x ∈ C k) :
    Ordinal.type (α := K) (· < ·) = ⨆ k, Ordinal.type (α := C k) (· < ·) := by
  have sub : ∀ k, ∀ x ∈ C k, x ∈ K := fun k x hx => (hK x).2 ⟨k, hx⟩
  refine le_antisymm (le_of_forall_lt fun a ha => ?_) (ciSup_le' fun k => ?_)
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Ordinal.typein_surj (α := K) (· < ·) ha
    obtain ⟨k, hk⟩ := (hK x).1 hx
    refine lt_of_lt_of_le ?_ (le_ciSup Ordinal.bddAbove_of_small k)
    refine lt_of_le_of_lt ?_ (Ordinal.typein_lt_type (α := C k) (· < ·) ⟨x, hk⟩)
    refine Ordinal.type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun z => ⟨⟨z.1.1, ini k x hk z.1.1 z.1.2 z.2⟩, z.2⟩) fun _ _ l => l⟩
  · exact Ordinal.type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun z => ⟨z.1, sub k z.1 z.2⟩) fun _ _ l => l⟩

end LogicUnity.CrossRepo.RoadCoreGen
