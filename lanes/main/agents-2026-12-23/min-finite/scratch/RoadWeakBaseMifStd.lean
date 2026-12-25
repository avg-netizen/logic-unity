import RoadWeakBaseMifList
import LogicUnity.CrossRepo.RoadWeakBaseClrOrd

/-!
# WEAK BASE: minimal copies and the order of the names, in the model ℕ

The model `standard` is ℕ with all sets. X is a linear order whose elements are coded by the numbers in D' (`Cod X c D' L`); so X is countable.

* `minD_true`: `MinD` is "minimal among the copies `CopN`", for the order at all places. `fin_true`: a pattern of relations on n > 0 places has finitely many minimal copies in the names over a countable well-order.
* `any_true`: "every nonempty set of copies of a pattern has a minimal element" holds along (D', L) iff X is a well-order, the known `minimal_nor`.
* `iso_true`: `Iso` is isomorphism of the coded orders. `cod_nor`: the names of the model are the names `Nor X`. `succ_nor`, `succ_type`: hence `ord_succ` gives N(X) ≅ N(∅) ×ₗ N(X without z) for the greatest element z, and its type is the one in `type_nor`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.MainMeasOt (Nor)
open LogicUnity.CrossRepo.MainMeasStr (CopN)
open LogicUnity.CrossRepo.MainMeasPat (Dat)
open LogicUnity.CrossRepo.MainBench (Ax)
open Ordinal

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {X : Type} [LinearOrder X] {c : X → ℕ} {D' L : Set ℕ} (C : Cod X c D' L)
include C
theorem Cod.inj : Function.Injective c := fun x y e => le_antisymm (not_lt.mp fun h => lt_irrefl x ((C.lt x x).mp (by have := (C.lt y x).mpr h; rwa [← e] at this))) (not_lt.mp fun h => lt_irrefl x ((C.lt x x).mp (by have := (C.lt x y).mpr h; rwa [← e] at this)))

theorem le_true {n s t : ℕ} {x y : Fin n → Nor X} (h : Tp c s x) (k : Tp c t y) : (∀ p, p < n → ¬ Lt (NmL (𝔐 := standard) L) (en s p) (en t p)) ↔ y ≤ x :=
  ⟨fun H i => not_lt.mp fun q => H i.1 i.2 ((C.order C.inj (h.2.2 i) (k.2.2 i)).1.mpr q), fun H p hp q => not_lt.mpr (H ⟨p, hp⟩) ((C.order C.inj (h.2.2 ⟨p, hp⟩) (k.2.2 ⟨p, hp⟩)).1.mp q)⟩
theorem eq_true' {n s t : ℕ} {x y : Fin n → Nor X} (h : Tp c s x) (k : Tp c t y) : s = t ↔ x = y := by
  constructor
  · rintro rfl; exact funext fun i => (C.order C.inj (h.2.2 i) (k.2.2 i)).2.mp rfl
  · rintro rfl
    exact seq_ext (𝔐 := standard) h.1 k.1 (h.2.1.trans k.2.1.symm) fun p hp => (C.order C.inj (h.2.2 ⟨p, h.2.1 ▸ hp⟩) (k.2.2 ⟨p, h.2.1 ▸ hp⟩)).2.mpr rfl

/-- **Minimal copies.** -/
theorem minD_true {D s : ℕ} {P : Dat} (e : Dp D P) {x : Fin P.1 → Nor X} (h : Tp c s x) : MinD (𝔐 := standard) D' L D s ↔ Minimal (CopN P) x := by
  have e1 : fst (𝔐 := standard) D = P.1 := e.1
  unfold MinD
  rw [e1]
  refine and_congr (copD_true C C.inj e h) ⟨fun H y hy le => ?_, fun H t ht le => ?_⟩
  · obtain ⟨t, ht⟩ := tp_ex c y
    exact ((eq_true' C ht h).mp (H t ((copD_true C C.inj e ht).mpr hy) ((le_true C h ht).mpr le))).ge
  · obtain ⟨y, hy⟩ := C.tup_ex C.inj (n := P.1) (e1 ▸ ht.1)
    have l := (le_true C h hy).mp le
    exact (eq_true' C hy h).mpr (le_antisymm l (H ((copD_true C C.inj e hy).mp ht) l))

/-- A pattern with a copy is a datum. -/
theorem dp_of {P : Dat} (n0 : 0 < P.1) {x : Fin P.1 → Nor X} (hx : CopN P x) : ∃ D, Dp D P := by
  obtain ⟨s, hs⟩ := tp_ex c x
  obtain ⟨D, -, h2, h3⟩ := dat_ex (𝔐 := standard) (relT_bd (td_lin C.lin).graph s) (n := P.1) n0
  exact ⟨D, h2, by rw [← hx.2, ← fs_true C C.inj hs]; exact (agree_fs.mp h3).symm⟩

/-- **Finitely many minimal copies.** -/
theorem fin_true [w : WellFoundedLT X] {P : Dat} (n0 : 0 < P.1) : {x : Fin P.1 → Nor X | Minimal (CopN P) x}.Finite := by
  rcases Set.eq_empty_or_nonempty {x : Fin P.1 → Nor X | Minimal (CopN P) x} with h | ⟨x, hx⟩
  · rw [h]; exact Set.finite_empty
  obtain ⟨D, e⟩ := dp_of C n0 hx.1
  have e1 : fst (𝔐 := standard) D = P.1 := e.1
  obtain ⟨b, B⟩ := bnd_ex (𝔐 := standard) (fst (𝔐 := standard) D)
  obtain ⟨l, -, -, hl⟩ := Mif.min_list (𝔐 := standard) C.lin ((wo_true C).mpr w).good (D := D) (by rw [e1]; exact n0) B
  choose κ hκ using tp_ex (n := P.1) c
  refine Set.Finite.of_injOn (f := κ) (t := (fun i => en l i) '' Set.Iio (ln l)) (fun y hy => ?_) (fun y _ z _ q => (eq_true' C (hκ y) (hκ z)).mp q) ((Set.finite_Iio _).image _)
  obtain ⟨i, hi, q⟩ := (hl (κ y)).mpr ((minD_true C e (hκ y)).mpr hy)
  exact ⟨i, hi, q⟩

/-- **Every nonempty set of copies has a minimal element, exactly along the well-orders.** -/
theorem any_true : (∀ D : ℕ, ∀ S : Set ℕ, (∃ s, s ∈ S) → (∀ s, s ∈ S → CopD (𝔐 := standard) D' L D s) →
    ∃ s, s ∈ S ∧ ∀ t, t ∈ S → (∀ p, p < f1 D → ¬ Lt (NmL (𝔐 := standard) L) (en s p) (en t p)) → t = s) ↔ WellFoundedLT X := by
  constructor
  · refine fun H => MainMeasStr.minimal_nor.mp fun P A T ⟨x0, h0⟩ sub => ?_
    obtain ⟨D, ⟨-, e⟩, -⟩ := dp_ax A
    obtain ⟨s0, k0⟩ := tp_ex c x0
    obtain ⟨s, ⟨x, hx, hs⟩, m⟩ := H D {s | ∃ x, x ∈ T ∧ Tp c s x} ⟨s0, x0, h0, k0⟩ (by rintro s ⟨x, hx, hs⟩; exact (copD_true C C.inj e hs).mpr (sub x hx))
    refine ⟨x, hx, fun y hy le => ?_⟩
    obtain ⟨t, ht⟩ := tp_ex c y
    exact ((eq_true' C ht hs).mp (m t ⟨y, hy, ht⟩ (by rw [e.1]; exact (le_true C hs ht).mpr le))).ge
  · intro w D S ne sub
    exact any_of_ca (𝔐 := standard) (fun _ _ => Set.mem_univ _) D' L ((wo_true C).mpr w) D S (Set.mem_univ _) ne sub

/-- **The names of the model are the names over X.** -/
theorem cod_nor : ∃ κ : Nor X → ℕ, Cod (Nor X) κ (NmD (𝔐 := standard) D' L) (NmL (𝔐 := standard) L) := by
  choose κ hκ using nc_ex c
  refine ⟨κ, fun n => (C.dom_iff C.inj n).trans ⟨fun ⟨M, h⟩ => ⟨M, (C.order C.inj (hκ M) h).2.mpr rfl⟩, fun ⟨M, h⟩ => ⟨M, h ▸ hκ M⟩⟩, fun M N => (C.order C.inj (hκ M) (hκ N)).1⟩

/-- **Isomorphism.** -/
theorem iso_true {Y : Type} [LinearOrder Y] {d : Y → ℕ} {E M : Set ℕ} (C' : Cod Y d E M) : (∃ F, Iso (𝔐 := standard) D' L E M F) ↔ Nonempty (X ≃o Y) := by
  constructor
  · rintro ⟨F, f, h1, h2, h3⟩
    choose φ hφ using fun x : X => (C'.dom _).mp (h1 (c x) ((C.dom _).mpr ⟨x, rfl⟩))
    have mono : StrictMono φ := fun x y l => (C'.lt _ _).mp (by rw [hφ, hφ]; exact (h3 _ ((C.dom _).mpr ⟨x, rfl⟩) _ ((C.dom _).mpr ⟨y, rfl⟩)).mp ((C.lt _ _).mpr l))
    refine ⟨mono.orderIsoOfSurjective _ fun y => ?_⟩
    obtain ⟨n, hn, e⟩ := h2 (d y) ((C'.dom _).mpr ⟨y, rfl⟩)
    obtain ⟨x, rfl⟩ := (C.dom n).mp hn
    exact ⟨x, C'.inj ((hφ x).trans e)⟩
  · rintro ⟨φ⟩
    classical
    let h (n : ℕ) : ℕ := if q : ∃ x, c x = n then d (φ q.choose) else 0
    have hh (x : X) : h (c x) = d (φ x) := by
      have q : ∃ x', c x' = c x := ⟨x, rfl⟩
      simp only [h, dif_pos q, C.inj q.choose_spec]
    have f : IsFun (𝔐 := standard) {p | snd (𝔐 := standard) p = h (fst (𝔐 := standard) p)} := by
      refine ⟨Set.mem_univ _, fun x => ⟨h x, ?_⟩, fun x y z a b => ?_⟩
      · rw [Set.mem_setOf_eq, snd_pair, fst_pair]
      · rw [Set.mem_setOf_eq, snd_pair, fst_pair] at a b; exact a.trans b.symm
    have v (x : X) : f.val (c x) = d (φ x) := f.val_eq.mpr (by rw [Set.mem_setOf_eq, snd_pair, fst_pair, hh])
    refine ⟨_, f, fun n hn => ?_, fun n hn => ?_, fun n hn m hm => ?_⟩
    · obtain ⟨x, rfl⟩ := (C.dom n).mp hn; rw [v]; exact (C'.dom _).mpr ⟨_, rfl⟩
    · obtain ⟨y, rfl⟩ := (C'.dom n).mp hn; exact ⟨c (φ.symm y), (C.dom _).mpr ⟨_, rfl⟩, by rw [v, φ.apply_symm_apply]⟩
    · obtain ⟨x, rfl⟩ := (C.dom n).mp hn; obtain ⟨y, rfl⟩ := (C.dom m).mp hm
      rw [v, v]; exact (C.lt x y).trans (φ.lt_iff_lt.symm.trans (C'.lt _ _).symm)

/-- The lexicographic product. -/
theorem cod_prod {Y : Type} [LinearOrder Y] {d : Y → ℕ} {E M : Set ℕ} (C' : Cod Y d E M) :
    Cod (X ×ₗ Y) (fun p => RCA0.pair (𝔐 := standard) (c (ofLex p).1) (d (ofLex p).2)) (PrD (𝔐 := standard) D' E) (PrL (𝔐 := standard) L M) := by
  refine ⟨fun n => ⟨?_, ?_⟩, fun p q => ?_⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨x, hx⟩ := (C.dom _).mp h2; obtain ⟨y, hy⟩ := (C'.dom _).mp h3
    exact ⟨toLex (x, y), by rw [h1, ← hx, ← hy]; rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact (C.dom _).mpr ⟨_, rfl⟩, by rw [snd_pair]; exact (C'.dom _).mpr ⟨_, rfl⟩⟩
  · rw [Prod.Lex.lt_iff]
    refine (mem_relSet (𝔐 := standard)).trans ?_
    rw [fst_pair, fst_pair, snd_pair, snd_pair]
    exact or_congr (C.lt _ _) (and_congr C.inj.eq_iff (C'.lt _ _))
theorem cod_none : Cod (Fin 0) (fun i => i.elim0) (∅ : Set ℕ) L := ⟨fun _ => ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩, fun i => i.elim0⟩
theorem cod_ne (z : X) : Cod {x : X // x ≠ z} (fun x => c x.1) {a : ℕ | a ∈ D' ∧ ¬ a = c z} L := by
  refine ⟨fun n => ⟨?_, ?_⟩, fun x y => C.lt _ _⟩
  · rintro ⟨h, ne⟩; obtain ⟨x, rfl⟩ := (C.dom _).mp h; exact ⟨⟨x, fun e => ne (e ▸ rfl)⟩, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨(C.dom _).mpr ⟨_, rfl⟩, fun e => x.2 (C.inj e)⟩

/-- **`ord_succ` on ℕ**: N(X) ≅ N(∅) ×ₗ N(X without its greatest element z). -/
theorem succ_nor {z : X} (top : ∀ x, x ≤ z) : Nonempty (Nor X ≃o (Nor (Fin 0) ×ₗ Nor {x : X // x ≠ z})) := by
  obtain ⟨κ, K⟩ := cod_nor C
  obtain ⟨κ₀, K₀⟩ := cod_nor (cod_none C)
  obtain ⟨κ₁, K₁⟩ := cod_nor (cod_ne C z)
  exact (iso_true K (cod_prod K₀ K₁)).mp (ord_succ (𝔐 := standard) C.lin ((C.dom _).mpr ⟨z, rfl⟩) fun n hn h => by
    obtain ⟨x, rfl⟩ := (C.dom n).mp hn; exact not_lt.mpr (top x) ((C.lt _ _).mp h))

/-- The types: N(X) is N(X without z)·N(∅), as `type_nor` says. -/
theorem succ_type [WellFoundedLT X] {z : X} (top : ∀ x, x ≤ z) : typeLT (Nor X) = (typeLT (Nor {x : X // x ≠ z})) * ω ^ ω ^ (ω : Ordinal.{0}) := by
  obtain ⟨φ⟩ := succ_nor C top
  rw [← MainMeasOt.type_nor_zero (Fin 0), ← type_prod_lex]
  exact φ.toRelIsoLT.ordinalType_congr
end

end LogicUnity.CrossRepo.WeakBase.Std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.fin_true
#print axioms LogicUnity.CrossRepo.WeakBase.Std.any_true
#print axioms LogicUnity.CrossRepo.WeakBase.Std.succ_type
