import LogicUnity.CrossRepo.RoadCrossRootMainBenchCfxCeil
import LogicUnity.CrossRepo.RoadCrossRootMainBenchCfxNo

/-!
# Minimal copies

`min_partsB`: **for every property of m-tuples that the embeddings keep and reflect there is one finite set of patterns with places, for all worlds, such that the minimal tuples with the property are
exactly these parts of the least copies of the patterns**, and below each tuple with the property there is such a part. It says that a finite list exists, not that a program finds it.
For the second closure (`clF_min`): the closed sets with given facts have finitely many minimal ones, the same in all worlds; by `clF_no_least` one is not always enough.
-/

namespace LogicUnity.CrossRepo.MainBenchCfx
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainMeasBoth (pl pl_dl)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe u v

variable {α β : Ordinal.{u}} {m : ℕ}

theorem least_valB {D : mrb.{u}.Pat} {c : Fin (mrb.size D) → Iio α} (h : mrb.LeastCopy D α c) (i) : (c i : Ordinal.{u}) = pl (expo D.1) i.val := by
  obtain ⟨d, hd, e⟩ := mrb_least D α ⟨c, h.1⟩
  rw [← e]; exact congrArg Subtype.val (le_antisymm (h.2 d hd.1 i) (hd.2 c h.1 i))

/-- The hull of a tuple does not go above it. -/
theorem hull_topB (ρ : Fin m → Iio α) : ∃ (D : mrb.{u}.Pat) (c : Fin (mrb.size D) → Iio α) (s : Fin m → Fin (mrb.size D)), mrb.Copy D α c ∧ ρ = c ∘ s ∧ ∀ i, ∃ j, c i ≤ ρ j := by
  obtain ⟨S, hS, cS, FS, H⟩ := clB_hull (Set.range ρ) (Set.finite_range ρ)
  obtain ⟨n, x, hx, rfl⟩ := exists_tuple hS
  choose s hs using fun i => FS ⟨i, rfl⟩
  refine ⟨⟨diagB x, (diagB_copy hx cS).1⟩, x, s, (diagB_copy hx cS).2, funext fun i => (hs i).symm, fun i => ?_⟩
  refine H {z | ∃ j, z ≤ ρ j} ⟨?_, ?_⟩ (by rintro _ ⟨j, rfl⟩; exact ⟨j, le_rfl⟩) ⟨i, rfl⟩
  · rintro x - y ⟨j, hj⟩ - z hz
    exact ⟨j, hz.1.2.1.trans hj⟩
  · rintro y ⟨j, hj⟩ z f
    exact ⟨j, f.1.trans hj⟩

theorem inv_same {R : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop} (H : Inv EmbB R) (D : mrb.{u}.Pat) (s : Fin m → Fin (mrb.size D)) {c : Fin (mrb.size D) → Iio α}
    {d : Fin (mrb.size D) → Iio β} (hc : mrb.Copy D α c) (hd : mrb.Copy D β d) (h : R α (c ∘ s)) : R β (d ∘ s) := by
  obtain ⟨_, g, hg, K⟩ := from_leastB D.2 hc
  obtain ⟨_, g', hg', K'⟩ := from_leastB D.2 hd
  let ρ : Fin m → Iio (ω ^ (ω : Ordinal.{u})) := fun i => ⟨pl (expo D.1) (s i).val, pl_dl _ _⟩
  have h1 : R _ (g ∘ ρ) := (H.1 _ _ _ _ fun i => (K (s i)).symm).mp h
  have h2 : R _ (g' ∘ ρ) := (H.2 _ _ g' hg' ρ).mpr ((H.2 _ _ g hg ρ).mp h1)
  exact (H.1 _ _ _ _ fun i => K' (s i)).mp h2

/-- **The minimal tuples with a property that the embeddings keep and reflect.** There is one finite set L of patterns with places, for all worlds, such that these parts of all copies have the property,
the minimal tuples with the property are exactly these parts of the least copies, and below each tuple with the property there is such a part. -/
theorem min_partsB {R : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop} (H : Inv EmbB R) : ∃ L : Set (Σ D : mrb.{u}.Pat, Fin m → Fin (mrb.size D)), L.Finite ∧
    (∀ q ∈ L, ∀ (α : Ordinal.{u}) (c : Fin (mrb.size q.1) → Iio α), mrb.Copy q.1 α c → R α (c ∘ q.2)) ∧
    (∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Minimal (R α) ρ ↔ ∃ q ∈ L, ∃ c : Fin (mrb.size q.1) → Iio α, mrb.LeastCopy q.1 α c ∧ ρ = c ∘ q.2) ∧
    ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), R α ρ → ∃ q ∈ L, ∃ c : Fin (mrb.size q.1) → Iio α, mrb.LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
  have below {α : Ordinal.{u}} {ρ : Fin m → Iio α} (h : R α ρ) : ∃ (D : mrb.{u}.Pat) (c : Fin (mrb.size D) → Iio α) (s : Fin m → Fin (mrb.size D)), mrb.LeastCopy D α c ∧ R α (c ∘ s) ∧
      (∀ i, c (s i) ≤ ρ i) ∧ ∀ i, ∃ j, c i ≤ ρ j := by
    obtain ⟨D, d, s, hd, rfl, top⟩ := hull_topB ρ
    obtain ⟨c, hc, -⟩ := mrb_least D α ⟨d, hd⟩
    exact ⟨D, c, s, hc, inv_same H D s hd hc.1 h, fun i => hc.2 d hd _, fun i => (top i).imp fun j l => (hc.2 d hd i).trans l⟩
  let W : Ordinal.{u} := ω ^ (ω : Ordinal.{u})
  let A : Set (Fin m → Iio W) := {μ | Minimal (R W) μ}
  have fA : A.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain _)
  have T (μ : A) : ∃ q : Σ D : mrb.{u}.Pat, Fin m → Fin (mrb.size D), ∃ c : Fin (mrb.size q.1) → Iio W, mrb.LeastCopy q.1 W c ∧ μ.1 = c ∘ q.2 ∧ ∀ i, ∃ j, c i ≤ μ.1 j := by
    obtain ⟨D, c, s, h1, h2, h3, h4⟩ := below μ.2.1
    exact ⟨⟨D, s⟩, c, h1, le_antisymm (μ.2.2 h2 h3) h3, h4⟩
  choose f hf using T
  have := fA.to_subtype
  have one : ∀ q ∈ Set.range f, ∀ (α : Ordinal.{u}) (c : Fin (mrb.size q.1) → Iio α), mrb.Copy q.1 α c → R α (c ∘ q.2) := by
    rintro _ ⟨μ, rfl⟩ α c hc
    obtain ⟨d, h1, h2, -⟩ := hf μ
    exact inv_same H _ _ h1.1 hc (h2 ▸ μ.2.1)
  have three : ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), R α ρ → ∃ q ∈ Set.range f, ∃ c : Fin (mrb.size q.1) → Iio α, mrb.LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
    intro α ρ h
    obtain ⟨D, c, s, h1, h2, h3, -⟩ := below h
    let ν : Fin m → Iio W := fun i => ⟨c (s i), by rw [least_valB h1]; exact pl_dl _ _⟩
    obtain ⟨μ, l, hμ⟩ := exists_minimal_le_of_wellFoundedLT (R W) ν ((H.1 α W (c ∘ s) ν fun _ => rfl).mp h2)
    obtain ⟨d, k1, k2, k3⟩ := hf ⟨μ, hμ⟩
    have o : mrb.Occurs (f ⟨μ, hμ⟩).1 α := by
      refine (occursB_iff (f ⟨μ, hμ⟩).1.2).mpr fun i hi => ?_
      obtain ⟨j, lj⟩ := k3 ⟨i, hi⟩
      have := least_valB k1 ⟨i, hi⟩
      rw [← this]
      exact (Subtype.coe_le_coe.mpr (lj.trans (l j))).trans_lt (c (s j)).2
    obtain ⟨e, he, ve⟩ := mrb_least _ α o
    refine ⟨_, ⟨⟨μ, hμ⟩, rfl⟩, e, he, fun i => le_trans (Subtype.coe_le_coe.mp ?_) (h3 i)⟩
    have a : (μ i : Ordinal.{u}) = d ((f ⟨μ, hμ⟩).2 i) := congrArg (fun x : Fin m → Iio W => (x i : Ordinal.{u})) k2
    rw [ve, ← least_valB k1, ← a]
    exact Subtype.coe_le_coe.mpr (l i)
  refine ⟨Set.range f, Set.finite_range f, one, fun α ρ => ⟨fun h => ?_, ?_⟩, three⟩
  · obtain ⟨q, hq, c, hc, l⟩ := three α ρ h.1
    exact ⟨q, hq, c, hc, le_antisymm (h.2 (one q hq α c hc.1) l) l⟩
  · rintro ⟨q, hq, c, hc, rfl⟩
    refine ⟨one q hq α c hc.1, fun ρ' h' l i => ?_⟩
    obtain ⟨μ, rfl⟩ := hq
    obtain ⟨d, k1, k2, -⟩ := hf μ
    have a (i : Fin m) : (μ.1 i : Ordinal.{u}) = c ((f μ).2 i) := by
      rw [least_valB hc, ← least_valB k1]; exact congrArg (fun x : Fin m → Iio W => (x i : Ordinal.{u})) k2
    let ν : Fin m → Iio W := fun i => ⟨ρ' i, by have := (Subtype.coe_le_coe.mpr (l i)).trans_eq (a i).symm; exact this.trans_lt (μ.1 i).2⟩
    have := μ.2.2 ((H.1 α W ρ' ν fun _ => rfl).mp h') (fun i => Subtype.coe_le_coe.mp ((Subtype.coe_le_coe.mpr (l i)).trans_eq (a i).symm)) i
    exact Subtype.coe_le_coe.mp ((a i).symm.trans_le (Subtype.coe_le_coe.mpr this))

/-- The tuples c, in any world, that are closed under `Fixed` and have the same facts as x: order, comparison of distances, `Fixed`. -/
def TypW {α : Ordinal.{u}} (x : Fin m → Iio α) (β : Ordinal.{u}) (c : Fin m → Iio β) : Prop := StrictMono c ∧ ClF (Set.range c) ∧
  (∀ i j k l, i ≤ j → k ≤ l → (Easier (c i) (c j) (c k) (c l) ↔ Easier (x i) (x j) (x k) (x l))) ∧ ∀ i j, Fixed (c i) (c j) ↔ Fixed (x i) (x j)

theorem typW_inv {x : Fin m → Iio α} : Inv EmbB.{u} (TypW x) := by
  have A : Inv EmbB.{u} fun β (c : Fin m → Iio β) => ∀ p : {p : Fin m × Fin m // p.1 < p.2}, c p.1.1 < c p.1.2 := Inv.all fun p => (inv_lt _ _).of_scales
  have B : Inv EmbB.{u} fun β (c : Fin m → Iio β) => ∀ p : {p : Fin m × Fin m × Fin m × Fin m // (p.1 ≤ p.2.1 ∧ p.2.2.1 ≤ p.2.2.2) ∧ Easier (x p.1) (x p.2.1) (x p.2.2.1) (x p.2.2.2)},
      c p.1.1 ≤ c p.1.2.1 ∧ c p.1.2.2.1 ≤ c p.1.2.2.2 ∧ Easier (c p.1.1) (c p.1.2.1) (c p.1.2.2.1) (c p.1.2.2.2) := Inv.all fun p => (inv_easier _ _ _ _).of_scales
  have B' : Inv EmbB.{u} fun β (c : Fin m → Iio β) => ∀ p : {p : Fin m × Fin m × Fin m × Fin m // (p.1 ≤ p.2.1 ∧ p.2.2.1 ≤ p.2.2.2) ∧ ¬ Easier (x p.1) (x p.2.1) (x p.2.2.1) (x p.2.2.2)},
      ¬ (c p.1.1 ≤ c p.1.2.1 ∧ c p.1.2.2.1 ≤ c p.1.2.2.2 ∧ Easier (c p.1.1) (c p.1.2.1) (c p.1.2.2.1) (c p.1.2.2.2)) := Inv.all fun p => (inv_easier _ _ _ _).of_scales.not
  have C : Inv EmbB.{u} fun β (c : Fin m → Iio β) => ∀ p : {p : Fin m × Fin m // Fixed (x p.1) (x p.2)}, Fixed (c p.1.1) (c p.1.2) := Inv.all fun p => inv_fixed _ _
  have C' : Inv EmbB.{u} fun β (c : Fin m → Iio β) => ∀ p : {p : Fin m × Fin m // ¬ Fixed (x p.1) (x p.2)}, ¬ Fixed (c p.1.1) (c p.1.2) := Inv.all fun p => (inv_fixed _ _).not
  have T := A.and (inv_clF.and ((B.and B').and (C.and C')))
  convert T using 3 with β c
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have mo := h1.monotone
    exact ⟨fun p => h1 p.2, h2, ⟨fun p => ⟨mo p.2.1.1, mo p.2.1.2, (h3 _ _ _ _ p.2.1.1 p.2.1.2).mpr p.2.2⟩, fun p q => p.2.2 ((h3 _ _ _ _ p.2.1.1 p.2.1.2).mp q.2.2)⟩,
      fun p => (h4 _ _).mpr p.2, fun p q => p.2 ((h4 _ _).mp q)⟩
  · rintro ⟨h1, h2, ⟨h3, h3'⟩, h4, h4'⟩
    have h1 : StrictMono c := fun i j l => h1 ⟨(i, j), l⟩
    refine ⟨h1, h2, fun i j k l a b => ⟨fun h => ?_, fun h => (h3 ⟨(i, j, k, l), ⟨a, b⟩, h⟩).2.2⟩, fun i j => ⟨fun h => ?_, fun h => h4 ⟨(i, j), h⟩⟩⟩
    · by_contra q; exact h3' ⟨(i, j, k, l), ⟨a, b⟩, q⟩ ⟨h1.monotone a, h1.monotone b, h⟩
    · by_contra q; exact h4' ⟨(i, j), q⟩ h

/-- **For the second closure: finitely many minimal copies, for all worlds together.** They are parts of least copies of patterns of `mrb`. -/
theorem clF_min (x : Fin m → Iio α) : ∃ L : Set (Σ D : mrb.{u}.Pat, Fin m → Fin (mrb.size D)), L.Finite ∧
    (∀ (β : Ordinal.{u}) (c : Fin m → Iio β), Minimal (TypW x β) c ↔ ∃ q ∈ L, ∃ d : Fin (mrb.size q.1) → Iio β, mrb.LeastCopy q.1 β d ∧ c = d ∘ q.2) ∧
    ∀ (β : Ordinal.{u}) (c : Fin m → Iio β), TypW x β c → ∃ q ∈ L, ∃ d : Fin (mrb.size q.1) → Iio β, mrb.LeastCopy q.1 β d ∧ ∀ i, d (q.2 i) ≤ c i := by
  obtain ⟨L, h1, -, h3, h4⟩ := min_partsB (typW_inv (x := x))
  exact ⟨L, h1, h3, h4⟩

/-- **One is not always enough**: in each world α ≥ ω^3 there is a closed set of 15 points with no least copy. -/
theorem clF_not_one (h : ω ^ (3 : Ordinal.{u}) ≤ α) : ∃ x : Fin 15 → Iio α, TypW x α x ∧ ¬ ∃ c, TypW x α c ∧ ∀ d, TypW x α d → c ≤ d := by
  obtain ⟨x, h1, h2, h3⟩ := clF_no_least h
  refine ⟨x, ⟨h1, h2, fun _ _ _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, h3 (TypW x α) (fun c hc => ⟨hc.1.1, hc.1.2.1, hc.2, hc.1.2.2.2⟩) fun c hc => ⟨hc.1, hc.2.1, fun i j k l a b => ?_, hc.2.2.2⟩⟩
  have D := hc.2.2.1 i j k l a.le b.le
  rw [easier_iff (hc.1.monotone a.le) (hc.1.monotone b.le), easier_iff (h1.monotone a.le) (h1.monotone b.le)] at D
  have t {c : Fin 15 → Iio α} (hc : StrictMono c) : (c k : Ordinal.{u}) + (c j - c i) ≤ c l ↔ (c j : Ordinal.{u}) - c i ≤ c l - c k := by
    conv_lhs => rw [← Ordinal.add_sub_cancel_of_le (show (c k : Ordinal.{u}) ≤ c l from hc.monotone b.le)]
    exact add_le_add_iff_left _
  rw [mv_iff (hc.1 a), mv_iff (h1 a), hc.1.le_iff_le, h1.le_iff_le, t hc.1, t h1, D]

end LogicUnity.CrossRepo.MainBenchCfx
