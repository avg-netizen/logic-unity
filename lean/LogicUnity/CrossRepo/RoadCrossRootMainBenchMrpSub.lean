import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpLevel

/-!
# What restriction to finite sets of points and maps preserves

* `moves_pattern`: **a pattern decides which finite partial maps between its places belong to a mover**, the same for all copies in all worlds. `emb_moves`: the embeddings keep and reflect this.
* `Obs G N`: the diagrams with finitely many points, partial maps that belong to movers (G) and partial maps that do not (N). `min_parts`: **for every such diagram there is one finite set
  of patterns with places, for all worlds, such that the minimal copies of the diagram are exactly these parts of the least copies of these patterns**, and below each copy there is such a part.
* `facts_two`: two points have the same facts about movers, whatever their distance; `hull_large`: but the closed sets around two points have no bound on their size, already along ω. So no
  finite set of patterns covers all copies of a diagram, and the closed set around a copy depends on the copy.
* `mrp_types_closed`, `mrp_lies`, `mrp_common` hold; `mrp_not_types`, `mrp_not_omit`: leaving out points does not give a pattern.
* `weak_orders`: **the patterns are the weak orders of the steps**: each list of numbers gives the order of the steps of a pattern, and this order determines the copies.
* `along_om`, `above_om`: along ω all steps are equal; there is a pattern with three points that occurs in every α ≥ ω + 2 and not along ω.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)
open LogicUnity.CrossRepo.MainMeasBoth (pl pl_dl plc_succ)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe u v w

section
variable {α β : Ordinal.{u}}

/-! ### Movers read from the pattern -/

/-- **The pattern decides which partial maps between its places belong to a mover.** -/
theorem moves_pattern {κ : Type v} [Finite κ] {D : Dat} {c : Fin D.1 → Iio α} (hc : Copy D c) (s t : κ → Fin D.1) :
    (∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ ∀ k, σ (c (s k)) = c (t k)) ↔
      ∀ k k', s k ≤ s k' → s k ≤ t k ∧ t k ≤ t k' ∧ ((s k).val, (s k').val, (t k).val, (t k').val) ∈ D.2.1 := by
  rw [move_iff (fun k => c (s k)) fun k => (c (t k) : Ordinal.{u})]
  constructor
  · intro H k k' l
    have a := hc.1.monotone l
    have b := (H k).2 k' a
    have b' : c (t k) ≤ c (t k') := Subtype.coe_le_coe.mp (le_self_add.trans b)
    refine ⟨hc.1.le_iff_le.mp (Subtype.coe_le_coe.mp (H k).1), hc.1.le_iff_le.mp b', (hc.2.1 _ _ _ _ l (hc.1.le_iff_le.mp b')).mpr ((easier_iff a b').mpr ?_)⟩
    rwa [← Ordinal.add_sub_cancel_of_le (Subtype.coe_le_coe.mpr b'), add_le_add_iff_left] at b
  · intro H k
    refine ⟨Subtype.coe_le_coe.mpr (hc.1.monotone (H k k le_rfl).1), fun k' l => ?_⟩
    obtain ⟨-, h2, h3⟩ := H k k' (hc.1.le_iff_le.mp l)
    have := (easier_iff l (hc.1.monotone h2)).mp ((hc.2.1 _ _ _ _ (hc.1.le_iff_le.mp l) h2).mp h3)
    exact (add_le_add_right this _).trans (Ordinal.add_sub_cancel_of_le (Subtype.coe_le_coe.mpr (hc.1.monotone h2))).le

/-- **The embeddings keep and reflect which finite partial maps belong to a mover.** -/
theorem emb_moves {g : Iio α → Iio β} (hg : Scales g) {κ : Type v} [Finite κ] (x y : κ → Iio α) :
    (∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ ∀ k, σ (x k) = y k) ↔ ∃ σ : Iio β → Ordinal.{u}, Mover σ ∧ ∀ k, σ (g (x k)) = g (y k) := by
  obtain ⟨D, c, G, hc, sub⟩ := exists_copy ((Set.finite_range x).union (Set.finite_range y))
  choose s hs using fun k => sub (Or.inl ⟨k, rfl⟩)
  choose t ht using fun k => sub (Or.inr ⟨k, rfl⟩)
  have a := moves_pattern hc s t
  have b := moves_pattern (scales_copy hg G hc) s t
  simp only [Function.comp, hs, ht] at a b
  exact a.trans b.symm

/-- Copies of one pattern are copies of the same patterns, also after a choice of places. -/
theorem copy_same {D D' : Dat} {c : Fin D.1 → Iio α} {y : Fin D.1 → Iio β} (hc : Copy D c) (hy : Copy D y) (s : Fin D'.1 → Fin D.1) (h : Copy D' (c ∘ s)) : Copy D' (y ∘ s) := by
  have hs : StrictMono s := fun i j l => hc.1.lt_iff_lt.mp (h.1 l)
  refine ⟨hy.1.comp hs, fun i j k l a b => ?_, fun i j a => ?_⟩
  · exact (h.2.1 i j k l a b).trans ((hc.2.1 _ _ _ _ (hs.monotone a) (hs.monotone b)).symm.trans (hy.2.1 _ _ _ _ (hs.monotone a) (hs.monotone b)))
  · exact (h.2.2 i j a).trans ((hc.2.2 _ _ (hs a)).symm.trans (hy.2.2 _ _ (hs a)))

/-! ### Diagrams of points and maps -/

variable {ι : Type v} {ι' : Type w} {m : ℕ}

/-- The partial map R between the points belongs to a mover. -/
def Has (R : Fin m → Fin m → Prop) (ρ : Fin m → Iio α) : Prop := ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ ∀ i j, R i j → σ (ρ i) = ρ j

/-- **Copies of a diagram**: increasing tuples for which the partial maps in G belong to movers and those in N do not. -/
def Obs (G : ι → Fin m → Fin m → Prop) (N : ι' → Fin m → Fin m → Prop) (ρ : Fin m → Iio α) : Prop := StrictMono ρ ∧ (∀ a, Has (G a) ρ) ∧ ∀ b, ¬ Has (N b) ρ

/-- In terms of the values. -/
theorem has_iff (R : Fin m → Fin m → Prop) (ρ : Fin m → Iio α) : Has R ρ ↔
    ∀ i j, R i j → (ρ i : Ordinal.{u}) ≤ ρ j ∧ ∀ i' j', R i' j' → (ρ i : Ordinal.{u}) ≤ ρ i' → (ρ j : Ordinal.{u}) + (ρ i' - ρ i) ≤ ρ j' := by
  have := move_iff (κ := {p : Fin m × Fin m // R p.1 p.2}) (fun k => ρ k.1.1) fun k => (ρ k.1.2 : Ordinal.{u})
  constructor
  · rintro ⟨σ, hσ, H⟩ i j r
    obtain ⟨h1, h2⟩ := this.mp ⟨σ, hσ, fun k => H _ _ k.2⟩ ⟨(i, j), r⟩
    exact ⟨h1, fun i' j' r' l => h2 ⟨(i', j'), r'⟩ l⟩
  · intro H
    obtain ⟨σ, hσ, K⟩ := this.mpr fun k => ⟨(H _ _ k.2).1, fun k' l => (H _ _ k.2).2 _ _ k'.2 l⟩
    exact ⟨σ, hσ, fun i j r => K ⟨(i, j), r⟩⟩

/-- The world does not matter. -/
theorem obs_world (G : ι → Fin m → Fin m → Prop) (N : ι' → Fin m → Fin m → Prop) {ρ : Fin m → Iio α} {ρ' : Fin m → Iio β} (e : ∀ i, (ρ i : Ordinal.{u}) = ρ' i) :
    Obs G N ρ → Obs G N ρ' := by
  rintro ⟨h1, h2, h3⟩
  have t (R : Fin m → Fin m → Prop) : Has R ρ ↔ Has R ρ' := by simp only [has_iff, e]
  exact ⟨fun i j l => Subtype.coe_lt_coe.mp (by rw [← e, ← e]; exact h1 l), fun a => (t _).mp (h2 a), fun b h => h3 b ((t _).mpr h)⟩

/-- The pattern decides which of its parts are copies of the diagram. -/
theorem obs_copy (G : ι → Fin m → Fin m → Prop) (N : ι' → Fin m → Fin m → Prop) {D : Dat} {c : Fin D.1 → Iio α} {y : Fin D.1 → Iio β} (hc : Copy D c) (hy : Copy D y)
    (s : Fin m → Fin D.1) : Obs G N (c ∘ s) → Obs G N (y ∘ s) := by
  rintro ⟨h1, h2, h3⟩
  have t (R : Fin m → Fin m → Prop) : Has R (c ∘ s) ↔ Has R (y ∘ s) := by
    have a := moves_pattern (κ := {p : Fin m × Fin m // R p.1 p.2}) hc (fun k => s k.1.1) fun k => s k.1.2
    have b := moves_pattern (κ := {p : Fin m × Fin m // R p.1 p.2}) hy (fun k => s k.1.1) fun k => s k.1.2
    simp only [Subtype.forall, Prod.forall] at a b
    exact a.trans b.symm
  exact ⟨fun i j l => hy.1 (hc.1.lt_iff_lt.mp (h1 l)), fun a => (t _).mp (h2 a), fun b h => h3 b ((t _).mpr h)⟩

/-- The closed set around a tuple does not go above the tuple. -/
theorem hull_copy (ρ : Fin m → Iio α) : ∃ (D : mrp.{u}.Pat) (c : Fin (mrp.size D) → Iio α) (s : Fin m → Fin (mrp.size D)), mrp.Copy D α c ∧ ρ = c ∘ s ∧ ∀ i, ∃ j, c i ≤ ρ j := by
  obtain ⟨S, hS, cS, FS, H⟩ := exists_hull (Set.range ρ) (Set.finite_range ρ)
  obtain ⟨n, x, hx, rfl⟩ := exists_tuple hS
  choose s hs using fun i => FS ⟨i, rfl⟩
  refine ⟨⟨diag x, (diag_copy hx cS).1⟩, x, s, (diag_copy hx cS).2, funext fun i => (hs i).symm, fun i => ?_⟩
  refine H {z | ∃ j, z ≤ ρ j} ?_ (by rintro _ ⟨j, rfl⟩; exact ⟨j, le_rfl⟩) ⟨i, rfl⟩
  rintro x - y ⟨j, hj⟩ - z hz
  exact ⟨j, hz.1.2.1.trans hj⟩

theorem least_val {D : mrp.{u}.Pat} {c : Fin (mrp.size D) → Iio α} (h : mrp.LeastCopy D α c) (i) : (c i : Ordinal.{u}) = pl (rankOf D.1) i.val := by
  obtain ⟨d, hd, e⟩ := mrp_least D α ⟨c, h.1⟩
  rw [← e]; exact congrArg Subtype.val (le_antisymm (h.2 d hd.1 i) (hd.2 c h.1 i))

/-- Below a copy of a diagram there is a part of a least copy of a pattern. -/
theorem part_below (G : ι → Fin m → Fin m → Prop) (N : ι' → Fin m → Fin m → Prop) {ρ : Fin m → Iio α} (h : Obs G N ρ) :
    ∃ (D : mrp.{u}.Pat) (c : Fin (mrp.size D) → Iio α) (s : Fin m → Fin (mrp.size D)), mrp.LeastCopy D α c ∧ Obs G N (c ∘ s) ∧ (∀ i, c (s i) ≤ ρ i) ∧ ∀ i, ∃ j, c i ≤ ρ j := by
  obtain ⟨D, d, s, hd, rfl, top⟩ := hull_copy ρ
  obtain ⟨c, hc, -⟩ := mrp_least D α ⟨d, hd⟩
  exact ⟨D, c, s, hc, obs_copy G N hd hc.1 s h, fun i => hc.2 d hd _, fun i => (top i).imp fun j l => (hc.2 d hd i).trans l⟩

/-- **The minimal copies of a diagram of points and maps.** There is one finite set L of patterns with places, for all worlds, such that these parts of all copies are copies of the diagram,
the minimal copies are exactly these parts of the least copies, and below each copy there is such a part. -/
theorem min_parts (G : ι → Fin m → Fin m → Prop) (N : ι' → Fin m → Fin m → Prop) : ∃ L : Set (Σ D : mrp.{u}.Pat, Fin m → Fin (mrp.size D)), L.Finite ∧
    (∀ q ∈ L, ∀ (α : Ordinal.{u}) (c : Fin (mrp.size q.1) → Iio α), mrp.Copy q.1 α c → Obs G N (c ∘ q.2)) ∧
    (∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Minimal (Obs G N) ρ ↔ ∃ q ∈ L, ∃ c : Fin (mrp.size q.1) → Iio α, mrp.LeastCopy q.1 α c ∧ ρ = c ∘ q.2) ∧
    ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Obs G N ρ → ∃ q ∈ L, ∃ c : Fin (mrp.size q.1) → Iio α, mrp.LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
  let W : Ordinal.{u} := ω ^ (ω : Ordinal.{u})
  let A : Set (Fin m → Iio W) := {μ | Minimal (Obs G N) μ}
  have fA : A.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain _)
  have T (μ : A) : ∃ q : Σ D : mrp.{u}.Pat, Fin m → Fin (mrp.size D), ∃ c : Fin (mrp.size q.1) → Iio W, mrp.LeastCopy q.1 W c ∧ μ.1 = c ∘ q.2 ∧ ∀ i, ∃ j, c i ≤ μ.1 j := by
    obtain ⟨D, c, s, h1, h2, h3, h4⟩ := part_below G N μ.2.1
    exact ⟨⟨D, s⟩, c, h1, le_antisymm (μ.2.2 h2 h3) h3, h4⟩
  choose f hf using T
  have := fA.to_subtype
  have one : ∀ q ∈ Set.range f, ∀ (α : Ordinal.{u}) (c : Fin (mrp.size q.1) → Iio α), mrp.Copy q.1 α c → Obs G N (c ∘ q.2) := by
    rintro _ ⟨μ, rfl⟩ α c hc
    obtain ⟨d, h1, h2, -⟩ := hf μ
    exact obs_copy G N h1.1 hc _ (h2 ▸ μ.2.1)
  have three : ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Obs G N ρ → ∃ q ∈ Set.range f, ∃ c : Fin (mrp.size q.1) → Iio α, mrp.LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
    intro α ρ h
    obtain ⟨D, c, s, h1, h2, h3, -⟩ := part_below G N h
    let ν : Fin m → Iio W := fun i => ⟨c (s i), by rw [least_val h1]; exact pl_dl _ _⟩
    obtain ⟨μ, l, hμ⟩ := exists_minimal_le_of_wellFoundedLT (Obs G N) ν (obs_world G N (ρ := c ∘ s) (ρ' := ν) (fun _ => rfl) h2)
    obtain ⟨d, k1, k2, k3⟩ := hf ⟨μ, hμ⟩
    have o : mrp.Occurs (f ⟨μ, hμ⟩).1 α := by
      refine (occurs_iff (f ⟨μ, hμ⟩).1.2 (rankOf_spec (f ⟨μ, hμ⟩).1.2)).mpr fun i hi => ?_
      obtain ⟨j, lj⟩ := k3 ⟨i, hi⟩
      have := least_val k1 ⟨i, hi⟩
      rw [← this]
      exact (Subtype.coe_le_coe.mpr (lj.trans (l j))).trans_lt (c (s j)).2
    obtain ⟨e, he, ve⟩ := mrp_least _ α o
    refine ⟨_, ⟨⟨μ, hμ⟩, rfl⟩, e, he, fun i => le_trans (Subtype.coe_le_coe.mp ?_) (h3 i)⟩
    have a : (μ i : Ordinal.{u}) = d ((f ⟨μ, hμ⟩).2 i) := congrArg (fun x : Fin m → Iio W => (x i : Ordinal.{u})) k2
    rw [ve, ← least_val k1, ← a]
    exact Subtype.coe_le_coe.mpr (l i)
  refine ⟨Set.range f, Set.finite_range f, one, fun α ρ => ⟨fun h => ?_, ?_⟩, three⟩
  · obtain ⟨q, hq, c, hc, l⟩ := three α ρ h.1
    exact ⟨q, hq, c, hc, le_antisymm (h.2 (one q hq α c hc.1) l) l⟩
  · rintro ⟨q, hq, c, hc, rfl⟩
    refine ⟨one q hq α c hc.1, fun ρ' h' l i => ?_⟩
    obtain ⟨μ, rfl⟩ := hq
    obtain ⟨d, k1, k2, -⟩ := hf μ
    have a (i : Fin m) : (μ.1 i : Ordinal.{u}) = c ((f μ).2 i) := by
      rw [least_val hc, ← least_val k1]; exact congrArg (fun x : Fin m → Iio W => (x i : Ordinal.{u})) k2
    let ν : Fin m → Iio W := fun i => ⟨ρ' i, by have := (Subtype.coe_le_coe.mpr (l i)).trans_eq (a i).symm; exact this.trans_lt (μ.1 i).2⟩
    have := μ.2.2 (obs_world G N (ρ := ρ') (ρ' := ν) (fun _ => rfl) h') (fun i => Subtype.coe_le_coe.mp ((Subtype.coe_le_coe.mpr (l i)).trans_eq (a i).symm)) i
    exact Subtype.coe_le_coe.mp ((a i).symm.trans_le (Subtype.coe_le_coe.mpr this))

/-! ### Two points -/

/-- **Two points have the same facts about movers, whatever their distance.** -/
theorem facts_two (R : Fin 2 → Fin 2 → Prop) {ρ : Fin 2 → Iio α} {ρ' : Fin 2 → Iio β} (h : StrictMono ρ) (h' : StrictMono ρ') : Has R ρ ↔ Has R ρ' := by
  have key {α : Ordinal.{u}} {ρ : Fin 2 → Iio α} (h : StrictMono ρ) : Has R ρ ↔ ∀ i j, R i j → i ≤ j ∧ ∀ i' j', R i' j' → (i = i' → j ≤ j') ∧ (i < i' → j < j') := by
    rw [has_iff]
    refine forall₃_congr fun i j _ => and_congr h.le_iff_le (forall₃_congr fun i' j' _ => ?_)
    constructor
    · refine fun H => ⟨?_, fun l => ?_⟩
      · rintro rfl
        have := H le_rfl
        rw [Ordinal.sub_self, add_zero] at this
        exact h.le_iff_le.mp (Subtype.coe_le_coe.mp this)
      · have p : 0 < (ρ i' : Ordinal.{u}) - ρ i := pos_iff_ne_zero.mpr (sub_pos' (h l))
        exact h.lt_iff_lt.mp (Subtype.coe_lt_coe.mp ((lt_add_of_pos_right _ p).trans_le (H (h l).le)))
    · rintro ⟨H1, H2⟩ l
      rcases (h.le_iff_le.mp (Subtype.coe_le_coe.mp l)).eq_or_lt with rfl | l
      · rw [Ordinal.sub_self, add_zero]; exact h.monotone (H1 rfl)
      · have k := H2 l
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by omega
        obtain ⟨rfl, rfl⟩ : j = 0 ∧ j' = 1 := by omega
        exact (Ordinal.add_sub_cancel_of_le (h l).le).le
  exact (key h).trans (key h').symm

/-- A closed set with x and x + n has all points between. -/
theorem nat_full {S : Set (Iio α)} (cS : Cl S) {x y : Iio α} (hx : x ∈ S) (hy : y ∈ S) {n : ℕ} (e : (y : Ordinal.{u}) = x + n) : ∀ j ≤ n, ∃ z ∈ S, (z : Ordinal.{u}) = x + j := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨x, hx, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨z, hz, ez⟩ := ih (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = j + (k + 1) := ⟨n - j - 1, by omega⟩
    have ey : (y : Ordinal.{u}) = z + ((k + 1 : ℕ) : Ordinal.{u}) := by rw [e, ez, add_assoc, ← Nat.cast_add]
    have l : z < y := Subtype.coe_lt_coe.mp (by rw [ey]; exact lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos k))
    refine ⟨_, cl_iff.mp cS z hz y hy l, ?_⟩
    change stp z y = _
    have lg : log ω (((k + 1 : ℕ) : Ordinal.{u})) = 0 := log_eq_zero (natCast_lt_omega0 _)
    rw [stp, ey, Ordinal.add_sub_cancel, lg, opow_zero, ez, add_assoc, Nat.cast_add, Nat.cast_one]

/-- The pair 0, k. -/
def pair (h : ω ≤ α) (k : ℕ) (i : Fin 2) : Iio α := ⟨((i.val * k : ℕ) : Ordinal.{u}), (natCast_lt_omega0 _).trans_le h⟩

theorem pair_strict (h : ω ≤ α) {k : ℕ} (hk : 0 < k) : StrictMono (pair h k) := fun _ _ l => Subtype.coe_lt_coe.mp (Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_right l hk))

/-- **The closed sets around two points have no bound on their size**, along every infinite α. -/
theorem hull_large (h : ω ≤ α) (k : ℕ) {D : Dat} (G : Good D) {c : Fin D.1 → Iio α} (hc : Copy D c) (sub : Set.range (pair h k) ⊆ Set.range c) : k < D.1 := by
  have full := nat_full (copy_cl G hc) (sub ⟨0, rfl⟩) (sub ⟨1, rfl⟩) (n := k) (by simp [pair])
  have ex (j : Fin (k+1)) : ∃ i, (c i : Ordinal.{u}) = (j.val : ℕ) := by
    obtain ⟨_, ⟨i, rfl⟩, e⟩ := full j.val (by omega)
    exact ⟨i, by simpa [pair] using e⟩
  choose f hf using ex
  have inj : Function.Injective f := fun a b e => Fin.ext (Nat.cast_injective (R := Ordinal.{u}) (by rw [← hf, ← hf, e]))
  have := Fintype.card_le_of_injective f inj
  simpa using this

end

/-! ### The conditions on single patterns -/

theorem mrp_same {D : mrp.{u}.Pat} {w w' : mrp.{u}.World} {c : Fin (mrp.size D) → mrp.Pt w} {y : Fin (mrp.size D) → mrp.Pt w'} (hc : mrp.Copy D w c) (hy : mrp.Copy D w' y) :
    mrp.{u}.Same c y := fun _ s => ⟨copy_same hc hy s, copy_same hy hc s⟩

/-- **Every finite set of points lies in a copy of a pattern**, and the pattern determines what its copies look like. -/
theorem mrp_lies : mrp.{u}.Lies := by
  intro w n x _
  obtain ⟨D, c, s, hc, e, -⟩ := hull_copy (α := w) x
  exact ⟨D, c, s, hc, e, fun w' y hy => mrp_same hc hy⟩

/-- The condition `Types` for closed sets of points. -/
theorem mrp_types_closed (w : mrp.{u}.World) (n : ℕ) (x : Fin n → mrp.{u}.Pt w) (hx : StrictMono x) (cS : Cl (α := w) (Set.range x)) :
    ∃ p, ∃ e : mrp.{u}.size p = n, mrp.Copy p w (x ∘ Fin.cast e) ∧ ∀ w' (y : Fin n → mrp.{u}.Pt w'), mrp.Copy p w' (y ∘ Fin.cast e) → mrp.Same x y :=
  ⟨⟨diag (α := w) x, (diag_copy (α := w) hx cS).1⟩, rfl, (diag_copy (α := w) hx cS).2, fun _ _ hy => mrp_same (D := ⟨diag (α := w) x, _⟩) (diag_copy (α := w) hx cS).2 hy⟩

/-- **`Types` fails**: the pair 0, 2 is no copy of a pattern with two points. -/
theorem mrp_not_types : ¬ mrp.{u}.Types := by
  intro h
  obtain ⟨p, e, hp, -⟩ := h (ω : Ordinal.{u}) 2 (pair le_rfl 2) (by omega) (pair_strict le_rfl (by omega))
  have := hull_large (α := (ω : Ordinal.{u})) le_rfl 2 p.2 hp fun z ⟨i, hi⟩ => ⟨Fin.cast e.symm i, hi⟩
  exact absurd (this.trans_eq e) (lt_irrefl _)

/-- **Leaving out points does not give a pattern.** -/
theorem mrp_not_omit : ¬ mrp.{u}.Omit := by
  intro h
  obtain ⟨D, c, s, hc, e, -⟩ := hull_copy (α := (ω : Ordinal.{u})) (pair le_rfl 2)
  have hs : StrictMono s := fun i j l => hc.1.lt_iff_lt.mp (by have := pair_strict (α := (ω : Ordinal.{u})) le_rfl (k := 2) (by omega) l; rwa [e] at this)
  obtain ⟨q, e', H⟩ := h D 2 s (by omega) hs
  have := hull_large (α := (ω : Ordinal.{u})) le_rfl 2 q.2 (H _ c hc) fun z ⟨i, hi⟩ => ⟨Fin.cast e'.symm i, by rw [← hi, e]; rfl⟩
  exact absurd (this.trans_eq e') (lt_irrefl _)

/-- An initial segment is embedded by the inclusion. -/
theorem scales_incl {α β : Ordinal.{u}} (h : α ≤ β) : Scales fun x : Iio α => (⟨x, x.2.trans_le h⟩ : Iio β) := ⟨id, fun _ _ _ _ l => l, fun _ _ _ => rfl⟩

/-- Any two worlds embed in one world. -/
theorem mrp_common : mrp.{u}.Common := by
  intro (w : Ordinal.{u}) (w' : Ordinal.{u})
  exact ⟨(max w w' : Ordinal.{u}), fun x : Iio w => (⟨x, x.2.trans_le (le_max_left w w')⟩ : Iio (max w w')), fun x : Iio w' => (⟨x, x.2.trans_le (le_max_right w w')⟩ : Iio (max w w')),
    scales_incl (le_max_left w w'), scales_incl (le_max_right w w')⟩

/-! ### Along ω and above -/

/-- **How much a pattern says**: the patterns with n + 1 points are the weak orders of n steps. (1) Every list e of numbers gives a pattern whose steps are ordered as the numbers of e.
(2) Two patterns with equally many points and the same order of the steps have the same copies. -/
theorem weak_orders : (∀ e : List ℕ, ∃ D : mrp.{u}.Pat, mrp.size D = e.length + 1 ∧ ∀ s < e.length, ∀ t < e.length, (Stp D.1 s t ↔ e.getD s 0 ≤ e.getD t 0)) ∧
    ∀ (n : ℕ) (d d' : List (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ)), Good (n, d) → Good (n, d') → (∀ s < n - 1, ∀ t < n - 1, (Stp (n, d) s t ↔ Stp (n, d') s t)) →
      ∀ (α : Ordinal.{u}) (x : Fin n → Iio α), Copy (n, d) x ↔ Copy (n, d') x := by
  constructor
  · intro e
    let x : Fin (e.length + 1) → Iio (ω ^ (ω : Ordinal.{u})) := fun i => ⟨pl e i, pl_dl _ _⟩
    have H : Steps x fun s => (e.getD s 0 : Ordinal.{u}) := fun i hi => plc_succ _ e (by omega)
    have cx : Cl (Set.range x) := (cl_tuple H.mono).mpr fun i hi => tight_iff.mpr ⟨_, H i hi⟩
    refine ⟨⟨diag x, (diag_copy H.mono cx).1⟩, rfl, fun s hs t ht => ?_⟩
    refine ((mem_diag x (by omega) (by omega) (by omega) (by omega)).1.trans (step_iff H.ext0 (by omega) (by omega))).trans Nat.cast_le
  · intro n d d' G G' h α x
    refine (copy_iff G x).trans (Iff.trans ?_ (copy_iff G' x).symm)
    exact exists_congr fun ε => and_congr_right fun _ => forall₂_congr fun s hs => forall₂_congr fun t ht => iff_congr Iff.rfl (h s hs t ht)

/-- **Along ω there is nothing to say**: all steps of a pattern with a copy are equal. -/
theorem along_om {D : Dat} (G : Good D) {c : Fin D.1 → Iio (ω : Ordinal.{u})} (hc : Copy D c) : ∀ s < D.1 - 1, ∀ t < D.1 - 1, Stp D s t := by
  obtain ⟨ε, H, K⟩ := (copy_iff G c).mp hc
  have z (s : ℕ) (hs : s < D.1 - 1) : ε s = 0 := by
    have : ω ^ ε s < ω ^ (1 : Ordinal.{u}) := by
      rw [opow_one]; refine step_small (x := (c ⟨s, by omega⟩ : Ordinal.{u})) ?_
      rw [← H s (by omega)]; exact (c _).2
    exact Order.lt_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp this)
  exact fun s hs t ht => (K s hs t ht).mp (by rw [z s hs, z t ht])

/-- **Above ω there are new patterns**: one with three points that occurs in every α ≥ ω + 2 and not along ω. -/
theorem above_om : ∃ D : mrp.{u}.Pat, mrp.size D = 3 ∧ ¬ mrp.Occurs D (ω : Ordinal.{u}) ∧ ∀ α : Ordinal.{u}, ω + 2 ≤ α → mrp.Occurs D α := by
  let L : List Ordinal.{u} := [1, 0]
  have b : ∀ i : Fin 3, ps 0 L i < ω + 2 := by
    have e2 : ps 0 L 2 = ω + 1 := by simp [ps, L, sm]
    have l2 : ps 0 L 2 < ω + 2 := by rw [e2]; exact (add_lt_add_iff_left _).mpr one_lt_two
    intro i
    rcases (Nat.lt_succ_iff.mp i.2).eq_or_lt with e | l
    · rw [e]; exact l2
    · exact (ps_lt l (by simp [L])).trans l2
  let x : Fin 3 → Iio (ω + 2 : Ordinal.{u}) := fun i => ⟨ps 0 L i, b i⟩
  have hx : StrictMono x := fun i j l => Subtype.coe_lt_coe.mp (ps_lt l (by have := j.2; simp [L]; omega))
  have cx : Cl (Set.range x) := (cl_tuple hx).mpr fun i hi => tight_iff.mpr ⟨_, ps_succ 0 L i (by simp [L]; omega)⟩
  obtain ⟨G, C⟩ := diag_copy hx cx
  refine ⟨⟨diag x, G⟩, rfl, ?_, fun α h => ?_⟩
  · rintro ⟨c, hc⟩
    have := (C.2.1 (0 : Fin 3) (1 : Fin 3) (1 : Fin 3) (2 : Fin 3) (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)).mp (along_om G hc 0 (show 0 < 3 - 1 by omega) 1 (show 1 < 3 - 1 by omega))
    rw [easier_iff (hx.monotone (show (0 : Fin 3) ≤ 1 by decide)) (hx.monotone (show (1 : Fin 3) ≤ 2 by decide))] at this
    have e0 : ps 0 L 1 - ps 0 L 0 = ω := by simp [ps, L, sm]
    have e1 : ps 0 L 2 - ps 0 L 1 = 1 := by simp [ps, L, sm]
    change ps 0 L 1 - ps 0 L 0 ≤ ps 0 L 2 - ps 0 L 1 at this
    rw [e0, e1] at this
    exact absurd one_lt_omega0 (not_lt.mpr this)
  · exact ⟨_, scales_copy (scales_incl h) G C⟩

end LogicUnity.CrossRepo.MainBenchMrp
