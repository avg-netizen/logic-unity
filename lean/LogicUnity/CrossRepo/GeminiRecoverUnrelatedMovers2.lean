import LogicUnity.CrossRepo.JointPinsRankLaws
import LogicUnity.CrossRepo.JointPinsRankSeed
import LogicUnity.CrossRepo.RealizeAbstractTables

/-!
# RECOVER: Universal Ordinal-Addition Equivariance and Cross-Rank Atlas Invariance at n = 5

Extends `GeminiRecoverUnrelatedMovers` (which settled `Atlas z n = Atlas z' n` for `n ≤ 4`,
cardinalities `2, 3, 4, 7, 8`) to stage `n = 5` (`32` numerals, inclusive ceiling `γ 5`):
1. **Universal Additive Closure & Regularity of Critical Points** (`add_lt_crit`,
   `bounded_below_crit`) and **Ordinal-Addition Equivariance** (`act_add`) for every strong
   mover `g : Self ho` at any limit rank `o`:
   - `α < crit g → β < crit g → α + β < crit g`
   - `a + b < o → g(a + b) = g(a) + g(b)`
   - Any function `f : Set.Iio α.val → Set.Iio o` with `α < crit g` and `∀ i, f i < crit g`
     is strictly bounded below `crit g`.
2. **Verified 6th Laver Table `A_6` (`N = 64`)** (`checkA6All_ok : checkA6All 63 = true := by decide`),
   giving `Agree` at the inclusive ceiling `γ 5` for all products in `A_6`, together with the
   shifted mover `b = num 4` (`γ b k = γ (k + 2)` for `k ≤ 3`), its discontinuity threshold
   `μ₄ = mu (num 4) ∈ (γ 3, γ 4)` with the key comparison `μ₄ ≤ 3(μ)`, and the shared
   threshold `σ = sup_{u < μ} 1(u) ∈ (γ 2, γ 3)` governing `1(x) < γ 5 ↔ 2(x) < γ 5 ↔ x < σ`.
3. **Complete Cross-Rank, Unrelated-Mover Atlas Invariance at `n = 5`**:
   `atlas_eq_canonical5 : Atlas z 5 = ↑canonicalAtlas5`,
   `atlas_five_eq : Atlas z 5 = Atlas z' 5`, and
   `canonicalAtlas5_card : canonicalAtlas5.card = 16` (pure kernel `decide`, zero `native_decide`).
-/

namespace LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers2

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeAbstractTables AppDyadicCritical
open scoped Classical

universe u v

/-! ## Section 1. Universal Adjoint Comparison Laws -/

section UniversalAdjointLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "H" => horizon ho

private theorem form_all_lt :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ u : Space o, belongs (y ()) u → objMem u (p 1) →
        objMem (Hierarchy.read (p 0) u) (p 2)) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 1))
  have h : Form (o := o) (I := Fin 3 ⊕ Unit) (J := Unit)
      (fun x _ => ∀ w : Space o, Hierarchy.read (x (Sum.inl 0)) (x (Sum.inr ())) = w →
        objMem w (x (Sum.inl 2))) := by
    apply Form.allObj
    apply Form.imp (Form.value (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
    exact Form.member (Sum.inr ()) (Sum.inl (Sum.inl 2))
  exact h.congr fun x _ => ⟨fun h' => h' _ rfl, fun h' w hw => hw ▸ h'⟩

private theorem adj_nonempty (b : Self ho) (x : Set.Iio o) :
    {u : Set.Iio o | x ≤ (Alg).act b u}.Nonempty :=
  ⟨x, ((Alg).act_strictMono b).le_apply⟩

/-- The left adjoint `b^*(x) = min {u < o | x ≤ b(u)}` of a strong mover `b`. -/
noncomputable def adj (b : Self ho) (x : Set.Iio o) : Set.Iio o :=
  WellFounded.min wellFounded_lt {u : Set.Iio o | x ≤ (Alg).act b u} (adj_nonempty b x)

theorem le_act_adj (b : Self ho) (x : Set.Iio o) :
    x ≤ (Alg).act b (adj b x) :=
  WellFounded.min_mem wellFounded_lt {u : Set.Iio o | x ≤ (Alg).act b u} (adj_nonempty b x)

theorem adj_le_iff (b : Self ho) (x u : Set.Iio o) :
    adj b x ≤ u ↔ x ≤ (Alg).act b u :=
  ⟨fun h => (le_act_adj b x).trans (((Alg).act_strictMono b).monotone h),
   fun h => WellFounded.min_le wellFounded_lt (s := {u : Set.Iio o | x ≤ (Alg).act b u}) h⟩

theorem lt_adj_iff (b : Self ho) (u x : Set.Iio o) :
    u < adj b x ↔ (Alg).act b u < x := by
  rw [← not_le, ← not_le, adj_le_iff]

theorem adj_act (b : Self ho) (u : Set.Iio o) :
    adj b ((Alg).act b u) = u :=
  le_antisymm ((adj_le_iff b _ _).mpr le_rfl)
    (((Alg).act_strictMono b).le_iff_le.mp (le_act_adj b ((Alg).act b u)))

theorem act_adj_eq_iff_mem_range (b : Self ho) (x : Set.Iio o) :
    (Alg).act b (adj b x) = x ↔ ∃ u : Set.Iio o, (Alg).act b u = x :=
  ⟨fun h => ⟨adj b x, h⟩, fun ⟨u, hu⟩ => hu ▸ by rw [adj_act]⟩

theorem act_app_lt_act_of_lt_act_adj (a b : Self ho) (v x : Set.Iio o)
    (hv : v < (Alg).act a (adj b x)) :
    (Alg).act ((Alg).app a b) v < (Alg).act a x := by
  let y := adj b x
  obtain ⟨c, hc⟩ := Horizon.code b.val y
  have hbase : ∀ u : Space o, belongs (hierarchy o) u → objMem u ((H).point y) →
      objMem (Hierarchy.read c u) ((H).point x) := by
    intro u hu huy
    obtain ⟨α, rfl⟩ := in_hierarchy.mp hu
    have hαy : α < y := level_lt.mp huy
    have hread : Hierarchy.read c ((H).point α) = (H).point ((Alg).act b α) := by
      change (H).eval c ((H).point α) = (H).point (Horizon.index b.val α)
      rw [hc ((H).point α) (level_lt.mpr hαy)]
      exact (Horizon.point_index b.val α).symm
    change objMem (Hierarchy.read c ((H).point α)) ((H).point x)
    rw [hread]
    exact level_lt.mpr ((lt_adj_iff b α x).mp hαy)
  have htrans := (Strong.form a.prop (form_all_lt (o := o))
    ![c, (H).point y, (H).point x]).mp hbase
  have hv' : (H).inside ((H).point v) ((H).point (Horizon.index a.val y)) := level_lt.mpr hv
  have hspec := htrans ((H).point v) (in_hierarchy.mpr ⟨v, rfl⟩) (by
    change (H).inside ((H).point v) (a.val.val ((H).point y))
    rw [← Horizon.point_index]
    exact hv')
  have hrep : Hierarchy.read (a.val.val c) ((H).point v) =
      (Horizon.dot a.val b.val).val ((H).point v) :=
    Horizon.represented a.val b.val y c hc _ hv'
  change objMem (Hierarchy.read (a.val.val c) ((H).point v)) (a.val.val ((H).point x)) at hspec
  rw [hrep, ← Horizon.point_index, ← Horizon.point_index] at hspec
  exact level_lt.mp hspec

theorem act_app_lt_act_iff (a b : Self ho) (v x : Set.Iio o) :
    (Alg).act ((Alg).app a b) v < (Alg).act a x ↔ v < (Alg).act a (adj b x) := by
  constructor
  · intro hlt
    by_contra! hge
    have h1 : (Alg).act a x ≤ (Alg).act a ((Alg).act b (adj b x)) :=
      ((Alg).act_strictMono a).monotone (le_act_adj b x)
    have h2 : (Alg).act a ((Alg).act b (adj b x)) =
        (Alg).act ((Alg).app a b) ((Alg).act a (adj b x)) :=
      ((Alg).act_app a b (adj b x)).symm
    have h3 : (Alg).act ((Alg).app a b) ((Alg).act a (adj b x)) ≤ (Alg).act ((Alg).app a b) v :=
      ((Alg).act_strictMono ((Alg).app a b)).monotone hge
    exact hlt.not_ge (h1.trans (h2.trans_le h3))
  · exact act_app_lt_act_of_lt_act_adj a b v x

theorem act_app_eq_act_iff (a b : Self ho) (v x : Set.Iio o) :
    (Alg).act ((Alg).app a b) v = (Alg).act a x ↔
      v = (Alg).act a (adj b x) ∧ (Alg).act b (adj b x) = x := by
  constructor
  · intro heq
    have hv_ge : (Alg).act a (adj b x) ≤ v := by
      rw [← not_lt, ← act_app_lt_act_iff]; exact heq.not_lt
    rcases hv_ge.eq_or_lt with hveq | hvlt
    · refine ⟨hveq.symm, ((Alg).act_strictMono a).injective ?_⟩
      rw [← (Alg).act_app a b (adj b x), hveq, heq]
    · exfalso
      have h1 : (Alg).act a x ≤ (Alg).act ((Alg).app a b) ((Alg).act a (adj b x)) := by
        rw [(Alg).act_app]; exact ((Alg).act_strictMono a).monotone (le_act_adj b x)
      exact (h1.trans_lt ((Alg).act_strictMono ((Alg).app a b) hvlt)).ne heq.symm
  · rintro ⟨rfl, hb⟩; rw [(Alg).act_app, hb]

theorem act_lt_act_app_iff (a b : Self ho) (v x : Set.Iio o) :
    (Alg).act a x < (Alg).act ((Alg).app a b) v ↔
      (Alg).act a (adj b x) < v ∨ (v = (Alg).act a (adj b x) ∧ x < (Alg).act b (adj b x)) := by
  constructor
  · intro hlt
    have hv_ge : (Alg).act a (adj b x) ≤ v := by
      rw [← not_lt, ← act_app_lt_act_iff]; exact not_lt_of_gt hlt
    rcases hv_ge.eq_or_lt with hveq | hvlt
    · right
      refine ⟨hveq.symm, lt_of_le_of_ne (le_act_adj b x) fun heq => ?_⟩
      exact hlt.ne' ((act_app_eq_act_iff a b v x).mpr ⟨hveq.symm, heq.symm⟩)
    · left; exact hvlt
  · rintro (hvlt | ⟨rfl, hblt⟩)
    · have h1 : (Alg).act a x ≤ (Alg).act ((Alg).app a b) ((Alg).act a (adj b x)) := by
        rw [(Alg).act_app]; exact ((Alg).act_strictMono a).monotone (le_act_adj b x)
      exact h1.trans_lt ((Alg).act_strictMono ((Alg).app a b) hvlt)
    · rw [(Alg).act_app]; exact (Alg).act_strictMono a hblt

theorem self_app_le (z : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app z z) x ≤ (Alg).act z x := by
  by_contra! hlt
  rcases (act_lt_act_app_iff z z x x).mp hlt with h1 | ⟨h1, h2⟩
  · exact h1.not_ge (le_act_adj z x)
  · exact h2.not_ge h1.ge

theorem self_app_eq_iff_mem_range (z : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app z z) x = (Alg).act z x ↔ ∃ u : Set.Iio o, (Alg).act z u = x := by
  rw [act_app_eq_act_iff, eq_comm, and_self, act_adj_eq_iff_mem_range]

theorem self_app_lt_iff_not_mem_range (z : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app z z) x < (Alg).act z x ↔ ¬ ∃ u : Set.Iio o, (Alg).act z u = x := by
  rw [← self_app_eq_iff_mem_range]
  exact ⟨ne_of_lt, fun hne => lt_of_le_of_ne (self_app_le z x) hne⟩

end UniversalAdjointLaws

/-! ## Section 2. Additive Closure, Regularity of Critical Points, and `act_add` -/

private theorem ord_add_left_cancel (a : Ordinal.{u}) {b c : Ordinal.{u}}
    (h : a + b = a + c) : b = c :=
  le_antisymm ((add_le_add_iff_left a).1 h.le) ((add_le_add_iff_left a).1 h.ge)

private theorem ord_add_lt_add_left {b c : Ordinal.{u}} (h : b < c) (a : Ordinal.{u}) :
    a + b < a + c :=
  (add_lt_add_iff_left a).2 h

private theorem ord_add_le_add_left {b c : Ordinal.{u}} (h : b ≤ c) (a : Ordinal.{u}) :
    a + b ≤ a + c :=
  (add_le_add_iff_left a).2 h

section OrdinalAdditionAndCrit

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "H" => horizon ho

/-- Helper: code any function `f : Set.Iio b.val → Set.Iio o` with values `< bound`
    as a graph `G : Space o` satisfying `Hierarchy.read G (levels o i) = levels o (f i)`. -/
private theorem exists_graph_of_bound (ho : IsSuccPrelimit o) (b bound : Set.Iio o)
    (f : Set.Iio b.val → Set.Iio o)
    (hf : ∀ i : Set.Iio b.val, (f i).val < bound.val) :
    ∃ G : Space o, ∀ i : Set.Iio b.val,
      Hierarchy.read G (levels o ⟨i.val, (show i.val < b.val from i.prop).trans b.prop⟩) =
        levels o (f i) := by
  let A : ZFSet.{u} := ZFSet.range (fun i : Set.Iio b.val =>
    ZFSet.pair (levels o ⟨i.val, (show i.val < b.val from i.prop).trans b.prop⟩).val
      (levels o (f i)).val)
  let p := max b.val bound.val
  have hp : p < o := max_lt b.prop bound.prop
  have hrank : A.rank ≤ succ (succ (succ p)) := by
    refine rank_le_iff.mpr fun y hy => ?_
    obtain ⟨i, rfl⟩ := mem_range.mp hy
    have hi_lt : (⟨i.val, (show i.val < b.val from i.prop).trans b.prop⟩ : Set.Iio o) < b := i.prop
    have h1 : (levels o ⟨i.val, (show i.val < b.val from i.prop).trans b.prop⟩).val.rank ≤ p :=
      (rank_lt.mp (level_lt.mpr hi_lt)).le.trans (le_max_left _ _)
    have h2 : (levels o (f i)).val.rank ≤ p :=
      (rank_lt.mp (level_lt.mpr (show f i < bound from hf i))).le.trans (le_max_right _ _)
    exact (pair_bound h1 h2).trans_lt (lt_succ _)
  have hlt : A.rank < o := hrank.trans_lt (ho.succ_lt (ho.succ_lt (ho.succ_lt hp)))
  refine ⟨⟨A, mem_vonNeumann.mpr hlt⟩, fun i => ?_⟩
  apply read_eq (mem_range.mpr ⟨i, rfl⟩)
  intro y hy
  obtain ⟨j, hj⟩ := mem_range.mp hy
  have hij : i = j := by
    have h1 := (pair_inj.mp hj).1
    have h2 : (⟨j.val, (show j.val < b.val from j.prop).trans b.prop⟩ : Set.Iio o) =
        ⟨i.val, (show i.val < b.val from i.prop).trans b.prop⟩ :=
      (levels o).injective (Subtype.ext h1)
    exact Subtype.ext (congrArg Subtype.val h2).symm
  subst hij
  exact Subtype.ext (pair_inj.mp hj).2.symm

private theorem fix_level (g : Self ho) {x : Set.Iio o} (hx : x < (Alg).crit g) :
    g.val.val (levels o x) = levels o x := by
  change g.val.val ((H).point x) = (H).point x
  rw [← Horizon.point_index]
  exact congrArg (H).point ((Alg).crit_fix g x hx)

/-- **Universal regularity of critical points**:
    any function `f : Set.Iio α.val → Set.Iio o` with `α < crit g` and `∀ i, f i < crit g`
    is strictly bounded below `crit g`. -/
theorem bounded_below_crit (g : Self ho) {α : Set.Iio o} (hα : α < (Alg).crit g)
    (f : Set.Iio α.val → Set.Iio o) (hf : ∀ i : Set.Iio α.val, f i < (Alg).crit g) :
    ∃ s : Set.Iio o, s < (Alg).crit g ∧ ∀ i : Set.Iio α.val, f i ≤ s := by
  by_contra! hnot
  let κ := (Alg).crit g
  obtain ⟨G, hG⟩ := exists_graph_of_bound (ho := ho) α κ f (fun i => hf i)
  have hform : Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ x : Space o, belongs (y ()) x → objMem x (p 2) →
        ∃ i : Space o, belongs (y ()) i ∧ objMem i (p 1) ∧
          ∃ w : Space o, Hierarchy.read (p 0) i = w ∧ objMem x w) := by
    apply Form.allObj
    apply Form.imp (Form.hold () (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 2))
    apply Form.exObj
    apply Form.conj (Form.hold () (Sum.inr ()))
    apply Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 1)))
    apply Form.exObj
    apply Form.conj (Form.value (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inr ())) (Sum.inr ()))
    exact Form.member (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())
  have hbase : ∀ x : Space o, belongs (hierarchy o) x → objMem x (levels o κ) →
      ∃ i : Space o, belongs (hierarchy o) i ∧ objMem i (levels o α) ∧
        ∃ w : Space o, Hierarchy.read G i = w ∧ objMem x w := by
    intro x hx hxκ
    obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hx
    obtain ⟨i, hi⟩ := hnot ξ (level_lt.mp hxκ)
    refine ⟨levels o ⟨i.val, (show i.val < α.val from i.prop).trans α.prop⟩,
      in_hierarchy.mpr ⟨_, rfl⟩, level_lt.mpr i.prop, levels o (f i), hG i, level_lt.mpr hi⟩
  have htrans := (Strong.form g.prop hform ![G, levels o α, levels o κ]).mp hbase
  have hfixα : g.val.val (levels o α) = levels o α := fix_level g hα
  have hspec := htrans (levels o κ) (in_hierarchy.mpr ⟨κ, rfl⟩) (by
    change objMem ((H).point κ) (g.val.val ((H).point κ))
    rw [← Horizon.point_index]; exact level_lt.mpr ((Alg).crit_lt g))
  obtain ⟨i', hi', hiα, w, hread, hκw⟩ := hspec
  obtain ⟨δ, rfl⟩ := in_hierarchy.mp hi'
  change objMem (levels o δ) (g.val.val (levels o α)) at hiα
  rw [hfixα] at hiα
  have hδα : δ < α := level_lt.mp hiα
  have hfixδ : g.val.val (levels o δ) = levels o δ := fix_level g (hδα.trans hα)
  let d : Set.Iio α.val := ⟨δ.val, hδα⟩
  have hfixfd : g.val.val (levels o (f d)) = levels o (f d) := fix_level g (hf d)
  have hval := (Strong.form g.prop (Form.value (0 : Fin 3) 1 2)
    ![G, levels o δ, levels o (f d)]).mp (hG d)
  change Hierarchy.read (g.val.val G) (g.val.val (levels o δ)) = g.val.val (levels o (f d)) at hval
  rw [hfixδ, hfixfd] at hval
  change Hierarchy.read (g.val.val G) (levels o δ) = w at hread
  rw [← hread, hval] at hκw
  exact (level_lt.mp hκw).not_gt (hf d)

/-- **Universal additive closure of critical points**:
    if `α < crit g` and `β < crit g`, then `α + β < crit g`. -/
theorem add_lt_crit (g : Self ho) {α β : Set.Iio o}
    (hα : α < (Alg).crit g) (hβ : β < (Alg).crit g) :
    α.val + β.val < ((Alg).crit g).val := by
  by_contra! hge
  let κ := (Alg).crit g
  let S : Set (Set.Iio o) := {γ : Set.Iio o | κ.val ≤ α.val + γ.val}
  have hSne : S.Nonempty := ⟨β, hge⟩
  let β₀ : Set.Iio o := WellFounded.min wellFounded_lt S hSne
  have hβ₀_mem : κ.val ≤ α.val + β₀.val := WellFounded.min_mem wellFounded_lt S hSne
  have hβ₀_le : β₀ ≤ β := WellFounded.min_le wellFounded_lt (s := S) hge
  have hβ₀_lt : β₀ < κ := hβ₀_le.trans_lt hβ
  have hmin : ∀ γ : Set.Iio β₀.val, α.val + γ.val < κ.val := by
    intro γ
    by_contra! hle
    exact (WellFounded.min_le wellFounded_lt (s := S)
      (x := ⟨γ.val, (show γ.val < β₀.val from γ.prop).trans β₀.prop⟩) hle).not_gt γ.prop
  obtain ⟨G, hG⟩ := exists_graph_of_bound (ho := ho) β₀ κ
    (fun γ => ⟨α.val + γ.val, (hmin γ).trans κ.prop⟩) (fun γ => hmin γ)
  have hform : Form (o := o) (I := Fin 4) (J := Unit)
      (fun p y => ∀ x : Space o, belongs (y ()) x → objMem x (p 3) →
        objMem x (p 1) ∨ ∃ γ : Space o, belongs (y ()) γ ∧ objMem γ (p 2) ∧
          Hierarchy.read (p 0) γ = x) := by
    apply Form.allObj
    apply Form.imp (Form.hold () (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 3))
    apply Form.disj (Form.member (Sum.inr ()) (Sum.inl 1))
    apply Form.exObj
    apply Form.conj (Form.hold () (Sum.inr ()))
    apply Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 2)))
    exact Form.value (Sum.inl (Sum.inl 0)) (Sum.inr ()) (Sum.inl (Sum.inr ()))
  have hbase : ∀ x : Space o, belongs (hierarchy o) x → objMem x (levels o κ) →
      objMem x (levels o α) ∨ ∃ γ : Space o, belongs (hierarchy o) γ ∧ objMem γ (levels o β₀) ∧
        Hierarchy.read G γ = x := by
    intro x hx hxκ
    obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hx
    have hξκ : ξ < κ := level_lt.mp hxκ
    by_cases hξα : ξ < α
    · exact Or.inl (level_lt.mpr hξα)
    · right
      have hαξ : α.val ≤ ξ.val := not_lt.mp hξα
      let δ : Ordinal.{u} := ξ.val - α.val
      have hadd : α.val + δ = ξ.val := Ordinal.add_sub_cancel_of_le hαξ
      have hδlt : δ < β₀.val := by
        by_contra! hδge
        have h1 : κ.val ≤ α.val + δ := hβ₀_mem.trans (ord_add_le_add_left hδge α.val)
        rw [hadd] at h1
        exact h1.not_gt hξκ
      refine ⟨levels o ⟨δ, hδlt.trans β₀.prop⟩, in_hierarchy.mpr ⟨_, rfl⟩,
        level_lt.mpr hδlt, ?_⟩
      rw [hG ⟨δ, hδlt⟩]
      exact congrArg (levels o) (Subtype.ext hadd)
  have htrans := (Strong.form g.prop hform ![G, levels o α, levels o β₀, levels o κ]).mp hbase
  have hfixα : g.val.val (levels o α) = levels o α := fix_level g hα
  have hfixβ₀ : g.val.val (levels o β₀) = levels o β₀ := fix_level g hβ₀_lt
  have hspec := htrans (levels o κ) (in_hierarchy.mpr ⟨κ, rfl⟩) (by
    change objMem ((H).point κ) (g.val.val ((H).point κ))
    rw [← Horizon.point_index]
    exact level_lt.mpr ((Alg).crit_lt g))
  rcases hspec with hκα | ⟨γ, hγh, hγβ, hread⟩
  · change objMem (levels o κ) (g.val.val (levels o α)) at hκα
    rw [hfixα] at hκα
    exact (level_lt.mp hκα).not_gt hα
  · obtain ⟨δ, rfl⟩ := in_hierarchy.mp hγh
    change objMem (levels o δ) (g.val.val (levels o β₀)) at hγβ
    rw [hfixβ₀] at hγβ
    have hδlt : δ < β₀ := level_lt.mp hγβ
    have hfixδ : g.val.val (levels o δ) = levels o δ := fix_level g (hδlt.trans hβ₀_lt)
    have hsum_lt : (⟨α.val + δ.val, (hmin ⟨δ.val, hδlt⟩).trans κ.prop⟩ : Set.Iio o) < κ :=
      hmin ⟨δ.val, hδlt⟩
    have hfixsum : g.val.val (levels o ⟨α.val + δ.val, (hmin ⟨δ.val, hδlt⟩).trans κ.prop⟩) =
        levels o ⟨α.val + δ.val, (hmin ⟨δ.val, hδlt⟩).trans κ.prop⟩ := fix_level g hsum_lt
    have hval := (Strong.form g.prop (Form.value (0 : Fin 3) 1 2)
      ![G, levels o δ, levels o ⟨α.val + δ.val, (hmin ⟨δ.val, hδlt⟩).trans κ.prop⟩]).mp (hG ⟨δ.val, hδlt⟩)
    change Hierarchy.read (g.val.val G) (g.val.val (levels o δ)) =
      g.val.val (levels o ⟨α.val + δ.val, (hmin ⟨δ.val, hδlt⟩).trans κ.prop⟩) at hval
    rw [hfixδ, hfixsum] at hval
    change Hierarchy.read (g.val.val G) (levels o δ) = levels o κ at hread
    have heq : (⟨α.val + δ.val, (hmin ⟨δ.val, hδlt⟩).trans κ.prop⟩ : Set.Iio o) = κ :=
      (levels o).injective (hval.symm.trans hread)
    exact (ne_of_lt hsum_lt) heq

/-- **Universal ordinal-addition equivariance**:
    for every strong mover `g : Self ho` and `a, b < o` with `a + b < o`,
    `g(a + b) = g(a) + g(b)`. -/
theorem act_add (g : Self ho) (a b : Set.Iio o) (h : a.val + b.val < o) :
    ((Alg).act g ⟨a.val + b.val, h⟩).val = ((Alg).act g a).val + ((Alg).act g b).val := by
  let ab : Set.Iio o := ⟨a.val + b.val, h⟩
  obtain ⟨G, hG⟩ := exists_graph_of_bound (ho := ho) b ab
    (fun i => ⟨a.val + i.val, (ord_add_lt_add_left i.prop a.val).trans h⟩)
    (fun i => ord_add_lt_add_left i.prop a.val)
  have hF1 : Form (o := o) (I := Fin 4) (J := Unit)
      (fun p y => ∀ i : Space o, belongs (y ()) i → objMem i (p 2) →
        ∃ w : Space o, belongs (y ()) w ∧ Hierarchy.read (p 0) i = w ∧
          ¬ objMem w (p 1) ∧ objMem w (p 3)) := by
    apply Form.allObj
    apply Form.imp (Form.hold () (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 2))
    apply Form.exObj
    apply Form.conj (Form.hold () (Sum.inr ()))
    apply Form.conj (Form.value (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
    apply Form.conj (Form.neg (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 1))))
    exact Form.member (Sum.inr ()) (Sum.inl (Sum.inl 3))
  have hF2 : Form (o := o) (I := Fin 4) (J := Unit)
      (fun p y => ∀ i : Space o, belongs (y ()) i → objMem i (p 2) →
        ∀ j : Space o, belongs (y ()) j → objMem j (p 2) → objMem i j →
          ∃ u : Space o, Hierarchy.read (p 0) i = u ∧
            ∃ v : Space o, Hierarchy.read (p 0) j = v ∧ objMem u v) := by
    apply Form.allObj
    apply Form.imp (Form.hold () (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 2))
    apply Form.allObj
    apply Form.imp (Form.hold () (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 2)))
    apply Form.imp (Form.member (Sum.inl (Sum.inr ())) (Sum.inr ()))
    apply Form.exObj
    apply Form.conj (Form.value (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))
    apply Form.exObj
    apply Form.conj (Form.value (Sum.inl (Sum.inl (Sum.inl (Sum.inl 0)))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))
    exact Form.member (Sum.inl (Sum.inr ())) (Sum.inr ())
  have hF3 : Form (o := o) (I := Fin 4) (J := Unit)
      (fun p y => ∀ w : Space o, belongs (y ()) w → ¬ objMem w (p 1) → objMem w (p 3) →
        ∃ i : Space o, belongs (y ()) i ∧ objMem i (p 2) ∧ Hierarchy.read (p 0) i = w) := by
    apply Form.allObj
    apply Form.imp (Form.hold () (Sum.inr ()))
    apply Form.imp (Form.neg (Form.member (Sum.inr ()) (Sum.inl 1)))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 3))
    apply Form.exObj
    apply Form.conj (Form.hold () (Sum.inr ()))
    apply Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 2)))
    exact Form.value (Sum.inl (Sum.inl 0)) (Sum.inr ()) (Sum.inl (Sum.inr ()))
  have h1base : ∀ i : Space o, belongs (hierarchy o) i → objMem i (levels o b) →
      ∃ w : Space o, belongs (hierarchy o) w ∧ Hierarchy.read G i = w ∧
        ¬ objMem w (levels o a) ∧ objMem w (levels o ab) := by
    intro i hi hib
    obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hi
    have hξb : ξ < b := level_lt.mp hib
    let w : Set.Iio o := ⟨a.val + ξ.val, (ord_add_lt_add_left hξb a.val).trans h⟩
    refine ⟨levels o w, in_hierarchy.mpr ⟨w, rfl⟩, hG ⟨ξ.val, hξb⟩, ?_, ?_⟩
    · intro hlt; exact ((le_self_add : a.val ≤ a.val + ξ.val)).not_gt (level_lt.mp hlt)
    · exact level_lt.mpr (ord_add_lt_add_left hξb a.val)
  have h2base : ∀ i : Space o, belongs (hierarchy o) i → objMem i (levels o b) →
      ∀ j : Space o, belongs (hierarchy o) j → objMem j (levels o b) → objMem i j →
        ∃ u : Space o, Hierarchy.read G i = u ∧
          ∃ v : Space o, Hierarchy.read G j = v ∧ objMem u v := by
    intro i hi hib j hj hjb hij
    obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hi
    obtain ⟨η, rfl⟩ := in_hierarchy.mp hj
    have hξb : ξ < b := level_lt.mp hib
    have hηb : η < b := level_lt.mp hjb
    refine ⟨_, hG ⟨ξ.val, hξb⟩, _, hG ⟨η.val, hηb⟩,
      level_lt.mpr (ord_add_lt_add_left (level_lt.mp hij) a.val)⟩
  have h3base : ∀ w : Space o, belongs (hierarchy o) w → ¬ objMem w (levels o a) →
      objMem w (levels o ab) →
      ∃ i : Space o, belongs (hierarchy o) i ∧ objMem i (levels o b) ∧
        Hierarchy.read G i = w := by
    intro w hw hwa hwab
    obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hw
    have haξ : a.val ≤ ξ.val := not_lt.mp fun hlt => hwa (level_lt.mpr hlt)
    have hξab : ξ.val < a.val + b.val := level_lt.mp hwab
    let δ := ξ.val - a.val
    have hadd : a.val + δ = ξ.val := Ordinal.add_sub_cancel_of_le haξ
    have hδb : δ < b.val := by
      by_contra! hge
      exact (hadd ▸ ord_add_le_add_left hge a.val).not_gt hξab
    refine ⟨levels o ⟨δ, hδb.trans b.prop⟩, in_hierarchy.mpr ⟨_, rfl⟩,
      level_lt.mpr hδb, ?_⟩
    rw [hG ⟨δ, hδb⟩]
    exact congrArg (levels o) (Subtype.ext hadd)
  have h1t := (Strong.form g.prop hF1 ![G, levels o a, levels o b, levels o ab]).mp h1base
  have h2t := (Strong.form g.prop hF2 ![G, levels o a, levels o b, levels o ab]).mp h2base
  have h3t := (Strong.form g.prop hF3 ![G, levels o a, levels o b, levels o ab]).mp h3base
  have hga : g.val.val (levels o a) = levels o ((Alg).act g a) := (Horizon.point_index g.val a).symm
  have hgb : g.val.val (levels o b) = levels o ((Alg).act g b) := (Horizon.point_index g.val b).symm
  have hgab : g.val.val (levels o ab) = levels o ((Alg).act g ab) := (Horizon.point_index g.val ab).symm
  have hf_ex : ∀ i : Set.Iio ((Alg).act g b).val,
      ∃ w : Set.Iio o, Hierarchy.read (g.val.val G)
          (levels o ⟨i.val, (show i.val < ((Alg).act g b).val from i.prop).trans ((Alg).act g b).prop⟩) =
        levels o w ∧ ((Alg).act g a).val ≤ w.val ∧ w < (Alg).act g ab := by
    intro i
    have hi : objMem (levels o ⟨i.val, (show i.val < ((Alg).act g b).val from i.prop).trans ((Alg).act g b).prop⟩)
        (g.val.val (levels o b)) := by
      rw [hgb]; exact level_lt.mpr i.prop
    obtain ⟨w', hw', hread, hwa, hwab⟩ := h1t _ (in_hierarchy.mpr ⟨_, rfl⟩) hi
    obtain ⟨w, rfl⟩ := in_hierarchy.mp hw'
    change ¬ objMem (levels o w) (g.val.val (levels o a)) at hwa
    change objMem (levels o w) (g.val.val (levels o ab)) at hwab
    rw [hga] at hwa; rw [hgab] at hwab
    exact ⟨w, hread, not_lt.mp fun hlt => hwa (level_lt.mpr hlt), level_lt.mp hwab⟩
  let f : Set.Iio ((Alg).act g b).val → Set.Iio o := fun i => (hf_ex i).choose
  have hf_read : ∀ i, Hierarchy.read (g.val.val G)
      (levels o ⟨i.val, (show i.val < ((Alg).act g b).val from i.prop).trans ((Alg).act g b).prop⟩) =
      levels o (f i) := fun i => (hf_ex i).choose_spec.1
  have hf_ge : ∀ i, ((Alg).act g a).val ≤ (f i).val := fun i => (hf_ex i).choose_spec.2.1
  have hf_lt : ∀ i, f i < (Alg).act g ab := fun i => (hf_ex i).choose_spec.2.2
  have hf_mono : ∀ i j : Set.Iio ((Alg).act g b).val, i.val < j.val → (f i).val < (f j).val := by
    intro i j hij
    have hi : objMem (levels o ⟨i.val, (show i.val < ((Alg).act g b).val from i.prop).trans ((Alg).act g b).prop⟩)
        (g.val.val (levels o b)) := by rw [hgb]; exact level_lt.mpr i.prop
    have hj : objMem (levels o ⟨j.val, (show j.val < ((Alg).act g b).val from j.prop).trans ((Alg).act g b).prop⟩)
        (g.val.val (levels o b)) := by rw [hgb]; exact level_lt.mpr j.prop
    obtain ⟨u, hu, v, hv, huv⟩ := h2t _ (in_hierarchy.mpr ⟨_, rfl⟩) hi
      _ (in_hierarchy.mpr ⟨_, rfl⟩) hj (level_lt.mpr hij)
    dsimp only [Function.comp_apply, Matrix.cons_val_zero] at hu hv
    rw [hf_read i] at hu; rw [hf_read j] at hv; rw [← hu, ← hv] at huv
    exact level_lt.mp huv
  have hf_surj : ∀ w : Set.Iio o, ((Alg).act g a).val ≤ w.val → w < (Alg).act g ab →
      ∃ i : Set.Iio ((Alg).act g b).val, f i = w := by
    intro w hwa hwab
    have h1 : ¬ objMem (levels o w) (g.val.val (levels o a)) := by
      rw [hga]; intro hlt; exact hwa.not_gt (level_lt.mp hlt)
    have h2 : objMem (levels o w) (g.val.val (levels o ab)) := by
      rw [hgab]; exact level_lt.mpr hwab
    obtain ⟨i', hi', hib, hread⟩ := h3t (levels o w) (in_hierarchy.mpr ⟨w, rfl⟩) h1 h2
    obtain ⟨i, rfl⟩ := in_hierarchy.mp hi'
    change objMem (levels o i) (g.val.val (levels o b)) at hib
    rw [hgb] at hib
    have hib' : i.val < ((Alg).act g b).val := level_lt.mp hib
    refine ⟨⟨i.val, hib'⟩, (levels o).injective ?_⟩
    rw [← hf_read ⟨i.val, hib'⟩]; exact hread
  have hf_eq : ∀ β : Ordinal.{u}, (hβ : β < ((Alg).act g b).val) →
      (f ⟨β, hβ⟩).val = ((Alg).act g a).val + β := by
    intro β
    induction β using Ordinal.induction with
    | h β ih =>
      intro hβ
      apply le_antisymm
      · by_contra! hlt
        have hlt_ab : ((Alg).act g a).val + β < ((Alg).act g ab).val := hlt.trans (hf_lt ⟨β, hβ⟩)
        let w : Set.Iio o := ⟨((Alg).act g a).val + β, hlt_ab.trans ((Alg).act g ab).prop⟩
        obtain ⟨γ, hγ⟩ := hf_surj w (le_self_add) hlt_ab
        have hγβ : γ.val < β := by
          by_contra! hge
          rcases hge.eq_or_lt with heq | hgt
          · have : γ = ⟨β, hβ⟩ := Subtype.ext heq.symm
            rw [this] at hγ; exact hlt.ne' (congrArg Subtype.val hγ)
          · have := hf_mono ⟨β, hβ⟩ γ hgt
            rw [hγ] at this; exact hlt.not_gt this
        have hih := ih γ.val hγβ γ.prop
        rw [hγ] at hih
        exact (ord_add_lt_add_left hγβ ((Alg).act g a).val).ne' hih
      · by_contra! hlt
        let γ := (f ⟨β, hβ⟩).val - ((Alg).act g a).val
        have hadd : ((Alg).act g a).val + γ = (f ⟨β, hβ⟩).val :=
          Ordinal.add_sub_cancel_of_le (hf_ge ⟨β, hβ⟩)
        have hγβ : γ < β := by
          by_contra! hge
          exact (hadd ▸ ord_add_le_add_left hge ((Alg).act g a).val).not_gt hlt
        have hih := ih γ hγβ (hγβ.trans hβ)
        have hm := hf_mono ⟨γ, hγβ.trans hβ⟩ ⟨β, hβ⟩ hγβ
        rw [hih, hadd] at hm; exact lt_irrefl _ hm
  have hga_le : ((Alg).act g a).val ≤ ((Alg).act g ab).val :=
    ((Alg).act_strictMono g).monotone (show a ≤ ab from (le_self_add : a.val ≤ a.val + b.val))
  apply le_antisymm
  · by_contra! hlt
    let w : Set.Iio o := ⟨((Alg).act g a).val + ((Alg).act g b).val, hlt.trans ((Alg).act g ab).prop⟩
    obtain ⟨β, hβ⟩ := hf_surj w (le_self_add) hlt
    have h1 := hf_eq β.val β.prop
    rw [hβ] at h1
    exact (ord_add_lt_add_left β.prop ((Alg).act g a).val).ne' h1
  · by_contra! hlt
    let β := ((Alg).act g ab).val - ((Alg).act g a).val
    have hadd : ((Alg).act g a).val + β = ((Alg).act g ab).val :=
      Ordinal.add_sub_cancel_of_le hga_le
    have hβb : β < ((Alg).act g b).val := by
      by_contra! hge
      exact (hadd ▸ ord_add_le_add_left hge ((Alg).act g a).val).not_gt hlt
    have h1 := hf_eq β hβb
    rw [hadd] at h1
    exact (hf_lt ⟨β, hβb⟩).ne (Subtype.ext h1)

end OrdinalAdditionAndCrit

/-! ## Section 3. Verified 6th Laver Table `A_6` (`N = 64`), Shifted Mover `num 4`, and Thresholds `μ, μ₄, σ` -/

section LaverTableA6AndThresholds

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "H" => horizon ho

private noncomputable abbrev k0 (z : Self ho) : Set.Iio o := (Alg).crit z
private noncomputable abbrev k1 (z : Self ho) : Set.Iio o := (Alg).act z (k0 z)
private noncomputable abbrev k2 (z : Self ho) : Set.Iio o := (Alg).act z (k1 z)
private noncomputable abbrev k3 (z : Self ho) : Set.Iio o := (Alg).act z (k2 z)

private theorem k0_lt_k1 (z : Self ho) : k0 z < k1 z := (Alg).crit_lt z
private theorem k1_lt_k2 (z : Self ho) : k1 z < k2 z := (Alg).act_strictMono z (k0_lt_k1 z)
private theorem k2_lt_k3 (z : Self ho) : k2 z < k3 z := (Alg).act_strictMono z (k1_lt_k2 z)

private theorem num_one (z : Self ho) : num (Alg) z 1 = z := rfl
private theorem num_two (z : Self ho) : num (Alg) z 2 = (Alg).app z z := rfl
private theorem num_three (z : Self ho) : num (Alg) z 3 = (Alg).app (num (Alg) z 2) z := rfl
private theorem num_four (z : Self ho) : num (Alg) z 4 = (Alg).app (num (Alg) z 3) z := rfl
private theorem num_five (z : Self ho) : num (Alg) z 5 = (Alg).app (num (Alg) z 4) z := rfl
private theorem num_six (z : Self ho) : num (Alg) z 6 = (Alg).app (num (Alg) z 5) z := rfl
private theorem num_seven (z : Self ho) : num (Alg) z 7 = (Alg).app (num (Alg) z 6) z := rfl
private theorem num_eight (z : Self ho) : num (Alg) z 8 = (Alg).app (num (Alg) z 7) z := rfl

private theorem gamma_zero (z : Self ho) : gamma (Alg) z 0 = k0 z := rfl
private theorem crit_num_two (z : Self ho) : (Alg).crit (num (Alg) z 2) = k1 z := (Alg).crit_app z z
private theorem gamma_one (z : Self ho) : gamma (Alg) z 1 = k1 z := crit_num_two z

private theorem crit_num_three (z : Self ho) : (Alg).crit (num (Alg) z 3) = k0 z := by
  rw [num_three, (Alg).crit_app, (Alg).crit_fix (num (Alg) z 2) (k0 z)
    (by rw [crit_num_two]; exact k0_lt_k1 z)]

private theorem act_num_two_k1 (z : Self ho) : (Alg).act (num (Alg) z 2) (k1 z) = k2 z := by
  rw [num_two]; exact (Alg).act_app z z (k0 z)

private theorem act_num_two_k2 (z : Self ho) : (Alg).act (num (Alg) z 2) (k2 z) = k3 z := by
  rw [num_two]; exact (Alg).act_app z z (k1 z)

private theorem act_num_three_k0 (z : Self ho) : (Alg).act (num (Alg) z 3) (k0 z) = k2 z := by
  have hfix : (Alg).act (num (Alg) z 2) (k0 z) = k0 z :=
    (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [crit_num_two]; exact k0_lt_k1 z)
  rw [num_three, ← hfix, (Alg).act_app, act_num_two_k1]

private theorem crit_num_four (z : Self ho) : (Alg).crit (num (Alg) z 4) = k2 z := by
  rw [num_four, (Alg).crit_app, act_num_three_k0]

private theorem gamma_two (z : Self ho) : gamma (Alg) z 2 = k2 z := crit_num_four z

private theorem act_num_five_k0 (z : Self ho) : (Alg).act (num (Alg) z 5) (k0 z) = k1 z := by
  have hfix0 : (Alg).act (num (Alg) z 4) (k0 z) = k0 z :=
    (Alg).crit_fix (num (Alg) z 4) (k0 z)
      (by rw [crit_num_four]; exact (k0_lt_k1 z).trans (k1_lt_k2 z))
  have hfix1 : (Alg).act (num (Alg) z 4) (k1 z) = k1 z :=
    (Alg).crit_fix (num (Alg) z 4) (k1 z) (by rw [crit_num_four]; exact k1_lt_k2 z)
  rw [num_five, ← hfix0, (Alg).act_app, hfix1]

private theorem crit_num_six (z : Self ho) : (Alg).crit (num (Alg) z 6) = k1 z := by
  rw [num_six, (Alg).crit_app, act_num_five_k0]

private theorem act_num_five_k1 (z : Self ho) :
    (Alg).act (num (Alg) z 5) (k1 z) = (Alg).act (num (Alg) z 4) (k2 z) := by
  have hfix1 : (Alg).act (num (Alg) z 4) (k1 z) = k1 z :=
    (Alg).crit_fix (num (Alg) z 4) (k1 z) (by rw [crit_num_four]; exact k1_lt_k2 z)
  rw [num_five, ← hfix1, (Alg).act_app]

private theorem act_num_six_k1 (z : Self ho) :
    (Alg).act (num (Alg) z 6) (k1 z) = (Alg).act (num (Alg) z 4) (k2 z) := by
  rw [num_six, ← act_num_five_k0 z, (Alg).act_app, act_num_five_k1]

private theorem gamma_three_eq_num_four_k2 (z : Self ho) :
    gamma (Alg) z 3 = (Alg).act (num (Alg) z 4) (k2 z) := by
  have hfix : (Alg).act (num (Alg) z 6) (k0 z) = k0 z :=
    (Alg).crit_fix (num (Alg) z 6) (k0 z) (by rw [crit_num_six]; exact k0_lt_k1 z)
  change (Alg).crit (num (Alg) z 8) = _
  rw [num_eight, (Alg).crit_app, num_seven]
  change (Alg).act ((Alg).app (num (Alg) z 6) z) (k0 z) = _
  rw [← hfix, (Alg).act_app, act_num_six_k1]

private theorem gamma_three_eq_num_three_k1 (z : Self ho) :
    gamma (Alg) z 3 = (Alg).act (num (Alg) z 3) (k1 z) := by
  rw [gamma_three_eq_num_four_k2, num_four, ← act_num_three_k0 z, (Alg).act_app]

private theorem k2_lt_gamma_three (z : Self ho) : k2 z < gamma (Alg) z 3 := by
  rw [gamma_three_eq_num_four_k2, ← crit_num_four z]
  exact (Alg).crit_lt (num (Alg) z 4)

private theorem act_num_three_k2 (z : Self ho) :
    (Alg).act (num (Alg) z 3) (k2 z) = k3 z := by
  rw [num_three, ← act_num_two_k1 z, (Alg).act_app, act_num_two_k2]

private theorem gamma_three_lt_k3 (z : Self ho) : gamma (Alg) z 3 < k3 z := by
  rw [gamma_three_eq_num_three_k1, ← act_num_three_k2 z]
  exact (Alg).act_strictMono (num (Alg) z 3) (k1_lt_k2 z)

/-- Explicit multiplication table of the 6th Laver table `A_6` (`N = 64`), 1-indexed. -/
private def a6Row : ℕ → List ℕ
  | 1  => [2, 12, 14, 48, 50, 60, 62, 64]
  | 2  => [3, 12, 15, 48, 51, 60, 63, 64]
  | 3  => [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64]
  | 4  => [5, 6, 7, 8, 45, 46, 47, 48, 53, 54, 55, 56, 61, 62, 63, 64]
  | 5  => [6, 56, 62, 64]
  | 6  => [7, 56, 63, 64]
  | 7  => [8, 48, 56, 64]
  | 8  => [9, 10, 11, 12, 45, 46, 47, 48, 57, 58, 59, 60, 61, 62, 63, 64]
  | 9  => [10, 60, 62, 64]
  | 10 => [11, 60, 63, 64]
  | 11 => [12, 48, 60, 64]
  | 12 => [13, 14, 15, 16, 29, 30, 31, 32, 45, 46, 47, 48, 61, 62, 63, 64]
  | 13 => [14, 48, 62, 64]
  | 14 => [15, 48, 63, 64]
  | 15 => [16, 32, 48, 64]
  | 16 => [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
           49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]
  | 17 => [18, 28, 30, 32, 50, 60, 62, 64]
  | 18 => [19, 28, 31, 32, 51, 60, 63, 64]
  | 19 => [20, 24, 28, 32, 52, 56, 60, 64]
  | 20 => [21, 22, 23, 24, 29, 30, 31, 32, 53, 54, 55, 56, 61, 62, 63, 64]
  | 21 => [22, 56, 62, 64]
  | 22 => [23, 56, 63, 64]
  | 23 => [24, 32, 56, 64]
  | 24 => [25, 26, 27, 28, 29, 30, 31, 32, 57, 58, 59, 60, 61, 62, 63, 64]
  | 25 => [26, 60, 62, 64]
  | 26 => [27, 60, 63, 64]
  | 27 => [28, 32, 60, 64]
  | 28 => [29, 30, 31, 32, 61, 62, 63, 64]
  | 29 => [30, 32, 62, 64]
  | 30 => [31, 32, 63, 64]
  | 31 => [32, 64]
  | 32 => [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
           49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]
  | 33 => [34, 44, 46, 48, 50, 60, 62, 64]
  | 34 => [35, 44, 47, 48, 51, 60, 63, 64]
  | 35 => [36, 40, 44, 48, 52, 56, 60, 64]
  | 36 => [37, 38, 39, 40, 45, 46, 47, 48, 53, 54, 55, 56, 61, 62, 63, 64]
  | 37 => [38, 56, 62, 64]
  | 38 => [39, 56, 63, 64]
  | 39 => [40, 48, 56, 64]
  | 40 => [41, 42, 43, 44, 45, 46, 47, 48, 57, 58, 59, 60, 61, 62, 63, 64]
  | 41 => [42, 60, 62, 64]
  | 42 => [43, 60, 63, 64]
  | 43 => [44, 48, 60, 64]
  | 44 => [45, 46, 47, 48, 61, 62, 63, 64]
  | 45 => [46, 48, 62, 64]
  | 46 => [47, 48, 63, 64]
  | 47 => [48, 64]
  | 48 => [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]
  | 49 => [50, 60, 62, 64]
  | 50 => [51, 60, 63, 64]
  | 51 => [52, 56, 60, 64]
  | 52 => [53, 54, 55, 56, 61, 62, 63, 64]
  | 53 => [54, 56, 62, 64]
  | 54 => [55, 56, 63, 64]
  | 55 => [56, 64]
  | 56 => [57, 58, 59, 60, 61, 62, 63, 64]
  | 57 => [58, 60, 62, 64]
  | 58 => [59, 60, 63, 64]
  | 59 => [60, 64]
  | 60 => [61, 62, 63, 64]
  | 61 => [62, 64]
  | 62 => [63, 64]
  | 63 => [64]
  | _  => []

private def a6 (a b : ℕ) : ℕ :=
  if a = 64 then b
  else
    let r := a6Row a
    if r.length = 0 then 0 else r.getD ((b - 1) % r.length) 0

private def checkA6Row (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    let x := a6 a (b + 1)
    (a6 a (b + 2) == a6 x (a + 1)) && decide (a < x) && decide (x ≤ 64) && checkA6Row a b

private def checkA6All : ℕ → Bool
  | 0 => true
  | a + 1 => (a6 (a + 1) 1 == a + 2) && checkA6Row (a + 1) 63 && checkA6All a

private theorem checkA6All_ok : checkA6All 63 = true := by decide

private theorem checkA6Row_spec {a n b : ℕ} (h : checkA6Row a n = true) (hb : b < n) :
    a6 a (b + 2) = a6 (a6 a (b + 1)) (a + 1) ∧ a < a6 a (b + 1) ∧ a6 a (b + 1) ≤ 64 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkA6Row, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih h.2 hlt
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

private theorem checkA6All_spec {n a : ℕ} (h : checkA6All n = true) (ha0 : 0 < a) (han : a ≤ n) :
    a6 a 1 = a + 1 ∧ checkA6Row a 63 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkA6All, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.le_succ_iff.mp han with hle | rfl
    · exact ih h.2 hle
    · exact h.1

private theorem a6_eq_value :
    ∀ a b, 0 < a → a ≤ 64 → 0 < b → b ≤ 64 → a6 a b = value 64 a b := by
  have hmain : ∀ k, k < 64 → ∀ b, 0 < b → b ≤ 64 → a6 (64 - k) b = value 64 (64 - k) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk b hb hb64
      cases k with
      | zero =>
        simp only [Nat.sub_zero, a6, ↓reduceIte]
        exact ((value_source 64).top hb hb64).symm
      | succ k =>
        set a := 64 - (k + 1)
        have ha_pos : 0 < a := by omega
        have ha_lt : a < 64 := by omega
        obtain ⟨hfirst, hrow⟩ := checkA6All_spec checkA6All_ok ha_pos (by omega)
        induction b with
        | zero => omega
        | succ b ihb =>
          cases b with
          | zero =>
            rw [hfirst]
            exact ((value_source 64).first ha_pos ha_lt).symm
          | succ b =>
            obtain ⟨hrec, hgt, hle⟩ := checkA6Row_spec hrow (by omega : b < 63)
            have hprev : a6 a (b + 1) = value 64 a (b + 1) := ihb (by omega) (by omega)
            rw [hrec]
            set x := a6 a (b + 1)
            have hk' : 64 - x < k + 1 := by omega
            have hk'64 : 64 - x < 64 := by omega
            have hsub : 64 - (64 - x) = x := by omega
            have hhi := ih (64 - x) hk' hk'64 (a + 1) (by omega) (by omega)
            rw [hsub] at hhi
            rw [hhi, hprev]
            exact ((value_source 64).next ha_pos ha_lt (by omega) (by omega)).symm
  intro a b ha ha64 hb hb64
  have h := hmain (64 - a) (by omega) b hb hb64
  have hsub : 64 - (64 - a) = a := by omega
  rwa [hsub] at h

private theorem value64_of_a6 {a b c : ℕ} (ha : 0 < a) (ha' : a ≤ 64)
    (hb : 0 < b) (hb' : b ≤ 64) (heq : a6 a b = c) : value 64 a b = c :=
  (a6_eq_value a b ha ha' hb hb').symm.trans heq

/-- Local congruence for all products in `A_6` at the inclusive ceiling `γ 5`. -/
private theorem agree_mul_five (z : Self ho) {a b c : ℕ}
    (ha : 0 < a) (ha' : a ≤ 64) (hb : 0 < b) (hb' : b ≤ 64)
    (heq : a6 a b = c) :
    RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 5)
      ((Alg).app (num (Alg) z a) (num (Alg) z b)) (num (Alg) z c) := by
  rw [← value64_of_a6 ha ha' hb hb' heq]
  have hhigh : gamma (Alg) z 5 < (Alg).crit (num (Alg) z 64) := by
    change gamma (Alg) z 5 < gamma (Alg) z 6
    exact RealizeAbstractTables.strict (Alg) z (show 5 < 6 by decide)
  exact RealizeAbstractTables.table_mul (Alg) z 64 hhigh a b ha ha' hb hb'

private theorem match_mul_five (z : Self ho) {a b c : ℕ}
    (ha : 0 < a) (ha' : a ≤ 64) (hb : 0 < b) (hb' : b ≤ 64)
    (heq : a6 a b = c) {x : Set.Iio o}
    (hx : x < (Alg).crit (num (Alg) z a)) :
    RealizeAbstractRestriction.MatchAt (gamma (Alg) z 5)
      ((Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x))
      ((Alg).act (num (Alg) z c) x) := by
  have hact := (agree_mul_five z ha ha' hb hb' heq).act x
  have hfix : (Alg).act (num (Alg) z a) x = x := (Alg).crit_fix (num (Alg) z a) x hx
  have hlhs : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x =
      (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
    conv_lhs => rw [← hfix]
    exact (Alg).act_app _ _ x
  rwa [hlhs] at hact

private theorem eq_of_match_lt {α : Type*} [LinearOrder α] {γ u v : α}
    (h : RealizeAbstractRestriction.MatchAt γ u v) (hu : u < γ) : v = u :=
  (h (.inl hu.le)).symm

private theorem ge_of_match_ge {α : Type*} [LinearOrder α] {γ u v : α}
    (h : RealizeAbstractRestriction.MatchAt γ u v) (hu : γ ≤ u) : γ ≤ v := by
  by_contra! hv
  exact hv.not_ge ((h (.inr hv.le)) ▸ hu)

private theorem gamma_lt (z : Self ho) {i j : ℕ} (h : i < j) :
    gamma (Alg) z i < gamma (Alg) z j :=
  RealizeAbstractTables.strict (Alg) z h

private theorem crit_num_4 (z : Self ho) : (Alg).crit (num (Alg) z 4) = gamma (Alg) z 2 := rfl
private theorem crit_num_8 (z : Self ho) : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 := rfl
private theorem crit_num_16 (z : Self ho) : (Alg).crit (num (Alg) z 16) = gamma (Alg) z 4 := rfl
private theorem crit_num_32 (z : Self ho) : (Alg).crit (num (Alg) z 32) = gamma (Alg) z 5 := rfl

private theorem crit_num_48 (z : Self ho) :
    (Alg).crit (num (Alg) z 48) = gamma (Alg) z 4 := by
  have hag := agree_mul_five z (a := 32) (b := 16) (c := 48)
    (by omega) (by omega) (by omega) (by omega) rfl
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 32) (num (Alg) z 16)) = gamma (Alg) z 4 := by
    rw [(Alg).crit_app, crit_num_16]
    exact (Alg).crit_fix (num (Alg) z 32) (gamma (Alg) z 4) (by rw [crit_num_32]; exact gamma_lt z (by omega))
  exact (hag.crit (.inl (hcrit.le.trans (gamma_lt z (by omega)).le))).symm.trans hcrit

theorem gamma_four_eq_k3 (z : Self ho) : gamma (Alg) z 4 = k3 z := by
  have hag := agree_mul_five z (a := 1) (b := 4) (c := 48)
    (by omega) (by omega) (by omega) (by omega) rfl
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 1) (num (Alg) z 4)) = k3 z := by
    rw [(Alg).crit_app, crit_num_four, num_one]
  exact ((crit_num_48 z).symm.trans
    (hag.crit (.inr (by rw [crit_num_48]; exact (gamma_lt z (by omega)).le))).symm).trans hcrit

private theorem act_num_four_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 3) = gamma (Alg) z 4 := by
  have hag := agree_mul_five z (a := 4) (b := 8) (c := 48)
    (by omega) (by omega) (by omega) (by omega) rfl
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 4) (num (Alg) z 8)) =
      (Alg).act (num (Alg) z 4) (gamma (Alg) z 3) := by rw [(Alg).crit_app, crit_num_8]
  exact (hcrit.symm.trans
    (hag.crit (.inr (by rw [crit_num_48]; exact (gamma_lt z (by omega)).le)))).trans (crit_num_48 z)

private theorem act_num_eight_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 8) (gamma (Alg) z 3) = gamma (Alg) z 4 := by
  have hag := agree_mul_five z (a := 8) (b := 8) (c := 48)
    (by omega) (by omega) (by omega) (by omega) rfl
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 8) (num (Alg) z 8)) =
      (Alg).act (num (Alg) z 8) (gamma (Alg) z 3) := by rw [(Alg).crit_app, crit_num_8]
  exact (hcrit.symm.trans
    (hag.crit (.inr (by rw [crit_num_48]; exact (gamma_lt z (by omega)).le)))).trans (crit_num_48 z)

private theorem act_num_sixteen_gamma_four (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 4) = gamma (Alg) z 5 := by
  have hag := agree_mul_five z (a := 16) (b := 16) (c := 32)
    (by omega) (by omega) (by omega) (by omega) rfl
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 16) (num (Alg) z 16)) =
      (Alg).act (num (Alg) z 16) (gamma (Alg) z 4) := by rw [(Alg).crit_app]; rfl
  exact hcrit.symm.trans (hag.crit (.inr le_rfl))

private theorem act_num_three_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 3) = gamma (Alg) z 5 := by
  have hag := agree_mul_five z (a := 3) (b := 8) (c := 32)
    (by omega) (by omega) (by omega) (by omega) rfl
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 3) (num (Alg) z 8)) =
      (Alg).act (num (Alg) z 3) (gamma (Alg) z 3) := by rw [(Alg).crit_app]; rfl
  exact hcrit.symm.trans (hag.crit (.inr le_rfl))

private theorem act_num_twelve_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 12) (gamma (Alg) z 3) = gamma (Alg) z 5 := by
  have hag := agree_mul_five z (a := 12) (b := 8) (c := 32)
    (by omega) (by omega) (by omega) (by omega) rfl
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 12) (num (Alg) z 8)) =
      (Alg).act (num (Alg) z 12) (gamma (Alg) z 3) := by rw [(Alg).crit_app]; rfl
  exact hcrit.symm.trans (hag.crit (.inr le_rfl))

private theorem act_num_fifteen_gamma_one (z : Self ho) :
    (Alg).act (num (Alg) z 15) (gamma (Alg) z 1) = gamma (Alg) z 5 := by
  have hag := agree_mul_five z (a := 15) (b := 2) (c := 32)
    (by omega) (by omega) (by omega) (by omega) rfl
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 15) (num (Alg) z 2)) =
      (Alg).act (num (Alg) z 15) (gamma (Alg) z 1) := by rw [(Alg).crit_app]; rfl
  exact hcrit.symm.trans (hag.crit (.inr le_rfl))

private theorem crit_of_mul_five (z : Self ho) {a b c : ℕ}
    (ha : 0 < a) (ha' : a ≤ 64) (hb : 0 < b) (hb' : b ≤ 64) (heq : a6 a b = c)
    (hlt : (Alg).crit (num (Alg) z b) < (Alg).crit (num (Alg) z a))
    (hle : (Alg).crit (num (Alg) z b) ≤ gamma (Alg) z 5) :
    (Alg).crit (num (Alg) z c) = (Alg).crit (num (Alg) z b) := by
  have hag := agree_mul_five z ha ha' hb hb' heq
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z b)) =
      (Alg).crit (num (Alg) z b) := by
    rw [(Alg).crit_app]
    exact (Alg).crit_fix (num (Alg) z a) _ hlt
  exact (hag.crit (.inl (hcrit.le.trans hle))).symm.trans hcrit

private theorem crit_num_twelve (z : Self ho) : (Alg).crit (num (Alg) z 12) = gamma (Alg) z 2 := by
  have h := crit_of_mul_five z (a := 8) (b := 4) (c := 12) (by omega) (by omega) (by omega) (by omega) rfl
    (by rw [crit_num_4, crit_num_8]; exact gamma_lt z (by omega))
    (by rw [crit_num_4]; exact (gamma_lt z (by omega)).le)
  exact h.trans (crit_num_4 z)

private theorem mono_of_step {α : Type*} [Preorder α] {v : ℕ → α} {n : ℕ}
    (hstep : ∀ k < n - 1, v k < v (k + 1)) : ∀ i j, i < j → j < n → v i < v j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · exact (ih hlt (by omega)).trans (hstep j (by omega))
    · exact hstep i (by omega)

private theorem act_num_three_lt_k1 (z : Self ho) {y : Set.Iio o} (hy : y < k1 z) :
    (Alg).act (num (Alg) z 3) y = (Alg).act z ((Alg).act z y) := by
  have hfix : (Alg).act (num (Alg) z 2) y = y :=
    (Alg).crit_fix (num (Alg) z 2) y (by rw [crit_num_two]; exact hy)
  calc (Alg).act (num (Alg) z 3) y
      = (Alg).act ((Alg).app (num (Alg) z 2) z) ((Alg).act (num (Alg) z 2) y) := by
          rw [num_three, hfix]
    _ = (Alg).act (num (Alg) z 2) ((Alg).act z y) := (Alg).act_app (num (Alg) z 2) z y
    _ = (Alg).act z ((Alg).act z y) := (Alg).act_app z z y

private theorem act_z_z_lt_gamma_three (z : Self ho) {y : Set.Iio o} (hy : y < k1 z) :
    (Alg).act z ((Alg).act z y) < gamma (Alg) z 3 := by
  rw [← act_num_three_lt_k1 z hy, gamma_three_eq_num_three_k1]
  exact (Alg).act_strictMono (num (Alg) z 3) hy

/-- **Universal discontinuity at `κ₁`**: immediate 1-line corollary of `bounded_below_crit (num 4)`. -/
theorem discontinuous_at_kappa_one (z : Self ho) :
    ∃ μ : Set.Iio o, μ < k2 z ∧ ∀ y : Set.Iio o, y < k1 z → (Alg).act z y ≤ μ := by
  have h := bounded_below_crit (num (Alg) z 4)
    (by rw [crit_num_four]; exact k1_lt_k2 z)
    (fun y => (Alg).act z ⟨y.val, (show y.val < (k1 z).val from y.prop).trans (k1 z).prop⟩)
    (fun y => by rw [crit_num_four]; exact (Alg).act_strictMono z y.prop)
  obtain ⟨μ, hμ, hle⟩ := h
  rw [crit_num_four] at hμ
  exact ⟨μ, hμ, fun y hy => hle ⟨y.val, hy⟩⟩

noncomputable def mu (z : Self ho) : Set.Iio o :=
  WellFounded.min wellFounded_lt
    {μ : Set.Iio o | μ < k2 z ∧ ∀ y : Set.Iio o, y < k1 z → (Alg).act z y ≤ μ}
    (discontinuous_at_kappa_one z)

theorem mu_lt_k2 (z : Self ho) : mu z < k2 z :=
  (WellFounded.min_mem wellFounded_lt _ (discontinuous_at_kappa_one z)).1

theorem act_z_le_mu (z : Self ho) {y : Set.Iio o} (hy : y < k1 z) : (Alg).act z y ≤ mu z :=
  (WellFounded.min_mem wellFounded_lt _ (discontinuous_at_kappa_one z)).2 y hy

theorem act_z_lt_mu (z : Self ho) {y : Set.Iio o} (hy : y < k1 z) : (Alg).act z y < mu z := by
  have hpre : IsSuccPrelimit (k1 z).val := by
    rw [← crit_num_two z]; exact Strong.prelimit (num (Alg) z 2).prop
  exact ((Alg).act_strictMono z (lt_succ y.val)).trans_le
    (act_z_le_mu z (show (⟨succ y.val, (hpre.succ_lt hy).trans (k1 z).prop⟩ : Set.Iio o) < k1 z from
      hpre.succ_lt hy))

theorem lt_mu_exists (z : Self ho) {x : Set.Iio o} (hx : x < mu z) :
    ∃ y : Set.Iio o, y < k1 z ∧ x < (Alg).act z y := by
  by_contra! hall
  exact (WellFounded.min_le wellFounded_lt
    (s := {μ : Set.Iio o | μ < k2 z ∧ ∀ y : Set.Iio o, y < k1 z → (Alg).act z y ≤ μ})
    ⟨hx.trans (mu_lt_k2 z), hall⟩).not_gt hx

theorem k1_lt_mu (z : Self ho) : k1 z < mu z := act_z_lt_mu z (k0_lt_k1 z)

theorem adj_z_eq_k1_of_mem_Ico (z : Self ho) {x : Set.Iio o}
    (hlo : mu z ≤ x) (hhi : x < k2 z) : adj z x = k1 z := by
  apply le_antisymm
  · exact (adj_le_iff z x (k1 z)).mpr hhi.le
  · rw [← not_lt]; intro hlt
    exact (le_act_adj z x).not_gt ((act_z_lt_mu z hlt).trans_le hlo)

theorem gamma_three_lt_app_mu (z : Self ho) :
    gamma (Alg) z 3 < (Alg).act (num (Alg) z 2) (mu z) := by
  rw [gamma_three_eq_num_three_k1, num_three, act_app_lt_act_iff,
    adj_z_eq_k1_of_mem_Ico z le_rfl (mu_lt_k2 z), act_num_two_k1]
  exact k1_lt_k2 z

theorem act_z_lt_gamma_three_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act z x < gamma (Alg) z 3 ↔ x < mu z := by
  constructor
  · intro hlt; by_contra! hge
    have h1 : gamma (Alg) z 3 < (Alg).act (num (Alg) z 2) x :=
      (gamma_three_lt_app_mu z).trans_le (((Alg).act_strictMono (num (Alg) z 2)).monotone hge)
    exact hlt.not_ge (h1.le.trans (self_app_le z x))
  · intro hx; obtain ⟨y, hy, hxy⟩ := lt_mu_exists z hx
    exact ((Alg).act_strictMono z hxy).trans (act_z_z_lt_gamma_three z hy)

theorem act_num_two_lt_gamma_three_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 2) x < gamma (Alg) z 3 ↔ x < mu z := by
  constructor
  · intro hlt; by_contra! hge
    exact hlt.not_ge ((gamma_three_lt_app_mu z).le.trans
      (((Alg).act_strictMono (num (Alg) z 2)).monotone hge))
  · intro hx; exact (self_app_le z x).trans_lt ((act_z_lt_gamma_three_iff z x).mpr hx)

/-! ### Shifted mover `b = num 4`, `μ₄ = mu (num 4)`, and `σ = sup_{u < μ} 1(u)` -/

private theorem agree_shifted_four (z : Self ho) :
    ∀ k, 1 ≤ k → k ≤ 8 →
      RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 5)
        (num (Alg) (num (Alg) z 4) k) (num (Alg) z (4 * k)) := by
  intro k hk1 hk8
  have h2 := agree_mul_five z (a := 4) (b := 4) (c := 8) (by omega) (by omega) (by omega) (by omega) rfl
  have h3 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 5)
      (num (Alg) (num (Alg) z 4) 3) (num (Alg) z 12) :=
    (h2.right _).trans (agree_mul_five z (a := 8) (b := 4) (c := 12) (by omega) (by omega) (by omega) (by omega) rfl)
  have h4 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 5)
      (num (Alg) (num (Alg) z 4) 4) (num (Alg) z 16) :=
    (h3.right _).trans (agree_mul_five z (a := 12) (b := 4) (c := 16) (by omega) (by omega) (by omega) (by omega) rfl)
  have h5 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 5)
      (num (Alg) (num (Alg) z 4) 5) (num (Alg) z 20) :=
    (h4.right _).trans (agree_mul_five z (a := 16) (b := 4) (c := 20) (by omega) (by omega) (by omega) (by omega) rfl)
  have h6 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 5)
      (num (Alg) (num (Alg) z 4) 6) (num (Alg) z 24) :=
    (h5.right _).trans (agree_mul_five z (a := 20) (b := 4) (c := 24) (by omega) (by omega) (by omega) (by omega) rfl)
  have h7 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 5)
      (num (Alg) (num (Alg) z 4) 7) (num (Alg) z 28) :=
    (h6.right _).trans (agree_mul_five z (a := 24) (b := 4) (c := 28) (by omega) (by omega) (by omega) (by omega) rfl)
  have h8 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 5)
      (num (Alg) (num (Alg) z 4) 8) (num (Alg) z 32) :=
    (h7.right _).trans (agree_mul_five z (a := 28) (b := 4) (c := 32) (by omega) (by omega) (by omega) (by omega) rfl)
  interval_cases k
  · exact RealizeAbstractRestriction.Agree.refl _ _
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

private theorem gamma_shifted_four_three (z : Self ho) :
    gamma (Alg) (num (Alg) z 4) 3 = gamma (Alg) z 5 :=
  (agree_shifted_four z 8 (by omega) (by omega)).crit (.inr le_rfl)

/-- Discontinuity threshold `μ₄ = mu (num 4) ∈ (γ 3, γ 4)` of the shifted mover `num 4`. -/
noncomputable abbrev mu4 (z : Self ho) : Set.Iio o := mu (num (Alg) z 4)

theorem gamma_three_lt_mu4 (z : Self ho) : gamma (Alg) z 3 < mu4 z := by
  have h : k1 (num (Alg) z 4) = gamma (Alg) z 3 := by
    change (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4)) = _
    rw [crit_num_four, ← gamma_three_eq_num_four_k2]
  rw [← h]; exact k1_lt_mu (num (Alg) z 4)

theorem mu4_lt_gamma_four (z : Self ho) : mu4 z < gamma (Alg) z 4 := by
  have h : k2 (num (Alg) z 4) = gamma (Alg) z 4 := by
    change (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4))) = _
    rw [crit_num_four, ← gamma_three_eq_num_four_k2, act_num_four_gamma_three]
  rw [← h]; exact mu_lt_k2 (num (Alg) z 4)

theorem act_num_four_lt_gamma_five_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 4) x < gamma (Alg) z 5 ↔ x < mu4 z := by
  rw [← gamma_shifted_four_three z]
  exact act_z_lt_gamma_three_iff (num (Alg) z 4) x

theorem act_num_eight_lt_gamma_five_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 8) x < gamma (Alg) z 5 ↔ x < mu4 z := by
  have hmatch := (agree_shifted_four z 2 (by omega) (by omega)).act x
  rw [← act_num_two_lt_gamma_three_iff (num (Alg) z 4) x, gamma_shifted_four_three z]
  exact ⟨fun hlt => by rwa [hmatch (.inr hlt.le)], fun hlt => by rwa [← hmatch (.inl hlt.le)]⟩

theorem mu4_le_act_num_three_mu (z : Self ho) :
    mu4 z ≤ (Alg).act (num (Alg) z 3) (mu z) := by
  by_contra! hlt
  obtain ⟨y, hy, hlt_y⟩ := lt_mu_exists (num (Alg) z 4) hlt
  have hy_g3 : y < gamma (Alg) z 3 := by
    change y < (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4)) at hy
    rwa [crit_num_four, ← gamma_three_eq_num_four_k2] at hy
  have h1 : (Alg).act (num (Alg) z 4) y < (Alg).act (num (Alg) z 3) (mu z) := by
    rw [num_four, act_app_lt_act_iff, adj_z_eq_k1_of_mem_Ico z le_rfl (mu_lt_k2 z),
      ← gamma_three_eq_num_three_k1]
    exact hy_g3
  exact hlt_y.not_gt h1

theorem act_num_three_lt_mu4_of_lt_mu (z : Self ho) {x : Set.Iio o} (hx : x < mu z) :
    (Alg).act (num (Alg) z 3) x < mu4 z := by
  obtain ⟨u, hu, hxu⟩ := lt_mu_exists z hx
  have h1 : (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 3) ((Alg).act z u) :=
    (Alg).act_strictMono (num (Alg) z 3) hxu
  have h2 : (Alg).act (num (Alg) z 3) ((Alg).act z u) =
      (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 3) u) := by
    rw [num_four, (Alg).act_app]
  have h3 : (Alg).act (num (Alg) z 3) u < k1 (num (Alg) z 4) := by
    change (Alg).act (num (Alg) z 3) u < (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4))
    rw [crit_num_four, ← gamma_three_eq_num_four_k2, gamma_three_eq_num_three_k1]
    exact (Alg).act_strictMono (num (Alg) z 3) hu
  exact (h1.trans_eq h2).trans (act_z_lt_mu (num (Alg) z 4) h3)

/-- `σ = sup_{u < μ} z(u) < γ 3`: immediate 1-line corollary of `bounded_below_crit (num 8)`. -/
theorem exists_sigma_bound (z : Self ho) :
    ∃ s : Set.Iio o, s < gamma (Alg) z 3 ∧ ∀ u : Set.Iio o, u < mu z → (Alg).act z u ≤ s := by
  have h := bounded_below_crit (num (Alg) z 8)
    (show mu z < (Alg).crit (num (Alg) z 8) from (mu_lt_k2 z).trans (k2_lt_gamma_three z))
    (fun u => (Alg).act z ⟨u.val, (show u.val < (mu z).val from u.prop).trans (mu z).prop⟩)
    (fun u => (act_z_lt_gamma_three_iff z _).mpr u.prop)
  obtain ⟨s, hs, hle⟩ := h
  exact ⟨s, hs, fun u hu => hle ⟨u.val, hu⟩⟩

/-- The exact shared threshold `σ = sup_{u < μ} z(u) ∈ (κ₂, γ 3)`. -/
noncomputable def sigma (z : Self ho) : Set.Iio o :=
  WellFounded.min wellFounded_lt
    {s : Set.Iio o | s < gamma (Alg) z 3 ∧ ∀ u : Set.Iio o, u < mu z → (Alg).act z u ≤ s}
    (exists_sigma_bound z)

theorem sigma_lt_gamma_three (z : Self ho) : sigma z < gamma (Alg) z 3 :=
  (WellFounded.min_mem wellFounded_lt _ (exists_sigma_bound z)).1

theorem act_z_le_sigma (z : Self ho) {u : Set.Iio o} (hu : u < mu z) : (Alg).act z u ≤ sigma z :=
  (WellFounded.min_mem wellFounded_lt _ (exists_sigma_bound z)).2 u hu

theorem act_z_lt_sigma (z : Self ho) {u : Set.Iio o} (hu : u < mu z) : (Alg).act z u < sigma z := by
  obtain ⟨y, hy, huy⟩ := lt_mu_exists z hu
  exact ((Alg).act_strictMono z huy).trans_le (act_z_le_sigma z (act_z_lt_mu z hy))

theorem lt_sigma_exists (z : Self ho) {x : Set.Iio o} (hx : x < sigma z) :
    ∃ u : Set.Iio o, u < mu z ∧ x < (Alg).act z u := by
  by_contra! hall
  exact (WellFounded.min_le wellFounded_lt
    (s := {s : Set.Iio o | s < gamma (Alg) z 3 ∧ ∀ u : Set.Iio o, u < mu z → (Alg).act z u ≤ s})
    ⟨hx.trans (sigma_lt_gamma_three z), hall⟩).not_gt hx

theorem k2_lt_sigma (z : Self ho) : k2 z < sigma z := act_z_lt_sigma z (k1_lt_mu z)

theorem adj_z_lt_mu_iff_lt_sigma (z : Self ho) (x : Set.Iio o) :
    adj z x < mu z ↔ x < sigma z := by
  constructor
  · intro hlt; exact (le_act_adj z x).trans_lt (act_z_lt_sigma z hlt)
  · intro hlt; obtain ⟨u, hu, hxu⟩ := lt_sigma_exists z hlt
    exact ((adj_le_iff z x u).mpr hxu.le).trans_lt hu

/-- Exact threshold below `γ 5` for `num 2`: `2(x) < γ 5 ↔ x < σ`. -/
theorem act_num_two_lt_gamma_five_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 2) x < gamma (Alg) z 5 ↔ x < sigma z := by
  rw [← act_num_three_gamma_three z, num_three, act_lt_act_app_iff, ← adj_z_lt_mu_iff_lt_sigma z x]
  constructor
  · rintro (h | ⟨heq, _⟩)
    · exact (act_num_two_lt_gamma_three_iff z _).mp h
    · exfalso
      by_cases hlt : adj z x < mu z
      · exact ((act_num_two_lt_gamma_three_iff z _).mpr hlt).ne heq.symm
      · push Not at hlt
        exact ((gamma_three_lt_app_mu z).trans_le
          (((Alg).act_strictMono (num (Alg) z 2)).monotone hlt)).ne heq
  · intro h; exact Or.inl ((act_num_two_lt_gamma_three_iff z _).mpr h)

/-- Exact threshold below `γ 5` for `z`: `1(x) < γ 5 ↔ x < σ`. -/
theorem act_z_lt_gamma_five_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act z x < gamma (Alg) z 5 ↔ x < sigma z := by
  constructor
  · intro hlt
    exact (act_num_two_lt_gamma_five_iff z x).mp ((self_app_le z x).trans_lt hlt)
  · intro hx
    obtain ⟨u, hu, hxu⟩ := lt_sigma_exists z hx
    have h1 : (Alg).act z x < (Alg).act z ((Alg).act z u) := (Alg).act_strictMono z hxu
    have h2 : (Alg).act (num (Alg) z 2) ((Alg).act z u) = (Alg).act z ((Alg).act z u) :=
      (self_app_eq_iff_mem_range z _).mpr ⟨u, rfl⟩
    rw [← h2] at h1
    exact h1.trans ((act_num_two_lt_gamma_five_iff z _).mpr (act_z_lt_sigma z hu))

end LaverTableA6AndThresholds

/-! ## Section 4. Complete Cross-Rank Atlas Invariance at `n = 5` (16 Regions) -/

section AtlasInvarianceAtFive

/-- The `2^n` numeral indices `0, ..., 2^n - 1` (representing numerals `1, ..., 2^n`). -/
abbrev Letters (n : ℕ) := Fin (2 ^ n)

/-- Boolean visibility + strict-comparison signature below `γ n`. -/
abbrev Signature (n : ℕ) := (Letters n → Bool) × (Letters n → Letters n → Bool)

/-- Action of the `(a + 1)`-th numeral of `z` on `x`. -/
noncomputable def output {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n : ℕ) (a : Letters n) (x : Set.Iio o) : Set.Iio o :=
  (universeAlgebra ho).act (num (universeAlgebra ho) z (a.val + 1)) x

/-- The finite Boolean signature of `x` at stage `n`. -/
noncomputable def sig {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n : ℕ) (x : Set.Iio o) : Signature n :=
  (fun a => decide (output z n a x < gamma (universeAlgebra ho) z n),
   fun a b => decide (output z n a x < output z n b x ∧
     output z n a x < gamma (universeAlgebra ho) z n ∧
     output z n b x < gamma (universeAlgebra ho) z n))

/-- The stage-`n` signature atlas of a strong mover `z`. -/
noncomputable def Atlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n : ℕ) : Set (Signature n) :=
  Set.range (sig z n)

/-- Canonical signature built from an abstract rank profile `rk : Letters n → Option ℕ`. -/
def sigOfRank (n : ℕ) (rk : Letters n → Option ℕ) : Signature n :=
  (fun a => (rk a).isSome,
   fun a b => match rk a, rk b with
     | some r1, some r2 => decide (r1 < r2)
     | _, _ => false)

private theorem sig_eq_sigOfRank {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n K : ℕ) (x : Set.Iio o) (v : ℕ → Set.Iio o)
    (rk : Letters n → Option ℕ)
    (hv_mono : ∀ i j, i < j → j < K → v i < v j)
    (hv_lt : ∀ i, i < K → v i < gamma (universeAlgebra ho) z n)
    (hmatch : ∀ a : Letters n, match rk a with
      | none => gamma (universeAlgebra ho) z n ≤ output z n a x
      | some r => r < K ∧ output z n a x = v r) :
    sig z n x = sigOfRank n rk := by
  have hv_lt_iff : ∀ i j, i < K → j < K → (v i < v j ↔ i < j) := by
    intro i j hi hj
    constructor
    · intro h
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hij
      · exact (lt_irrefl _ h).elim
      · exact ((hv_mono j i hji hi).trans h |> lt_irrefl _).elim
    · intro hij; exact hv_mono i j hij hj
  ext a b
  · simp only [sig, sigOfRank]
    have ha := hmatch a
    cases hr : rk a with
    | none => rw [hr] at ha; simp [ha.not_gt]
    | some r => rw [hr] at ha; simp [ha.2, hv_lt r ha.1]
  · simp only [sig, sigOfRank]
    have ha := hmatch a; have hb := hmatch b
    cases hra : rk a with
    | none => rw [hra] at ha; simp [ha.not_gt]
    | some r1 =>
      rw [hra] at ha
      cases hrb : rk b with
      | none => rw [hrb] at hb; simp [hb.not_gt]
      | some r2 =>
        rw [hrb] at hb
        simp only [ha.2, hb.2, hv_lt r1 ha.1, hv_lt r2 hb.1, and_true]
        by_cases hlt : r1 < r2
        · simp [hlt, (hv_lt_iff r1 r2 ha.1 hb.1).mpr hlt]
        · simp [hlt, (hv_lt_iff r1 r2 ha.1 hb.1).not.mpr hlt]

/-! ### The 16 Canonical Rank Profiles at Stage `n = 5` -/

private def rk5_R0 : Letters 5 → Option ℕ := fun _ => some 0

private def rk5_R1 : Letters 5 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 2 = 0 then some 0
  else if m % 4 = 1 then some 1
  else if m % 8 = 3 then some 2
  else if m % 16 = 7 then some 3
  else if m = 15 then some 4
  else none

private def rk5_R2 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 => some 0
  | 1 | 2 | 9 | 10 | 17 | 18 | 25 | 26 => some 1
  | 3 | 5 | 6 | 19 | 21 | 22 => some 2
  | 7 | 11 | 13 | 14 => some 3
  | _ => none

private def rk5_R3 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 => some 0
  | 2 | 10 | 18 | 26 => some 1
  | 1 | 9 | 17 | 25 => some 2
  | 6 | 22 => some 3
  | 5 | 21 => some 4
  | 3 | 19 => some 5
  | 14 => some 6
  | 13 => some 7
  | 11 => some 8
  | 7 => some 9
  | _ => none

private def rk5_R4 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 => some 0
  | 3 | 19 => some 1
  | 2 | 18 => some 2
  | 1 | 17 => some 3
  | _ => none

private def rk5_R5a : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 1 | 2 | 3 | 12 => some 2
  | _ => none

private def rk5_R5b : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 12 => some 2
  | 1 | 2 => some 3
  | 3 => some 4
  | _ => none

private def rk5_R5c : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 2 | 12 => some 2
  | 1 => some 3
  | 3 => some 4
  | _ => none

private def rk5_R5d : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 12 => some 2
  | 2 => some 3
  | 1 => some 4
  | 3 => some 5
  | _ => none

private def rk5_R5e : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 12 => some 2
  | 3 => some 3
  | 2 => some 4
  | 1 => some 5
  | _ => none

private def rk5_R6 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 12 => some 2
  | 3 => some 3
  | _ => none

private def rk5_R7a : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 16 | 32 => some 0
  | 4 | 8 => some 1
  | _ => none

private def rk5_R7b : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 16 | 32 => some 0
  | 8 => some 1
  | 4 => some 2
  | _ => none

private def rk5_R8 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 16 | 32 => some 0
  | _ => none

private def rk5_R9 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 32 => some 0
  | _ => none

private def rk5_R10 : Letters 5 → Option ℕ := fun _ => none

/-- The canonical, mover- and rank-independent stage-5 atlas (16 pairwise-distinct signatures). -/
def canonicalAtlas5 : Finset (Signature 5) :=
  {sigOfRank 5 rk5_R0,  sigOfRank 5 rk5_R1,  sigOfRank 5 rk5_R2,  sigOfRank 5 rk5_R3,
   sigOfRank 5 rk5_R4,  sigOfRank 5 rk5_R5a, sigOfRank 5 rk5_R5b, sigOfRank 5 rk5_R5c,
   sigOfRank 5 rk5_R5d, sigOfRank 5 rk5_R5e, sigOfRank 5 rk5_R6,  sigOfRank 5 rk5_R7a,
   sigOfRank 5 rk5_R7b, sigOfRank 5 rk5_R8,  sigOfRank 5 rk5_R9,  sigOfRank 5 rk5_R10}

/-- Exact cardinality of the canonical stage-5 atlas (pure kernel `decide`, zero `native_decide`). -/
theorem canonicalAtlas5_card : canonicalAtlas5.card = 16 := by decide

/-! ### Numeral Action & Critical-Point Helpers below `γ 5` -/

section Helpers5

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem act_num_ge_self (z : Self ho) (m : ℕ) (x : Set.Iio o) :
    x ≤ (Alg).act (num (Alg) z m) x :=
  ((Alg).act_strictMono (num (Alg) z m)).le_apply

private theorem act_num_eq_of_lt_k0 (z : Self ho) {m : ℕ} (hm : 0 < m) {x : Set.Iio o}
    (hx : x < k0 z) : (Alg).act (num (Alg) z m) x = x := by
  apply (Alg).crit_fix
  have hle : k0 z ≤ (Alg).crit (num (Alg) z m) := by
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact le_rfl
      | succ m =>
        rw [RealizeAbstractTables.succ (Alg) z (by omega : 0 < m + 1), (Alg).crit_app]
        exact ((Alg).act_strictMono _).le_apply
  exact hx.trans_le hle

private noncomputable def zeroPt (z : Self ho) : Set.Iio o :=
  ⟨0, (Strong.positive z.prop).trans (k0 z).prop⟩

private theorem zeroPt_lt_k0 (z : Self ho) : zeroPt z < k0 z := Strong.positive z.prop

/-- For `x < γ 4` and `1 ≤ k ≤ 15`: `(16 + k)(x) = k(x)` if `k(x) < γ 4`, and `≥ γ 5` otherwise. -/
private theorem act_add_sixteen_lt (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk15 : k ≤ 15)
    (heq : a6 16 k = 16 + k) {x : Set.Iio o} (hx : x < gamma (Alg) z 4)
    (hkx : (Alg).act (num (Alg) z k) x < gamma (Alg) z 4) :
    (Alg).act (num (Alg) z (16 + k)) x = (Alg).act (num (Alg) z k) x := by
  have hm := match_mul_five z (a := 16) (b := k) (c := 16 + k)
    (by omega) (by omega) (by omega) (by omega) heq hx
  have hfix : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z k) x) =
      (Alg).act (num (Alg) z k) x := (Alg).crit_fix (num (Alg) z 16) _ hkx
  rw [hfix] at hm
  exact eq_of_match_lt hm (hkx.trans (gamma_lt z (by omega)))

private theorem act_add_sixteen_ge (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk15 : k ≤ 15)
    (heq : a6 16 k = 16 + k) {x : Set.Iio o} (hx : x < gamma (Alg) z 4)
    (hkx : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z k) x) :
    gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z (16 + k)) x := by
  have hm := match_mul_five z (a := 16) (b := k) (c := 16 + k)
    (by omega) (by omega) (by omega) (by omega) heq hx
  apply ge_of_match_ge hm
  rw [← act_num_sixteen_gamma_four z]
  exact ((Alg).act_strictMono (num (Alg) z 16)).monotone hkx

private theorem act_add_eight_eq (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (heq : a6 8 k = 8 + k) {x : Set.Iio o} (hx : x < gamma (Alg) z 3)
    (hkx : (Alg).act (num (Alg) z k) x < mu4 z) :
    (Alg).act (num (Alg) z (8 + k)) x =
      (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z k) x) := by
  have hm := match_mul_five z (a := 8) (b := k) (c := 8 + k)
    (by omega) (by omega) (by omega) (by omega) heq hx
  exact eq_of_match_lt hm ((act_num_eight_lt_gamma_five_iff z _).mpr hkx)

private theorem act_add_eight_ge (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (heq : a6 8 k = 8 + k) {x : Set.Iio o} (hx : x < gamma (Alg) z 3)
    (hkx : mu4 z ≤ (Alg).act (num (Alg) z k) x) :
    gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z (8 + k)) x := by
  have hm := match_mul_five z (a := 8) (b := k) (c := 8 + k)
    (by omega) (by omega) (by omega) (by omega) heq hx
  apply ge_of_match_ge hm
  by_contra! hlt
  exact hkx.not_gt ((act_num_eight_lt_gamma_five_iff z _).mp hlt)

private theorem act_add_four_eq (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (heq : a6 4 k = 4 + k) {x : Set.Iio o} (hx : x < gamma (Alg) z 2)
    (hkx : (Alg).act (num (Alg) z k) x < mu4 z) :
    (Alg).act (num (Alg) z (4 + k)) x =
      (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z k) x) := by
  have hm := match_mul_five z (a := 4) (b := k) (c := 4 + k)
    (by omega) (by omega) (by omega) (by omega) heq hx
  exact eq_of_match_lt hm ((act_num_four_lt_gamma_five_iff z _).mpr hkx)

private theorem act_add_four_ge (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (heq : a6 4 k = 4 + k) {x : Set.Iio o} (hx : x < gamma (Alg) z 2)
    (hkx : mu4 z ≤ (Alg).act (num (Alg) z k) x) :
    gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z (4 + k)) x := by
  have hm := match_mul_five z (a := 4) (b := k) (c := 4 + k)
    (by omega) (by omega) (by omega) (by omega) heq hx
  apply ge_of_match_ge hm
  by_contra! hlt
  exact hkx.not_gt ((act_num_four_lt_gamma_five_iff z _).mp hlt)

private theorem act_add_twelve_eq (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (heq : a6 12 k = 12 + k) {x : Set.Iio o} (hx : x < gamma (Alg) z 2)
    (hkx : (Alg).act (num (Alg) z k) x < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z (12 + k)) x =
      (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z k) x)) := by
  have hm1 := match_mul_five z (a := 12) (b := k) (c := 12 + k)
    (by omega) (by omega) (by omega) (by omega) heq (by rw [crit_num_twelve]; exact hx)
  have h4lt : (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z k) x) < mu4 z := by
    have h : (Alg).act (num (Alg) z k) x < k1 (num (Alg) z 4) := by
      change _ < (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4))
      rwa [crit_num_four, ← gamma_three_eq_num_four_k2]
    exact act_z_lt_mu (num (Alg) z 4) h
  have h12eq : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z k) x) =
      (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z k) x)) :=
    act_add_eight_eq z (k := 4) (by omega) (by omega) rfl hkx h4lt
  rw [h12eq] at hm1
  exact eq_of_match_lt hm1 ((act_num_eight_lt_gamma_five_iff z _).mpr h4lt)

private theorem act_add_twelve_ge (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (heq : a6 12 k = 12 + k) {x : Set.Iio o} (hx : x < gamma (Alg) z 2)
    (hkx : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z k) x) :
    gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z (12 + k)) x := by
  have hm1 := match_mul_five z (a := 12) (b := k) (c := 12 + k)
    (by omega) (by omega) (by omega) (by omega) heq (by rw [crit_num_twelve]; exact hx)
  apply ge_of_match_ge hm1
  rw [← act_num_twelve_gamma_three z]
  exact ((Alg).act_strictMono (num (Alg) z 12)).monotone hkx

/-- Every numeral `m ∈ {5,6,7,9,10,11,13,14,15,21,22,23,25,26,27,29,30,31}` is `≥ γ 5` on `[μ, o)`. -/
private theorem dead_at_mu (z : Self ho) {x : Set.Iio o} (hx : mu z ≤ x) :
    ∀ m ∈ ([5, 6, 7, 9, 10, 11, 13, 14, 15, 21, 22, 23, 25, 26, 27, 29, 30, 31] : List ℕ),
      gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z m) x := by
  have hmu_lt_g2 : mu z < gamma (Alg) z 2 := by rw [gamma_two]; exact mu_lt_k2 z
  have hmu_lt_g3 : mu z < gamma (Alg) z 3 := by rw [gamma_two] at hmu_lt_g2; exact hmu_lt_g2.trans (k2_lt_gamma_three z)
  have hmu_lt_g4 : mu z < gamma (Alg) z 4 := hmu_lt_g3.trans (gamma_lt z (by omega))
  have h3_ge : mu4 z ≤ (Alg).act (num (Alg) z 3) (mu z) := mu4_le_act_num_three_mu z
  have h3_lt_2 : (Alg).act (num (Alg) z 3) (mu z) < (Alg).act (num (Alg) z 2) (mu z) := by
    rw [num_three, act_app_lt_act_iff, adj_z_eq_k1_of_mem_Ico z le_rfl (mu_lt_k2 z), act_num_two_k1]
    exact mu_lt_k2 z
  have h2_le_1 : (Alg).act (num (Alg) z 2) (mu z) ≤ (Alg).act z (mu z) := self_app_le z (mu z)
  have h2_ge : mu4 z ≤ (Alg).act (num (Alg) z 2) (mu z) := h3_ge.trans h3_lt_2.le
  have h1_ge : mu4 z ≤ (Alg).act z (mu z) := h2_ge.trans h2_le_1
  have h3_g3 : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 3) (mu z) := (gamma_three_lt_mu4 z).le.trans h3_ge
  have h2_g3 : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 2) (mu z) := (gamma_three_lt_mu4 z).le.trans h2_ge
  have h1_g3 : gamma (Alg) z 3 ≤ (Alg).act z (mu z) := (gamma_three_lt_mu4 z).le.trans h1_ge
  have h5 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 5) (mu z) :=
    act_add_four_ge z (k := 1) (by omega) (by omega) rfl hmu_lt_g2 h1_ge
  have h6 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 6) (mu z) :=
    act_add_four_ge z (k := 2) (by omega) (by omega) rfl hmu_lt_g2 h2_ge
  have h7 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 7) (mu z) :=
    act_add_four_ge z (k := 3) (by omega) (by omega) rfl hmu_lt_g2 h3_ge
  have h9 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 9) (mu z) :=
    act_add_eight_ge z (k := 1) (by omega) (by omega) rfl hmu_lt_g3 h1_ge
  have h10 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 10) (mu z) :=
    act_add_eight_ge z (k := 2) (by omega) (by omega) rfl hmu_lt_g3 h2_ge
  have h11 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 11) (mu z) :=
    act_add_eight_ge z (k := 3) (by omega) (by omega) rfl hmu_lt_g3 h3_ge
  have h13 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 13) (mu z) :=
    act_add_twelve_ge z (k := 1) (by omega) (by omega) rfl hmu_lt_g2 h1_g3
  have h14 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 14) (mu z) :=
    act_add_twelve_ge z (k := 2) (by omega) (by omega) rfl hmu_lt_g2 h2_g3
  have h15 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 15) (mu z) :=
    act_add_twelve_ge z (k := 3) (by omega) (by omega) rfl hmu_lt_g2 h3_g3
  have h45 : gamma (Alg) z 4 ≤ gamma (Alg) z 5 := (gamma_lt z (by omega)).le
  intro m hm
  have hstep : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z m) (mu z) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h5
    · exact h6
    · exact h7
    · exact h9
    · exact h10
    · exact h11
    · exact h13
    · exact h14
    · exact h15
    · exact act_add_sixteen_ge z (k := 5) (by omega) (by omega) rfl hmu_lt_g4 (h45.trans h5)
    · exact act_add_sixteen_ge z (k := 6) (by omega) (by omega) rfl hmu_lt_g4 (h45.trans h6)
    · exact act_add_sixteen_ge z (k := 7) (by omega) (by omega) rfl hmu_lt_g4 (h45.trans h7)
    · exact act_add_sixteen_ge z (k := 9) (by omega) (by omega) rfl hmu_lt_g4 (h45.trans h9)
    · exact act_add_sixteen_ge z (k := 10) (by omega) (by omega) rfl hmu_lt_g4 (h45.trans h10)
    · exact act_add_sixteen_ge z (k := 11) (by omega) (by omega) rfl hmu_lt_g4 (h45.trans h11)
    · exact act_add_sixteen_ge z (k := 13) (by omega) (by omega) rfl hmu_lt_g4 (h45.trans h13)
    · exact act_add_sixteen_ge z (k := 14) (by omega) (by omega) rfl hmu_lt_g4 (h45.trans h14)
    · exact act_add_sixteen_ge z (k := 15) (by omega) (by omega) rfl hmu_lt_g4 (h45.trans h15)
  exact hstep.trans (((Alg).act_strictMono (num (Alg) z m)).monotone hx)

/-! ### Region Signatures `R0` through `R4` -/

private theorem sig5_R0 (z : Self ho) (x : Set.Iio o) (hx : x < gamma (Alg) z 0) :
    sig z 5 x = sigOfRank 5 rk5_R0 := by
  refine sig_eq_sigOfRank z 5 1 x (fun _ => x) rk5_R0
    (fun i j hij hj => by omega) (fun i hi => hx.trans (gamma_lt z (by omega))) ?_
  intro a
  exact ⟨by omega, act_num_eq_of_lt_k0 z (by omega) hx⟩

set_option maxHeartbeats 1600000 in
private theorem sig5_R1 (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 0 ≤ x) (hhi : x < gamma (Alg) z 1) :
    sig z 5 x = sigOfRank 5 rk5_R1 := by
  have hx_g2 : x < gamma (Alg) z 2 := hhi.trans (gamma_lt z (by omega))
  have hx_g3 : x < gamma (Alg) z 3 := hx_g2.trans (gamma_lt z (by omega))
  have hx_g4 : x < gamma (Alg) z 4 := hx_g3.trans (gamma_lt z (by omega))
  have hx_g5 : x < gamma (Alg) z 5 := hx_g4.trans (gamma_lt z (by omega))
  have hhi' : x < k1 z := by rwa [gamma_one] at hhi
  have h1_lo : gamma (Alg) z 1 ≤ (Alg).act z x := by
    rw [gamma_one]; exact ((Alg).act_strictMono z).monotone hlo
  have h1_hi : (Alg).act z x < gamma (Alg) z 2 := by
    rw [gamma_two]; exact (Alg).act_strictMono z hhi'
  have h3_eq : (Alg).act (num (Alg) z 3) x = (Alg).act z ((Alg).act z x) :=
    act_num_three_lt_k1 z hhi'
  have h3_lo : gamma (Alg) z 2 ≤ (Alg).act (num (Alg) z 3) x := by
    rw [h3_eq, gamma_two]; exact ((Alg).act_strictMono z).monotone (by rwa [gamma_one] at h1_lo)
  have h3_hi : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 3 := by
    rw [h3_eq]; exact act_z_z_lt_gamma_three z hhi'
  have h7_eq : (Alg).act (num (Alg) z 7) x =
      (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 3) x) :=
    act_add_four_eq z (k := 3) (by omega) (by omega) rfl hx_g2 (h3_hi.trans (gamma_three_lt_mu4 z))
  have h7_lo : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 7) x := by
    rw [h7_eq, gamma_three_eq_num_four_k2]; exact ((Alg).act_strictMono _).monotone (by rwa [gamma_two] at h3_lo)
  have h7_hi : (Alg).act (num (Alg) z 7) x < mu4 z := by
    rw [h7_eq]
    have h3_lt_k1b : (Alg).act (num (Alg) z 3) x < k1 (num (Alg) z 4) := by
      change _ < (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4))
      rwa [crit_num_four, ← gamma_three_eq_num_four_k2]
    exact act_z_lt_mu (num (Alg) z 4) h3_lt_k1b
  have h7_lt_g4 : (Alg).act (num (Alg) z 7) x < gamma (Alg) z 4 := h7_hi.trans (mu4_lt_gamma_four z)
  have h15_eq : (Alg).act (num (Alg) z 15) x =
      (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 7) x) := by
    rw [h7_eq]; exact act_add_twelve_eq z (k := 3) (by omega) (by omega) rfl hx_g2 h3_hi
  have h15_lo : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 15) x := by
    rw [h15_eq, ← act_num_eight_gamma_three z]; exact ((Alg).act_strictMono _).monotone h7_lo
  have h15_hi : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 5 := by
    rw [h15_eq]; exact (act_num_eight_lt_gamma_five_iff z _).mpr h7_hi
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => x
    | 1 => (Alg).act z x
    | 2 => (Alg).act (num (Alg) z 3) x
    | 3 => (Alg).act (num (Alg) z 7) x
    | _ => (Alg).act (num (Alg) z 15) x
  have h01 : v 0 < v 1 := hhi.trans_le h1_lo
  have h12lt : v 1 < v 2 := h1_hi.trans_le h3_lo
  have h23 : v 2 < v 3 := h3_hi.trans_le h7_lo
  have h34 : v 3 < v 4 := h7_lt_g4.trans_le h15_lo
  -- Basic equalities for numerals 1..15
  have h2 : (Alg).act (num (Alg) z 2) x = x := (Alg).crit_fix (num (Alg) z 2) x hhi
  have h4 : (Alg).act (num (Alg) z 4) x = x := (Alg).crit_fix (num (Alg) z 4) x (by rw [crit_num_4]; exact hx_g2)
  have h8 : (Alg).act (num (Alg) z 8) x = x := (Alg).crit_fix (num (Alg) z 8) x (by rw [crit_num_8]; exact hx_g3)
  have h12 : (Alg).act (num (Alg) z 12) x = x := (Alg).crit_fix (num (Alg) z 12) x (by rw [crit_num_twelve]; exact hx_g2)
  have h16 : (Alg).act (num (Alg) z 16) x = x := (Alg).crit_fix (num (Alg) z 16) x (by rw [crit_num_16]; exact hx_g4)
  have h32 : (Alg).act (num (Alg) z 32) x = x := (Alg).crit_fix (num (Alg) z 32) x (by rw [crit_num_32]; exact hx_g5)
  have h5 : (Alg).act (num (Alg) z 5) x = v 1 := by
    rw [act_add_four_eq z (k := 1) (by omega) (by omega) rfl hx_g2 (h1_hi.trans ((gamma_lt z (by omega)).trans (gamma_three_lt_mu4 z)))]
    exact (Alg).crit_fix (num (Alg) z 4) _ h1_hi
  have h6 : (Alg).act (num (Alg) z 6) x = x := by
    rw [act_add_four_eq z (k := 2) (by omega) (by omega) rfl hx_g2 (by rw [h2]; exact hx_g3.trans (gamma_three_lt_mu4 z)), h2]
    exact h4
  have h9 : (Alg).act (num (Alg) z 9) x = v 1 := by
    rw [act_add_eight_eq z (k := 1) (by omega) (by omega) rfl hx_g3 (h1_hi.trans ((gamma_lt z (by omega)).trans (gamma_three_lt_mu4 z)))]
    exact (Alg).crit_fix (num (Alg) z 8) ((Alg).act z x) (by rw [crit_num_8]; exact h1_hi.trans (gamma_lt z (by decide)))
  have h10 : (Alg).act (num (Alg) z 10) x = x := by
    rw [act_add_eight_eq z (k := 2) (by omega) (by omega) rfl hx_g3 (by rw [h2]; exact hx_g3.trans (gamma_three_lt_mu4 z)), h2]
    exact h8
  have h11 : (Alg).act (num (Alg) z 11) x = v 2 := by
    rw [act_add_eight_eq z (k := 3) (by omega) (by omega) rfl hx_g3 (h3_hi.trans (gamma_three_lt_mu4 z))]
    exact (Alg).crit_fix (num (Alg) z 8) ((Alg).act (num (Alg) z 3) x) (by rw [crit_num_8]; exact h3_hi)
  have h13 : (Alg).act (num (Alg) z 13) x = v 1 := by
    rw [act_add_twelve_eq z (k := 1) (by omega) (by omega) rfl hx_g2 (h1_hi.trans (gamma_lt z (by omega)))]
    rw [num_one, (Alg).crit_fix (num (Alg) z 4) _ h1_hi, (Alg).crit_fix (num (Alg) z 8) ((Alg).act z x) (by rw [crit_num_8]; exact h1_hi.trans (gamma_lt z (by decide)))]
    rfl
  have h14 : (Alg).act (num (Alg) z 14) x = x := by
    rw [act_add_twelve_eq z (k := 2) (by omega) (by omega) rfl hx_g2 (by rw [h2]; exact hx_g3), h2, h4, h8]
  refine sig_eq_sigOfRank z 5 5 x v rk5_R1
    (mono_of_step (n := 5) (fun k hk => by interval_cases k; exact h01; exact h12lt; exact h23; exact h34))
    (fun i hi => by
      interval_cases i
      · exact hx_g5
      · exact h1_hi.trans (gamma_lt z (by omega))
      · exact h3_hi.trans (gamma_lt z (by omega))
      · exact h7_lt_g4.trans (gamma_lt z (by omega))
      · exact h15_hi) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R1, output]
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h2⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h4⟩
  · exact ⟨by omega, h5⟩
  · exact ⟨by omega, h6⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h8⟩
  · exact ⟨by omega, h9⟩
  · exact ⟨by omega, h10⟩
  · exact ⟨by omega, h11⟩
  · exact ⟨by omega, h12⟩
  · exact ⟨by omega, h13⟩
  · exact ⟨by omega, h14⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h16⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 1) (by omega) (by omega) rfl hx_g4 (h1_hi.trans (gamma_lt z (by omega)))⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 2) (by omega) (by omega) rfl hx_g4 (by rw [h2]; exact hx_g4)).trans h2⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 3) (by omega) (by omega) rfl hx_g4 (h3_hi.trans (gamma_lt z (by omega)))⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 4) (by omega) (by omega) rfl hx_g4 (by rw [h4]; exact hx_g4)).trans h4⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 5) (by omega) (by omega) rfl hx_g4 (by rw [h5]; exact h1_hi.trans (gamma_lt z (by omega)))).trans h5⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 6) (by omega) (by omega) rfl hx_g4 (by rw [h6]; exact hx_g4)).trans h6⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 7) (by omega) (by omega) rfl hx_g4 h7_lt_g4⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 8) (by omega) (by omega) rfl hx_g4 (by rw [h8]; exact hx_g4)).trans h8⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 9) (by omega) (by omega) rfl hx_g4 (by rw [h9]; exact h1_hi.trans (gamma_lt z (by omega)))).trans h9⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 10) (by omega) (by omega) rfl hx_g4 (by rw [h10]; exact hx_g4)).trans h10⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 11) (by omega) (by omega) rfl hx_g4 (by rw [h11]; exact h3_hi.trans (gamma_lt z (by omega)))).trans h11⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 12) (by omega) (by omega) rfl hx_g4 (by rw [h12]; exact hx_g4)).trans h12⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 13) (by omega) (by omega) rfl hx_g4 (by rw [h13]; exact h1_hi.trans (gamma_lt z (by omega)))).trans h13⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 14) (by omega) (by omega) rfl hx_g4 (by rw [h14]; exact hx_g4)).trans h14⟩
  · exact act_add_sixteen_ge z (k := 15) (by omega) (by omega) rfl hx_g4 h15_lo
  · exact ⟨by omega, h32⟩

private theorem sig5_R2 (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 1 ≤ x) (hhi : x < mu z) (hrng : ∃ u, (Alg).act z u = x) :
    sig z 5 x = sigOfRank 5 rk5_R2 := by
  obtain ⟨u, rfl⟩ := hrng
  have hu_lo : gamma (Alg) z 0 ≤ u := by
    by_contra! hlt
    exact hlo.not_gt (by rw [(Alg).crit_fix z u hlt]; exact hlt.trans (gamma_lt z (by omega)))
  have hu_hi : u < k1 z := by
    by_contra! hge
    exact (mu_lt_k2 z).not_ge (hhi.le.trans' (((Alg).act_strictMono z).monotone hge))
  have hx_g2 : (Alg).act z u < gamma (Alg) z 2 := by rw [gamma_two]; exact hhi.trans (mu_lt_k2 z)
  have hx_g3 : (Alg).act z u < gamma (Alg) z 3 := hx_g2.trans (gamma_lt z (by omega))
  have hx_g4 : (Alg).act z u < gamma (Alg) z 4 := hx_g3.trans (gamma_lt z (by omega))
  have hx_g5 : (Alg).act z u < gamma (Alg) z 5 := hx_g4.trans (gamma_lt z (by omega))
  have h2_eq : (Alg).act (num (Alg) z 2) ((Alg).act z u) = (Alg).act z ((Alg).act z u) :=
    (self_app_eq_iff_mem_range z _).mpr ⟨u, rfl⟩
  have h1_lo : gamma (Alg) z 2 ≤ (Alg).act z ((Alg).act z u) := by
    rw [gamma_two]; exact ((Alg).act_strictMono z).monotone (by rwa [gamma_one] at hlo)
  have h1_hi : (Alg).act z ((Alg).act z u) < gamma (Alg) z 3 := (act_z_lt_gamma_three_iff z _).mpr hhi
  have h3_eq : (Alg).act (num (Alg) z 3) ((Alg).act z u) =
      (Alg).act (num (Alg) z 4) ((Alg).act z ((Alg).act z u)) := by
    rw [← act_num_three_lt_k1 z hu_hi, num_four, (Alg).act_app]
  have h3_lo : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 3) ((Alg).act z u) := by
    rw [gamma_three_eq_num_three_k1]; exact ((Alg).act_strictMono _).monotone (by rwa [gamma_one] at hlo)
  have h3_hi : (Alg).act (num (Alg) z 3) ((Alg).act z u) < mu4 z :=
    act_num_three_lt_mu4_of_lt_mu z hhi
  have h3_lt_g4 : (Alg).act (num (Alg) z 3) ((Alg).act z u) < gamma (Alg) z 4 :=
    h3_hi.trans (mu4_lt_gamma_four z)
  have h5_eq : (Alg).act (num (Alg) z 5) ((Alg).act z u) =
      (Alg).act (num (Alg) z 3) ((Alg).act z u) := by
    rw [act_add_four_eq z (k := 1) (by omega) (by omega) rfl hx_g2 (h1_hi.trans (gamma_three_lt_mu4 z)), num_one, ← h3_eq]
  have h6_eq : (Alg).act (num (Alg) z 6) ((Alg).act z u) =
      (Alg).act (num (Alg) z 3) ((Alg).act z u) := by
    rw [act_add_four_eq z (k := 2) (by omega) (by omega) rfl hx_g2 (by rw [h2_eq]; exact h1_hi.trans (gamma_three_lt_mu4 z)), h2_eq, ← h3_eq]
  have h7_eq : (Alg).act (num (Alg) z 7) ((Alg).act z u) =
      (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 3) ((Alg).act z u)) :=
    act_add_four_eq z (k := 3) (by omega) (by omega) rfl hx_g2 h3_hi
  have h7_lt_g5 : (Alg).act (num (Alg) z 7) ((Alg).act z u) < gamma (Alg) z 5 := by
    rw [h7_eq]; exact (act_num_four_lt_gamma_five_iff z _).mpr h3_hi
  have h7_lo : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 7) ((Alg).act z u) := by
    rw [h7_eq, ← act_num_four_gamma_three z]; exact ((Alg).act_strictMono _).monotone h3_lo
  have h11_eq : (Alg).act (num (Alg) z 11) ((Alg).act z u) =
      (Alg).act (num (Alg) z 7) ((Alg).act z u) := by
    rw [act_add_eight_eq z (k := 3) (by omega) (by omega) rfl hx_g3 h3_hi, h7_eq]
    have h44 : (Alg).act ((Alg).app (num (Alg) z 4) (num (Alg) z 4)) ((Alg).act (num (Alg) z 3) ((Alg).act z u)) =
        (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 3) ((Alg).act z u)) :=
      (self_app_eq_iff_mem_range (num (Alg) z 4) _).mpr ⟨(Alg).act z ((Alg).act z u), h3_eq.symm⟩
    have hm := (agree_shifted_four z 2 (by omega) (by omega)).act ((Alg).act (num (Alg) z 3) ((Alg).act z u))
    change RealizeAbstractRestriction.MatchAt (gamma (Alg) z 5)
      ((Alg).act ((Alg).app (num (Alg) z 4) (num (Alg) z 4)) ((Alg).act (num (Alg) z 3) ((Alg).act z u)))
      ((Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 3) ((Alg).act z u))) at hm
    exact (eq_of_match_lt hm (by rw [h44]; exact (act_num_four_lt_gamma_five_iff z _).mpr h3_hi)).trans h44
  have h13_eq : (Alg).act (num (Alg) z 13) ((Alg).act z u) =
      (Alg).act (num (Alg) z 7) ((Alg).act z u) := by
    rw [act_add_twelve_eq z (k := 1) (by omega) (by omega) rfl hx_g2 h1_hi, num_one, ← h3_eq,
      ← act_add_eight_eq z (k := 3) (by omega) (by omega) rfl hx_g3 h3_hi, h11_eq]
  have h14_eq : (Alg).act (num (Alg) z 14) ((Alg).act z u) =
      (Alg).act (num (Alg) z 7) ((Alg).act z u) := by
    rw [act_add_twelve_eq z (k := 2) (by omega) (by omega) rfl hx_g2 (by rw [h2_eq]; exact h1_hi), h2_eq, ← h3_eq,
      ← act_add_eight_eq z (k := 3) (by omega) (by omega) rfl hx_g3 h3_hi, h11_eq]
  have h15_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 15) ((Alg).act z u) :=
    act_add_twelve_ge z (k := 3) (by omega) (by omega) rfl hx_g2 h3_lo
  have h4 : (Alg).act (num (Alg) z 4) ((Alg).act z u) = (Alg).act z u := (Alg).crit_fix _ _ hx_g2
  have h8 : (Alg).act (num (Alg) z 8) ((Alg).act z u) = (Alg).act z u := (Alg).crit_fix _ _ hx_g3
  have h12 : (Alg).act (num (Alg) z 12) ((Alg).act z u) = (Alg).act z u :=
    (Alg).crit_fix _ _ (by rw [crit_num_twelve]; exact hx_g2)
  have h16 : (Alg).act (num (Alg) z 16) ((Alg).act z u) = (Alg).act z u := (Alg).crit_fix _ _ hx_g4
  have h32 : (Alg).act (num (Alg) z 32) ((Alg).act z u) = (Alg).act z u := (Alg).crit_fix _ _ hx_g5
  have h9 : (Alg).act (num (Alg) z 9) ((Alg).act z u) = (Alg).act z ((Alg).act z u) := by
    rw [act_add_eight_eq z (k := 1) (by omega) (by omega) rfl hx_g3 (h1_hi.trans (gamma_three_lt_mu4 z))]
    exact (Alg).crit_fix (num (Alg) z 8) _ h1_hi
  have h10 : (Alg).act (num (Alg) z 10) ((Alg).act z u) = (Alg).act z ((Alg).act z u) := by
    rw [act_add_eight_eq z (k := 2) (by omega) (by omega) rfl hx_g3 (by rw [h2_eq]; exact h1_hi.trans (gamma_three_lt_mu4 z)), h2_eq]
    exact (Alg).crit_fix (num (Alg) z 8) _ h1_hi
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => (Alg).act z u
    | 1 => (Alg).act z ((Alg).act z u)
    | 2 => (Alg).act (num (Alg) z 3) ((Alg).act z u)
    | _ => (Alg).act (num (Alg) z 7) ((Alg).act z u)
  have h01 : v 0 < v 1 := hx_g2.trans_le h1_lo
  have h12' : v 1 < v 2 := h1_hi.trans_le h3_lo
  have h23 : v 2 < v 3 := h3_lt_g4.trans_le h7_lo
  refine sig_eq_sigOfRank z 5 4 ((Alg).act z u) v rk5_R2
    (mono_of_step (n := 4) (fun k hk => by interval_cases k; exact h01; exact h12'; exact h23))
    (fun i hi => by
      interval_cases i
      · exact hx_g5
      · exact h1_hi.trans (gamma_lt z (by omega))
      · exact h3_lt_g4.trans (gamma_lt z (by omega))
      · exact h7_lt_g5) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R2, output]
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h2_eq⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h4⟩
  · exact ⟨by omega, h5_eq⟩
  · exact ⟨by omega, h6_eq⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h8⟩
  · exact ⟨by omega, h9⟩
  · exact ⟨by omega, h10⟩
  · exact ⟨by omega, h11_eq⟩
  · exact ⟨by omega, h12⟩
  · exact ⟨by omega, h13_eq⟩
  · exact ⟨by omega, h14_eq⟩
  · exact h15_ge
  · exact ⟨by omega, h16⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 1) (by omega) (by omega) rfl hx_g4 (h1_hi.trans (gamma_lt z (by omega)))⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 2) (by omega) (by omega) rfl hx_g4 (by rw [h2_eq]; exact h1_hi.trans (gamma_lt z (by omega)))).trans h2_eq⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 3) (by omega) (by omega) rfl hx_g4 h3_lt_g4⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 4) (by omega) (by omega) rfl hx_g4 (by rw [h4]; exact hx_g4)).trans h4⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 5) (by omega) (by omega) rfl hx_g4 (by rw [h5_eq]; exact h3_lt_g4)).trans h5_eq⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 6) (by omega) (by omega) rfl hx_g4 (by rw [h6_eq]; exact h3_lt_g4)).trans h6_eq⟩
  · exact act_add_sixteen_ge z (k := 7) (by omega) (by omega) rfl hx_g4 h7_lo
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 8) (by omega) (by omega) rfl hx_g4 (by rw [h8]; exact hx_g4)).trans h8⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 9) (by omega) (by omega) rfl hx_g4 (by rw [h9]; exact h1_hi.trans (gamma_lt z (by omega)))).trans h9⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 10) (by omega) (by omega) rfl hx_g4 (by rw [h10]; exact h1_hi.trans (gamma_lt z (by omega)))).trans h10⟩
  · exact act_add_sixteen_ge z (k := 11) (by omega) (by omega) rfl hx_g4 (by rw [h11_eq]; exact h7_lo)
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 12) (by omega) (by omega) rfl hx_g4 (by rw [h12]; exact hx_g4)).trans h12⟩
  · exact act_add_sixteen_ge z (k := 13) (by omega) (by omega) rfl hx_g4 (by rw [h13_eq]; exact h7_lo)
  · exact act_add_sixteen_ge z (k := 14) (by omega) (by omega) rfl hx_g4 (by rw [h14_eq]; exact h7_lo)
  · exact act_add_sixteen_ge z (k := 15) (by omega) (by omega) rfl hx_g4 ((gamma_lt z (by omega)).le.trans h15_ge)
  · exact ⟨by omega, h32⟩

private theorem sig5_R3 (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 1 ≤ x) (hhi : x < mu z) (hnrng : ¬ ∃ u, (Alg).act z u = x) :
    sig z 5 x = sigOfRank 5 rk5_R3 := by
  have hx_g2 : x < gamma (Alg) z 2 := by rw [gamma_two]; exact hhi.trans (mu_lt_k2 z)
  have hx_g3 : x < gamma (Alg) z 3 := hx_g2.trans (gamma_lt z (by omega))
  have hx_g4 : x < gamma (Alg) z 4 := hx_g3.trans (gamma_lt z (by omega))
  have hx_g5 : x < gamma (Alg) z 5 := hx_g4.trans (gamma_lt z (by omega))
  have h2_lo : gamma (Alg) z 2 ≤ (Alg).act (num (Alg) z 2) x := by
    rw [gamma_two, ← act_num_two_k1 z]; exact ((Alg).act_strictMono _).monotone (by rwa [gamma_one] at hlo)
  have h2_lt_1 : (Alg).act (num (Alg) z 2) x < (Alg).act z x :=
    (self_app_lt_iff_not_mem_range z x).mpr hnrng
  have h1_hi : (Alg).act z x < gamma (Alg) z 3 := (act_z_lt_gamma_three_iff z x).mpr hhi
  have h2_hi : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 3 := h2_lt_1.trans h1_hi
  have h6_eq : (Alg).act (num (Alg) z 6) x = (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 2) x) :=
    act_add_four_eq z (k := 2) (by omega) (by omega) rfl hx_g2 (h2_hi.trans (gamma_three_lt_mu4 z))
  have h5_eq : (Alg).act (num (Alg) z 5) x = (Alg).act (num (Alg) z 4) ((Alg).act z x) :=
    act_add_four_eq z (k := 1) (by omega) (by omega) rfl hx_g2 (h1_hi.trans (gamma_three_lt_mu4 z))
  have h6_lo : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 6) x := by
    rw [h6_eq, gamma_three_eq_num_four_k2]; exact ((Alg).act_strictMono _).monotone (by rwa [gamma_two] at h2_lo)
  have h6_lt_5 : (Alg).act (num (Alg) z 6) x < (Alg).act (num (Alg) z 5) x := by
    rw [h6_eq, h5_eq]; exact (Alg).act_strictMono _ h2_lt_1
  have hadj_lt : adj z x < k1 z := by
    obtain ⟨y, hy, hxy⟩ := lt_mu_exists z hhi
    exact ((adj_le_iff z x y).mpr hxy.le).trans_lt hy
  have hx_lt_adj : x < (Alg).act z (adj z x) :=
    lt_of_le_of_ne (le_act_adj z x) fun heq => hnrng ⟨adj z x, heq.symm⟩
  have h5_lt_3 : (Alg).act (num (Alg) z 5) x < (Alg).act (num (Alg) z 3) x := by
    rw [h5_eq, num_four, act_app_lt_act_iff, act_num_three_lt_k1 z hadj_lt]
    exact (Alg).act_strictMono z hx_lt_adj
  have h3_hi : (Alg).act (num (Alg) z 3) x < mu4 z := act_num_three_lt_mu4_of_lt_mu z hhi
  have h3_lt_g4 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 4 := h3_hi.trans (mu4_lt_gamma_four z)
  have h3_lo : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 3) x :=
    h6_lo.trans (h6_lt_5.trans h5_lt_3).le
  have h14_eq : (Alg).act (num (Alg) z 14) x = (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 6) x) := by
    rw [h6_eq]; exact act_add_twelve_eq z (k := 2) (by omega) (by omega) rfl hx_g2 h2_hi
  have h13_eq : (Alg).act (num (Alg) z 13) x = (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 5) x) := by
    rw [h5_eq]; exact act_add_twelve_eq z (k := 1) (by omega) (by omega) rfl hx_g2 h1_hi
  have h11_eq : (Alg).act (num (Alg) z 11) x = (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 3) x) :=
    act_add_eight_eq z (k := 3) (by omega) (by omega) rfl hx_g3 h3_hi
  have h7_eq : (Alg).act (num (Alg) z 7) x = (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 3) x) :=
    act_add_four_eq z (k := 3) (by omega) (by omega) rfl hx_g2 h3_hi
  have h14_lo : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 14) x := by
    rw [h14_eq, ← act_num_eight_gamma_three z]; exact ((Alg).act_strictMono _).monotone h6_lo
  have h14_lt_13 : (Alg).act (num (Alg) z 14) x < (Alg).act (num (Alg) z 13) x := by
    rw [h14_eq, h13_eq]; exact (Alg).act_strictMono _ h6_lt_5
  have h13_lt_11 : (Alg).act (num (Alg) z 13) x < (Alg).act (num (Alg) z 11) x := by
    rw [h13_eq, h11_eq]; exact (Alg).act_strictMono _ h5_lt_3
  have h3_nrng4 : ¬ ∃ v, (Alg).act (num (Alg) z 4) v = (Alg).act (num (Alg) z 3) x := by
    rintro ⟨v, hv⟩
    rw [num_four, act_app_eq_act_iff] at hv
    exact hnrng ⟨adj z x, hv.2⟩
  have h7_lt_g5 : (Alg).act (num (Alg) z 7) x < gamma (Alg) z 5 := by
    rw [h7_eq]; exact (act_num_four_lt_gamma_five_iff z _).mpr h3_hi
  have h11_lt_7 : (Alg).act (num (Alg) z 11) x < (Alg).act (num (Alg) z 7) x := by
    rw [h11_eq, h7_eq]
    have h44_lt : (Alg).act ((Alg).app (num (Alg) z 4) (num (Alg) z 4)) ((Alg).act (num (Alg) z 3) x) <
        (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 3) x) :=
      (self_app_lt_iff_not_mem_range (num (Alg) z 4) _).mpr h3_nrng4
    have hm := (agree_shifted_four z 2 (by omega) (by omega)).act ((Alg).act (num (Alg) z 3) x)
    rw [eq_of_match_lt hm (h44_lt.trans (by rwa [← h7_eq]))]
    exact h44_lt
  have h15_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 15) x :=
    act_add_twelve_ge z (k := 3) (by omega) (by omega) rfl hx_g2 h3_lo
  have h4 : (Alg).act (num (Alg) z 4) x = x := (Alg).crit_fix _ _ hx_g2
  have h8 : (Alg).act (num (Alg) z 8) x = x := (Alg).crit_fix _ _ hx_g3
  have h12 : (Alg).act (num (Alg) z 12) x = x := (Alg).crit_fix _ _ (by rw [crit_num_twelve]; exact hx_g2)
  have h16 : (Alg).act (num (Alg) z 16) x = x := (Alg).crit_fix _ _ hx_g4
  have h32 : (Alg).act (num (Alg) z 32) x = x := (Alg).crit_fix _ _ hx_g5
  have h9 : (Alg).act (num (Alg) z 9) x = (Alg).act z x := by
    rw [act_add_eight_eq z (k := 1) (by omega) (by omega) rfl hx_g3 (h1_hi.trans (gamma_three_lt_mu4 z))]
    exact (Alg).crit_fix _ _ h1_hi
  have h10 : (Alg).act (num (Alg) z 10) x = (Alg).act (num (Alg) z 2) x := by
    rw [act_add_eight_eq z (k := 2) (by omega) (by omega) rfl hx_g3 (h2_hi.trans (gamma_three_lt_mu4 z))]
    exact (Alg).crit_fix _ _ h2_hi
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => x
    | 1 => (Alg).act (num (Alg) z 2) x
    | 2 => (Alg).act z x
    | 3 => (Alg).act (num (Alg) z 6) x
    | 4 => (Alg).act (num (Alg) z 5) x
    | 5 => (Alg).act (num (Alg) z 3) x
    | 6 => (Alg).act (num (Alg) z 14) x
    | 7 => (Alg).act (num (Alg) z 13) x
    | 8 => (Alg).act (num (Alg) z 11) x
    | _ => (Alg).act (num (Alg) z 7) x
  have hstep : ∀ k < 9, v k < v (k + 1) := by
    intro k hk
    interval_cases k
    · exact hx_g2.trans_le h2_lo
    · exact h2_lt_1
    · exact h1_hi.trans_le h6_lo
    · exact h6_lt_5
    · exact h5_lt_3
    · exact h3_lt_g4.trans_le h14_lo
    · exact h14_lt_13
    · exact h13_lt_11
    · exact h11_lt_7
  have hv_mono : ∀ i j, i < j → j < 10 → v i < v j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact (ih hlt (by omega)).trans (hstep j (by omega))
      · exact hstep i (by omega)
  refine sig_eq_sigOfRank z 5 10 x v rk5_R3 hv_mono
    (fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < 10 from hi) with hlt | rfl
      · exact (hv_mono i 9 hlt (by omega)).trans h7_lt_g5
      · exact h7_lt_g5) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R3, output]
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h4⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h8⟩
  · exact ⟨by omega, h9⟩
  · exact ⟨by omega, h10⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h12⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact h15_ge
  · exact ⟨by omega, h16⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 1) (by omega) (by omega) rfl hx_g4 (h1_hi.trans (gamma_lt z (by omega)))⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 2) (by omega) (by omega) rfl hx_g4 (h2_hi.trans (gamma_lt z (by omega)))⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 3) (by omega) (by omega) rfl hx_g4 h3_lt_g4⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 4) (by omega) (by omega) rfl hx_g4 (by rw [h4]; exact hx_g4)).trans h4⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 5) (by omega) (by omega) rfl hx_g4 (h5_lt_3.trans h3_lt_g4)⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 6) (by omega) (by omega) rfl hx_g4 ((h6_lt_5.trans h5_lt_3).trans h3_lt_g4)⟩
  · exact act_add_sixteen_ge z (k := 7) (by omega) (by omega) rfl hx_g4 (h14_lo.trans (h14_lt_13.trans (h13_lt_11.trans h11_lt_7)).le)
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 8) (by omega) (by omega) rfl hx_g4 (by rw [h8]; exact hx_g4)).trans h8⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 9) (by omega) (by omega) rfl hx_g4 (by rw [h9]; exact h1_hi.trans (gamma_lt z (by omega)))).trans h9⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 10) (by omega) (by omega) rfl hx_g4 (by rw [h10]; exact h2_hi.trans (gamma_lt z (by omega)))).trans h10⟩
  · exact act_add_sixteen_ge z (k := 11) (by omega) (by omega) rfl hx_g4 (h14_lo.trans (h14_lt_13.trans h13_lt_11).le)
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 12) (by omega) (by omega) rfl hx_g4 (by rw [h12]; exact hx_g4)).trans h12⟩
  · exact act_add_sixteen_ge z (k := 13) (by omega) (by omega) rfl hx_g4 (h14_lo.trans h14_lt_13.le)
  · exact act_add_sixteen_ge z (k := 14) (by omega) (by omega) rfl hx_g4 h14_lo
  · exact act_add_sixteen_ge z (k := 15) (by omega) (by omega) rfl hx_g4 ((gamma_lt z (by omega)).le.trans h15_ge)
  · exact ⟨by omega, h32⟩

private theorem sig5_R4 (z : Self ho) (x : Set.Iio o)
    (hlo : mu z ≤ x) (hhi : x < gamma (Alg) z 2) :
    sig z 5 x = sigOfRank 5 rk5_R4 := by
  have hhi' : x < k2 z := by rwa [gamma_two] at hhi
  have hx_g3 : x < gamma (Alg) z 3 := hhi.trans (gamma_lt z (by omega))
  have hx_g4 : x < gamma (Alg) z 4 := hx_g3.trans (gamma_lt z (by omega))
  have hx_g5 : x < gamma (Alg) z 5 := hx_g4.trans (gamma_lt z (by omega))
  have h1_lt_g4 : (Alg).act z x < gamma (Alg) z 4 := by
    rw [gamma_four_eq_k3]; exact (Alg).act_strictMono z hhi'
  have hnrng : ¬ ∃ u, (Alg).act z u = x := by
    rintro ⟨u, rfl⟩
    have hu : u = k1 z := (adj_act z u).symm.trans (adj_z_eq_k1_of_mem_Ico z hlo hhi')
    rw [hu] at hhi'; exact lt_irrefl _ hhi'
  have h2_lt_1 : (Alg).act (num (Alg) z 2) x < (Alg).act z x :=
    (self_app_lt_iff_not_mem_range z x).mpr hnrng
  have h3_lt_2 : (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 2) x := by
    rw [num_three, act_app_lt_act_iff, adj_z_eq_k1_of_mem_Ico z hlo hhi', act_num_two_k1]
    exact hhi'
  have h3_lo : gamma (Alg) z 3 < (Alg).act (num (Alg) z 3) x :=
    (gamma_three_lt_mu4 z).trans_le ((mu4_le_act_num_three_mu z).trans (((Alg).act_strictMono _).monotone hlo))
  have h4 : (Alg).act (num (Alg) z 4) x = x := (Alg).crit_fix _ _ hhi
  have h8 : (Alg).act (num (Alg) z 8) x = x := (Alg).crit_fix _ _ hx_g3
  have h12 : (Alg).act (num (Alg) z 12) x = x := (Alg).crit_fix _ _ (by rw [crit_num_twelve]; exact hhi)
  have h16 : (Alg).act (num (Alg) z 16) x = x := (Alg).crit_fix _ _ hx_g4
  have h32 : (Alg).act (num (Alg) z 32) x = x := (Alg).crit_fix _ _ hx_g5
  have hdead := dead_at_mu z hlo
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => x
    | 1 => (Alg).act (num (Alg) z 3) x
    | 2 => (Alg).act (num (Alg) z 2) x
    | _ => (Alg).act z x
  have h01 : v 0 < v 1 := hx_g3.trans h3_lo
  refine sig_eq_sigOfRank z 5 4 x v rk5_R4
    (mono_of_step (n := 4) (fun k hk => by interval_cases k; exact h01; exact h3_lt_2; exact h2_lt_1))
    (fun i hi => by
      interval_cases i
      · exact hx_g5
      · exact (h3_lt_2.trans h2_lt_1).trans (h1_lt_g4.trans (gamma_lt z (by omega)))
      · exact h2_lt_1.trans (h1_lt_g4.trans (gamma_lt z (by omega)))
      · exact h1_lt_g4.trans (gamma_lt z (by omega))) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R4, output]
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h4⟩
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact ⟨by omega, h8⟩
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact ⟨by omega, h12⟩
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact ⟨by omega, h16⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 1) (by omega) (by omega) rfl hx_g4 h1_lt_g4⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 2) (by omega) (by omega) rfl hx_g4 (h2_lt_1.trans h1_lt_g4)⟩
  · exact ⟨by omega, act_add_sixteen_lt z (k := 3) (by omega) (by omega) rfl hx_g4 ((h3_lt_2.trans h2_lt_1).trans h1_lt_g4)⟩
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 4) (by omega) (by omega) rfl hx_g4 (by rw [h4]; exact hx_g4)).trans h4⟩
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 8) (by omega) (by omega) rfl hx_g4 (by rw [h8]; exact hx_g4)).trans h8⟩
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact ⟨by omega, (act_add_sixteen_lt z (k := 12) (by omega) (by omega) rfl hx_g4 (by rw [h12]; exact hx_g4)).trans h12⟩
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

/-! ### Common Helpers on `[γ 2, γ 3)` and Regions `R5a..R5e, R6, R7a..R10` -/

/-- Every numeral `m ∉ {1,2,3,4,8,12,16,20,24,32}` is `≥ γ 5` on `[γ 2, o)`. -/
private theorem dead_at_gamma_two (z : Self ho) {x : Set.Iio o} (hx : gamma (Alg) z 2 ≤ x) :
    ∀ m ∈ ([5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31] : List ℕ),
      gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z m) x := by
  have hmu_le : mu z ≤ x := (mu_lt_k2 z).le.trans (by rwa [gamma_two] at hx)
  have hdead_mu := dead_at_mu z hmu_le
  have hg2_lt_g4 : gamma (Alg) z 2 < gamma (Alg) z 4 := gamma_lt z (by omega)
  have h1_g4 : gamma (Alg) z 4 ≤ (Alg).act z (gamma (Alg) z 2) := by
    rw [gamma_four_eq_k3, gamma_two]
  have h2_g4 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 2) (gamma (Alg) z 2) := by
    rw [gamma_four_eq_k3, gamma_two, act_num_two_k2]
  have h3_g4 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) (gamma (Alg) z 2) := by
    rw [gamma_four_eq_k3, gamma_two, act_num_three_k2]
  have h12_g4 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) (gamma (Alg) z 2) := by
    have h4_g3 : (Alg).act (num (Alg) z 4) (gamma (Alg) z 2) = gamma (Alg) z 3 := by
      rw [gamma_two]; exact (gamma_three_eq_num_four_k2 z).symm
    have h12eq : (Alg).act (num (Alg) z 12) (gamma (Alg) z 2) =
        (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 4) (gamma (Alg) z 2)) :=
      act_add_eight_eq z (k := 4) (by omega) (by omega) rfl (gamma_lt z (by omega))
        (by rw [h4_g3]; exact gamma_three_lt_mu4 z)
    rw [h12eq, h4_g3, act_num_eight_gamma_three z]
  have h17 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 17) (gamma (Alg) z 2) :=
    act_add_sixteen_ge z (k := 1) (by omega) (by omega) rfl hg2_lt_g4 h1_g4
  have h18 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 18) (gamma (Alg) z 2) :=
    act_add_sixteen_ge z (k := 2) (by omega) (by omega) rfl hg2_lt_g4 h2_g4
  have h19 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 19) (gamma (Alg) z 2) :=
    act_add_sixteen_ge z (k := 3) (by omega) (by omega) rfl hg2_lt_g4 h3_g4
  have h28 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 28) (gamma (Alg) z 2) :=
    act_add_sixteen_ge z (k := 12) (by omega) (by omega) rfl hg2_lt_g4 h12_g4
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdead_mu 5 (by decide)
  · exact hdead_mu 6 (by decide)
  · exact hdead_mu 7 (by decide)
  · exact hdead_mu 9 (by decide)
  · exact hdead_mu 10 (by decide)
  · exact hdead_mu 11 (by decide)
  · exact hdead_mu 13 (by decide)
  · exact hdead_mu 14 (by decide)
  · exact hdead_mu 15 (by decide)
  · exact h17.trans (((Alg).act_strictMono _).monotone hx)
  · exact h18.trans (((Alg).act_strictMono _).monotone hx)
  · exact h19.trans (((Alg).act_strictMono _).monotone hx)
  · exact hdead_mu 21 (by decide)
  · exact hdead_mu 22 (by decide)
  · exact hdead_mu 23 (by decide)
  · exact hdead_mu 25 (by decide)
  · exact hdead_mu 26 (by decide)
  · exact hdead_mu 27 (by decide)
  · exact h28.trans (((Alg).act_strictMono _).monotone hx)
  · exact hdead_mu 29 (by decide)
  · exact hdead_mu 30 (by decide)
  · exact hdead_mu 31 (by decide)

private theorem act_num_twelve_le_two (z : Self ho) {x : Set.Iio o} (hx : x < sigma z) :
    (Alg).act (num (Alg) z 12) x ≤ (Alg).act (num (Alg) z 2) x := by
  have h2_lt : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 5 :=
    (act_num_two_lt_gamma_five_iff z x).mpr hx
  have hle : (Alg).act ((Alg).app (num (Alg) z 2) (num (Alg) z 2)) x ≤ (Alg).act (num (Alg) z 2) x :=
    self_app_le (num (Alg) z 2) x
  have hm := (agree_mul_five z (a := 2) (b := 2) (c := 12) (by omega) (by omega) (by omega) (by omega) rfl).act x
  rw [eq_of_match_lt hm (hle.trans_lt h2_lt)]
  exact hle

private theorem act_num_twelve_eq_two_iff (z : Self ho) {x : Set.Iio o} (hx : x < sigma z) :
    (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 2) x ↔
      ∃ u, (Alg).act (num (Alg) z 2) u = x := by
  have h2_lt : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 5 :=
    (act_num_two_lt_gamma_five_iff z x).mpr hx
  have hle : (Alg).act ((Alg).app (num (Alg) z 2) (num (Alg) z 2)) x ≤ (Alg).act (num (Alg) z 2) x :=
    self_app_le (num (Alg) z 2) x
  have hm := (agree_mul_five z (a := 2) (b := 2) (c := 12) (by omega) (by omega) (by omega) (by omega) rfl).act x
  rw [eq_of_match_lt hm (hle.trans_lt h2_lt)]
  exact self_app_eq_iff_mem_range (num (Alg) z 2) x

private theorem act_num_twelve_le_three (z : Self ho) {x : Set.Iio o} (hx : x < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 12) x ≤ (Alg).act (num (Alg) z 3) x := by
  have h3_lt : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]; exact (Alg).act_strictMono _ hx
  have hle : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x ≤ (Alg).act (num (Alg) z 3) x :=
    self_app_le (num (Alg) z 3) x
  have hm := (agree_mul_five z (a := 3) (b := 3) (c := 12) (by omega) (by omega) (by omega) (by omega) rfl).act x
  rw [eq_of_match_lt hm (hle.trans_lt h3_lt)]
  exact hle

private theorem act_num_twelve_eq_three_iff (z : Self ho) {x : Set.Iio o} (hx : x < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 3) x ↔
      ∃ u, (Alg).act (num (Alg) z 3) u = x := by
  have h3_lt : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]; exact (Alg).act_strictMono _ hx
  have hle : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x ≤ (Alg).act (num (Alg) z 3) x :=
    self_app_le (num (Alg) z 3) x
  have hm := (agree_mul_five z (a := 3) (b := 3) (c := 12) (by omega) (by omega) (by omega) (by omega) rfl).act x
  rw [eq_of_match_lt hm (hle.trans_lt h3_lt)]
  exact self_app_eq_iff_mem_range (num (Alg) z 3) x

/-- On `[γ 2, γ 3)`, `x ∈ range(3) ↔ ∃ w < γ 1, x = 1(1(w))`. -/
private theorem mem_range_three_iff_iter_one (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < gamma (Alg) z 3) :
    (∃ w, (Alg).act (num (Alg) z 3) w = x) ↔ ∃ w, (Alg).act z ((Alg).act z w) = x := by
  constructor
  · rintro ⟨w, rfl⟩
    have hw : w < k1 z := by
      by_contra! hge
      exact hhi.not_ge (by rw [gamma_three_eq_num_three_k1]; exact ((Alg).act_strictMono _).monotone hge)
    exact ⟨w, (act_num_three_lt_k1 z hw).symm⟩
  · rintro ⟨w, rfl⟩
    have hw : w < k1 z := by
      by_contra! hge
      have h1 : k2 z ≤ (Alg).act z w := ((Alg).act_strictMono z).monotone hge
      have h2 : k3 z ≤ (Alg).act z ((Alg).act z w) := ((Alg).act_strictMono z).monotone h1
      exact hhi.not_ge ((gamma_three_lt_k3 z).le.trans h2)
    exact ⟨w, act_num_three_lt_k1 z hw⟩

/-- Helper to package the common `[γ 2, γ 3)` numerals (`{4,8,12,16,20,24,32}` and the 22 dead ones)
    for `R5a..R5e` and `R6`. -/
private theorem band5_eval (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 8) x = x ∧
    (Alg).act (num (Alg) z 16) x = x ∧
    (Alg).act (num (Alg) z 24) x = x ∧
    (Alg).act (num (Alg) z 32) x = x ∧
    (Alg).act (num (Alg) z 20) x = (Alg).act (num (Alg) z 4) x ∧
    x < (Alg).act (num (Alg) z 4) x ∧
    (Alg).act (num (Alg) z 4) x < (Alg).act (num (Alg) z 12) x ∧
    (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by
  have hx_g4 : x < gamma (Alg) z 4 := hhi.trans (gamma_lt z (by omega))
  have hx_g5 : x < gamma (Alg) z 5 := hx_g4.trans (gamma_lt z (by omega))
  have h8 : (Alg).act (num (Alg) z 8) x = x := (Alg).crit_fix _ _ hhi
  have h16 : (Alg).act (num (Alg) z 16) x = x := (Alg).crit_fix _ _ hx_g4
  have h24 : (Alg).act (num (Alg) z 24) x = x :=
    (act_add_sixteen_lt z (k := 8) (by omega) (by omega) rfl hx_g4 (by rw [h8]; exact hx_g4)).trans h8
  have h32 : (Alg).act (num (Alg) z 32) x = x := (Alg).crit_fix _ _ hx_g5
  have h4_lo : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 4) x := by
    rw [gamma_three_eq_num_four_k2]; exact ((Alg).act_strictMono _).monotone (by rwa [gamma_two] at hlo)
  have h4_lt_mu4 : (Alg).act (num (Alg) z 4) x < mu4 z := by
    have h : x < k1 (num (Alg) z 4) := by
      change x < (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4))
      rwa [crit_num_four, ← gamma_three_eq_num_four_k2]
    exact act_z_lt_mu (num (Alg) z 4) h
  have h4_lt_g4 : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 4 := h4_lt_mu4.trans (mu4_lt_gamma_four z)
  have h20 : (Alg).act (num (Alg) z 20) x = (Alg).act (num (Alg) z 4) x :=
    act_add_sixteen_lt z (k := 4) (by omega) (by omega) rfl hx_g4 h4_lt_g4
  have h12_eq : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 4) x) :=
    act_add_eight_eq z (k := 4) (by omega) (by omega) rfl hhi h4_lt_mu4
  have h12_lo : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x := by
    rw [h12_eq, ← act_num_eight_gamma_three z]; exact ((Alg).act_strictMono _).monotone h4_lo
  have h12_lt : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by
    rw [h12_eq]; exact (act_num_eight_lt_gamma_five_iff z _).mpr h4_lt_mu4
  exact ⟨h8, h16, h24, h32, h20, hhi.trans_le h4_lo, h4_lt_g4.trans_le h12_lo, h12_lt⟩

/-- Key universal lemma on `[γ 2, σ)`: if `2(1^*(x)) ≤ x` and `x < 1(1^*(x))`, then `1(x) < 3(x)`. -/
private theorem act_z_lt_num_three_of_between (z : Self ho) {x : Set.Iio o}
    (hle : (Alg).act (num (Alg) z 2) (adj z x) ≤ x)
    (hlt : x < (Alg).act z (adj z x)) :
    (Alg).act z x < (Alg).act (num (Alg) z 3) x := by
  calc (Alg).act z x
      < (Alg).act z ((Alg).act z (adj z x)) := (Alg).act_strictMono z hlt
    _ = (Alg).act (num (Alg) z 2) ((Alg).act z (adj z x)) :=
        ((self_app_eq_iff_mem_range z _).mpr ⟨adj z x, rfl⟩).symm
    _ = (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 2) (adj z x)) := by
        rw [num_three, (Alg).act_app]
    _ ≤ (Alg).act (num (Alg) z 3) x := ((Alg).act_strictMono _).monotone hle

private theorem sig5_R5a (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z)
    (hrng : ∃ w, (Alg).act z ((Alg).act z w) = x) :
    sig z 5 x = sigOfRank 5 rk5_R5a := by
  have hx_g3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  obtain ⟨h8, h16, h24, h32, h20, h01, h12, h12_lt⟩ := band5_eval z hlo hx_g3
  have hdead := dead_at_gamma_two z hlo
  obtain ⟨w, rfl⟩ := hrng
  have h12_eq_3 : (Alg).act (num (Alg) z 12) ((Alg).act z ((Alg).act z w)) =
      (Alg).act (num (Alg) z 3) ((Alg).act z ((Alg).act z w)) :=
    (act_num_twelve_eq_three_iff z hx_g3).mpr ((mem_range_three_iff_iter_one z hlo hx_g3).mpr ⟨w, rfl⟩)
  have h12_eq_2 : (Alg).act (num (Alg) z 12) ((Alg).act z ((Alg).act z w)) =
      (Alg).act (num (Alg) z 2) ((Alg).act z ((Alg).act z w)) :=
    (act_num_twelve_eq_two_iff z hhi).mpr ⟨(Alg).act z w, (self_app_eq_iff_mem_range z _).mpr ⟨w, rfl⟩⟩
  have h2_eq_1 : (Alg).act (num (Alg) z 2) ((Alg).act z ((Alg).act z w)) =
      (Alg).act z ((Alg).act z ((Alg).act z w)) :=
    (self_app_eq_iff_mem_range z _).mpr ⟨(Alg).act z w, rfl⟩
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => (Alg).act z ((Alg).act z w)
    | 1 => (Alg).act (num (Alg) z 4) ((Alg).act z ((Alg).act z w))
    | _ => (Alg).act (num (Alg) z 12) ((Alg).act z ((Alg).act z w))
  refine sig_eq_sigOfRank z 5 3 _ v rk5_R5a
    (mono_of_step (n := 3) (fun k hk => by interval_cases k; exact h01; exact h12))
    (fun i hi => by
      interval_cases i
      · exact (h01.trans h12).trans h12_lt
      · exact h12.trans h12_lt
      · exact h12_lt) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R5a, output]
  · exact ⟨by omega, (h12_eq_2.trans h2_eq_1).symm⟩
  · exact ⟨by omega, h12_eq_2.symm⟩
  · exact ⟨by omega, h12_eq_3.symm⟩
  · exact ⟨by omega, rfl⟩
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact ⟨by omega, h8⟩
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact ⟨by omega, rfl⟩
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact ⟨by omega, h16⟩
  · exact hdead 17 (by decide)
  · exact hdead 18 (by decide)
  · exact hdead 19 (by decide)
  · exact ⟨by omega, h20⟩
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact ⟨by omega, h24⟩
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact hdead 28 (by decide)
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

private theorem sig5_R5b (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z)
    (hrng1 : ∃ u, (Alg).act z u = x)
    (hnrng2 : ¬ ∃ w, (Alg).act z ((Alg).act z w) = x) :
    sig z 5 x = sigOfRank 5 rk5_R5b := by
  have hx_g3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  obtain ⟨h8, h16, h24, h32, h20, h01, h12, _⟩ := band5_eval z hlo hx_g3
  have hdead := dead_at_gamma_two z hlo
  obtain ⟨u, rfl⟩ := hrng1
  have hu_nrng : ¬ ∃ w, (Alg).act z w = u := fun ⟨w, hw⟩ => hnrng2 ⟨w, hw ▸ rfl⟩
  have h2_eq_1 : (Alg).act (num (Alg) z 2) ((Alg).act z u) = (Alg).act z ((Alg).act z u) :=
    (self_app_eq_iff_mem_range z _).mpr ⟨u, rfl⟩
  have h12_lt_2 : (Alg).act (num (Alg) z 12) ((Alg).act z u) < (Alg).act (num (Alg) z 2) ((Alg).act z u) := by
    apply lt_of_le_of_ne (act_num_twelve_le_two z hhi)
    intro heq
    obtain ⟨v, hv⟩ := (act_num_twelve_eq_two_iff z hhi).mp heq
    rw [num_two, act_app_eq_act_iff] at hv
    exact hu_nrng ⟨adj z u, hv.2⟩
  have h2_lt_3 : (Alg).act (num (Alg) z 2) ((Alg).act z u) < (Alg).act (num (Alg) z 3) ((Alg).act z u) := by
    rw [num_three, act_lt_act_app_iff, adj_act]
    left; exact (self_app_lt_iff_not_mem_range z u).mpr hu_nrng
  have h3_lt_g5 : (Alg).act (num (Alg) z 3) ((Alg).act z u) < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]; exact (Alg).act_strictMono _ hx_g3
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => (Alg).act z u
    | 1 => (Alg).act (num (Alg) z 4) ((Alg).act z u)
    | 2 => (Alg).act (num (Alg) z 12) ((Alg).act z u)
    | 3 => (Alg).act z ((Alg).act z u)
    | _ => (Alg).act (num (Alg) z 3) ((Alg).act z u)
  have hstep : ∀ k < 4, v k < v (k + 1) := by
    intro k hk; interval_cases k
    · exact h01
    · exact h12
    · change (Alg).act (num (Alg) z 12) ((Alg).act z u) < (Alg).act z ((Alg).act z u)
      rw [← h2_eq_1]; exact h12_lt_2
    · change (Alg).act z ((Alg).act z u) < (Alg).act (num (Alg) z 3) ((Alg).act z u)
      rw [← h2_eq_1]; exact h2_lt_3
  have hv_mono : ∀ i j, i < j → j < 5 → v i < v j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact (ih hlt (by omega)).trans (hstep j (by omega))
      · exact hstep i (by omega)
  refine sig_eq_sigOfRank z 5 5 _ v rk5_R5b hv_mono
    (fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < 5 from hi) with hlt | rfl
      · exact (hv_mono i 4 hlt (by omega)).trans h3_lt_g5
      · exact h3_lt_g5) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R5b, output]
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h2_eq_1⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact ⟨by omega, h8⟩
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact ⟨by omega, rfl⟩
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact ⟨by omega, h16⟩
  · exact hdead 17 (by decide)
  · exact hdead 18 (by decide)
  · exact hdead 19 (by decide)
  · exact ⟨by omega, h20⟩
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact ⟨by omega, h24⟩
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact hdead 28 (by decide)
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

private theorem sig5_R5c (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z)
    (hrng2 : ∃ u, (Alg).act (num (Alg) z 2) u = x)
    (hnrng1 : ¬ ∃ u, (Alg).act z u = x) :
    sig z 5 x = sigOfRank 5 rk5_R5c := by
  have hx_g3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  obtain ⟨h8, h16, h24, h32, h20, h01, h12, _⟩ := band5_eval z hlo hx_g3
  have hdead := dead_at_gamma_two z hlo
  have h12_eq_2 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 2) x :=
    (act_num_twelve_eq_two_iff z hhi).mpr hrng2
  have h2_lt_1 : (Alg).act (num (Alg) z 2) x < (Alg).act z x :=
    (self_app_lt_iff_not_mem_range z x).mpr hnrng1
  obtain ⟨u, rfl⟩ := hrng2
  have h2adj_le : (Alg).act (num (Alg) z 2) (adj z ((Alg).act (num (Alg) z 2) u)) ≤
      (Alg).act (num (Alg) z 2) u := by
    have hle : adj z ((Alg).act (num (Alg) z 2) u) ≤ u := (adj_le_iff z _ u).mpr (self_app_le z u)
    exact ((Alg).act_strictMono (num (Alg) z 2)).monotone hle
  have hx_lt_1adj : (Alg).act (num (Alg) z 2) u < (Alg).act z (adj z ((Alg).act (num (Alg) z 2) u)) :=
    lt_of_le_of_ne (le_act_adj z _) fun heq => hnrng1 ⟨_, heq.symm⟩
  have h1_lt_3 : (Alg).act z ((Alg).act (num (Alg) z 2) u) < (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 2) u) :=
    act_z_lt_num_three_of_between z h2adj_le hx_lt_1adj
  have h3_lt_g5 : (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 2) u) < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]; exact (Alg).act_strictMono _ hx_g3
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => (Alg).act (num (Alg) z 2) u
    | 1 => (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 2) u)
    | 2 => (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 2) u)
    | 3 => (Alg).act z ((Alg).act (num (Alg) z 2) u)
    | _ => (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 2) u)
  have hstep : ∀ k < 4, v k < v (k + 1) := by
    intro k hk; interval_cases k
    · exact h01
    · exact h12
    · change (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 2) u) < (Alg).act z ((Alg).act (num (Alg) z 2) u)
      rw [h12_eq_2]; exact h2_lt_1
    · exact h1_lt_3
  have hv_mono : ∀ i j, i < j → j < 5 → v i < v j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact (ih hlt (by omega)).trans (hstep j (by omega))
      · exact hstep i (by omega)
  refine sig_eq_sigOfRank z 5 5 _ v rk5_R5c hv_mono
    (fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < 5 from hi) with hlt | rfl
      · exact (hv_mono i 4 hlt (by omega)).trans h3_lt_g5
      · exact h3_lt_g5) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R5c, output]
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, h12_eq_2.symm⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact ⟨by omega, h8⟩
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact ⟨by omega, rfl⟩
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact ⟨by omega, h16⟩
  · exact hdead 17 (by decide)
  · exact hdead 18 (by decide)
  · exact hdead 19 (by decide)
  · exact ⟨by omega, h20⟩
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact ⟨by omega, h24⟩
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact hdead 28 (by decide)
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

private theorem sig5_R5d (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z)
    (hnrng1 : ¬ ∃ u, (Alg).act z u = x)
    (hnrng2 : ¬ ∃ u, (Alg).act (num (Alg) z 2) u = x)
    (hge2 : (Alg).act (num (Alg) z 2) (adj z x) ≤ x) :
    sig z 5 x = sigOfRank 5 rk5_R5d := by
  have hx_g3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  obtain ⟨h8, h16, h24, h32, h20, h01, h12, _⟩ := band5_eval z hlo hx_g3
  have hdead := dead_at_gamma_two z hlo
  have h12_lt_2 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 2) x :=
    lt_of_le_of_ne (act_num_twelve_le_two z hhi) fun heq => hnrng2 ((act_num_twelve_eq_two_iff z hhi).mp heq)
  have h2_lt_1 : (Alg).act (num (Alg) z 2) x < (Alg).act z x :=
    (self_app_lt_iff_not_mem_range z x).mpr hnrng1
  have hx_lt_1adj : x < (Alg).act z (adj z x) :=
    lt_of_le_of_ne (le_act_adj z x) fun heq => hnrng1 ⟨_, heq.symm⟩
  have h1_lt_3 : (Alg).act z x < (Alg).act (num (Alg) z 3) x :=
    act_z_lt_num_three_of_between z hge2 hx_lt_1adj
  have h3_lt_g5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]; exact (Alg).act_strictMono _ hx_g3
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => x
    | 1 => (Alg).act (num (Alg) z 4) x
    | 2 => (Alg).act (num (Alg) z 12) x
    | 3 => (Alg).act (num (Alg) z 2) x
    | 4 => (Alg).act z x
    | _ => (Alg).act (num (Alg) z 3) x
  have hstep : ∀ k < 5, v k < v (k + 1) := by
    intro k hk; interval_cases k
    · exact h01
    · exact h12
    · exact h12_lt_2
    · exact h2_lt_1
    · exact h1_lt_3
  have hv_mono : ∀ i j, i < j → j < 6 → v i < v j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact (ih hlt (by omega)).trans (hstep j (by omega))
      · exact hstep i (by omega)
  refine sig_eq_sigOfRank z 5 6 x v rk5_R5d hv_mono
    (fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < 6 from hi) with hlt | rfl
      · exact (hv_mono i 5 hlt (by omega)).trans h3_lt_g5
      · exact h3_lt_g5) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R5d, output]
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact ⟨by omega, h8⟩
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact ⟨by omega, rfl⟩
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact ⟨by omega, h16⟩
  · exact hdead 17 (by decide)
  · exact hdead 18 (by decide)
  · exact hdead 19 (by decide)
  · exact ⟨by omega, h20⟩
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact ⟨by omega, h24⟩
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact hdead 28 (by decide)
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

private theorem sig5_R5e (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z)
    (hlt2 : x < (Alg).act (num (Alg) z 2) (adj z x)) :
    sig z 5 x = sigOfRank 5 rk5_R5e := by
  have hx_g3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  obtain ⟨h8, h16, h24, h32, h20, h01, h12, _⟩ := band5_eval z hlo hx_g3
  have hdead := dead_at_gamma_two z hlo
  have hnrng1 : ¬ ∃ u, (Alg).act z u = x := by
    rintro ⟨u, rfl⟩
    have h1 := hlt2.trans_le (self_app_le z (adj z ((Alg).act z u)))
    rw [adj_act] at h1; exact lt_irrefl _ h1
  have hnrng3 : ¬ ∃ u, (Alg).act (num (Alg) z 3) u = x := by
    intro h3
    obtain ⟨w, hw⟩ := (mem_range_three_iff_iter_one z hlo hx_g3).mp h3
    exact hnrng1 ⟨(Alg).act z w, hw⟩
  have h12_lt_3 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x :=
    lt_of_le_of_ne (act_num_twelve_le_three z hx_g3) fun heq =>
      hnrng3 ((act_num_twelve_eq_three_iff z hx_g3).mp heq)
  have h3_lt_2 : (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 2) x := by
    rw [num_three, act_app_lt_act_iff]; exact hlt2
  have h2_lt_1 : (Alg).act (num (Alg) z 2) x < (Alg).act z x :=
    (self_app_lt_iff_not_mem_range z x).mpr hnrng1
  have h1_lt_g5 : (Alg).act z x < gamma (Alg) z 5 := (act_z_lt_gamma_five_iff z x).mpr hhi
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => x
    | 1 => (Alg).act (num (Alg) z 4) x
    | 2 => (Alg).act (num (Alg) z 12) x
    | 3 => (Alg).act (num (Alg) z 3) x
    | 4 => (Alg).act (num (Alg) z 2) x
    | _ => (Alg).act z x
  have hstep : ∀ k < 5, v k < v (k + 1) := by
    intro k hk; interval_cases k
    · exact h01
    · exact h12
    · exact h12_lt_3
    · exact h3_lt_2
    · exact h2_lt_1
  have hv_mono : ∀ i j, i < j → j < 6 → v i < v j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact (ih hlt (by omega)).trans (hstep j (by omega))
      · exact hstep i (by omega)
  refine sig_eq_sigOfRank z 5 6 x v rk5_R5e hv_mono
    (fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < 6 from hi) with hlt | rfl
      · exact (hv_mono i 5 hlt (by omega)).trans h1_lt_g5
      · exact h1_lt_g5) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R5e, output]
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact ⟨by omega, h8⟩
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact ⟨by omega, rfl⟩
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact ⟨by omega, h16⟩
  · exact hdead 17 (by decide)
  · exact hdead 18 (by decide)
  · exact hdead 19 (by decide)
  · exact ⟨by omega, h20⟩
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact ⟨by omega, h24⟩
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact hdead 28 (by decide)
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

private theorem sig5_R6 (z : Self ho) (x : Set.Iio o)
    (hlo : sigma z ≤ x) (hhi : x < gamma (Alg) z 3) :
    sig z 5 x = sigOfRank 5 rk5_R6 := by
  have hx_g2 : gamma (Alg) z 2 ≤ x := by rw [gamma_two]; exact (k2_lt_sigma z).le.trans hlo
  obtain ⟨h8, h16, h24, h32, h20, h01, h12, _⟩ := band5_eval z hx_g2 hhi
  have hdead := dead_at_gamma_two z hx_g2
  have h1_ge : gamma (Alg) z 5 ≤ (Alg).act z x := by
    by_contra! hlt; exact hlo.not_gt ((act_z_lt_gamma_five_iff z x).mp hlt)
  have h2_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 2) x := by
    by_contra! hlt; exact hlo.not_gt ((act_num_two_lt_gamma_five_iff z x).mp hlt)
  have hnrng3 : ¬ ∃ w, (Alg).act (num (Alg) z 3) w = x := by
    rintro ⟨w, rfl⟩
    have hw : w < k1 z := by
      by_contra! hge
      exact hhi.not_ge (by rw [gamma_three_eq_num_three_k1]; exact ((Alg).act_strictMono _).monotone hge)
    have hlt_s : (Alg).act (num (Alg) z 3) w < sigma z := by
      rw [act_num_three_lt_k1 z hw]; exact act_z_lt_sigma z (act_z_lt_mu z hw)
    exact hlo.not_gt hlt_s
  have h12_lt_3 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x :=
    lt_of_le_of_ne (act_num_twelve_le_three z hhi) fun heq =>
      hnrng3 ((act_num_twelve_eq_three_iff z hhi).mp heq)
  have h3_lt_g5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]; exact (Alg).act_strictMono _ hhi
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => x
    | 1 => (Alg).act (num (Alg) z 4) x
    | 2 => (Alg).act (num (Alg) z 12) x
    | _ => (Alg).act (num (Alg) z 3) x
  refine sig_eq_sigOfRank z 5 4 x v rk5_R6
    (mono_of_step (n := 4) (fun k hk => by interval_cases k; exact h01; exact h12; exact h12_lt_3))
    (fun i hi => by
      interval_cases i
      · exact ((h01.trans h12).trans h12_lt_3).trans h3_lt_g5
      · exact (h12.trans h12_lt_3).trans h3_lt_g5
      · exact h12_lt_3.trans h3_lt_g5
      · exact h3_lt_g5) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R6, output]
  · exact h1_ge
  · exact h2_ge
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact ⟨by omega, h8⟩
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact ⟨by omega, rfl⟩
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact ⟨by omega, h16⟩
  · exact hdead 17 (by decide)
  · exact hdead 18 (by decide)
  · exact hdead 19 (by decide)
  · exact ⟨by omega, h20⟩
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact ⟨by omega, h24⟩
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact hdead 28 (by decide)
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

/-- Every numeral `m ∉ {4,8,16,32}` is `≥ γ 5` on `[γ 3, o)`. -/
private theorem dead_at_gamma_three (z : Self ho) {x : Set.Iio o} (hx : gamma (Alg) z 3 ≤ x) :
    ∀ m ∈ ([1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ),
      gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z m) x := by
  have hx_g2 : gamma (Alg) z 2 ≤ x := (gamma_lt z (by omega)).le.trans hx
  have hdead2 := dead_at_gamma_two z hx_g2
  have h3_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 3) x := by
    rw [← act_num_three_gamma_three z]; exact ((Alg).act_strictMono _).monotone hx
  have h12_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 12) x := by
    rw [← act_num_twelve_gamma_three z]; exact ((Alg).act_strictMono _).monotone hx
  have h2_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 2) x := by
    by_contra! hlt
    exact (sigma_lt_gamma_three z).not_ge (hx.trans ((act_num_two_lt_gamma_five_iff z x).mp hlt).le)
  have h1_ge : gamma (Alg) z 5 ≤ (Alg).act z x := h2_ge.trans (self_app_le z x)
  have h20_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 20) x := by
    have h := act_add_sixteen_ge z (k := 4) (by omega) (by omega) rfl (gamma_lt z (by omega))
      (act_num_four_gamma_three z).ge
    exact h.trans (((Alg).act_strictMono _).monotone hx)
  have h24_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 24) x := by
    have h := act_add_sixteen_ge z (k := 8) (by omega) (by omega) rfl (gamma_lt z (by omega))
      (act_num_eight_gamma_three z).ge
    exact h.trans (((Alg).act_strictMono _).monotone hx)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1_ge
  · exact h2_ge
  · exact h3_ge
  · exact hdead2 5 (by decide)
  · exact hdead2 6 (by decide)
  · exact hdead2 7 (by decide)
  · exact hdead2 9 (by decide)
  · exact hdead2 10 (by decide)
  · exact hdead2 11 (by decide)
  · exact h12_ge
  · exact hdead2 13 (by decide)
  · exact hdead2 14 (by decide)
  · exact hdead2 15 (by decide)
  · exact hdead2 17 (by decide)
  · exact hdead2 18 (by decide)
  · exact hdead2 19 (by decide)
  · exact h20_ge
  · exact hdead2 21 (by decide)
  · exact hdead2 22 (by decide)
  · exact hdead2 23 (by decide)
  · exact h24_ge
  · exact hdead2 25 (by decide)
  · exact hdead2 26 (by decide)
  · exact hdead2 27 (by decide)
  · exact hdead2 28 (by decide)
  · exact hdead2 29 (by decide)
  · exact hdead2 30 (by decide)
  · exact hdead2 31 (by decide)

private theorem sig5_R7a (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 3 ≤ x) (hhi : x < mu4 z) (hrng : ∃ u, (Alg).act (num (Alg) z 4) u = x) :
    sig z 5 x = sigOfRank 5 rk5_R7a := by
  have hx_g4 : x < gamma (Alg) z 4 := hhi.trans (mu4_lt_gamma_four z)
  have hx_g5 : x < gamma (Alg) z 5 := hx_g4.trans (gamma_lt z (by omega))
  have h16 : (Alg).act (num (Alg) z 16) x = x := (Alg).crit_fix _ _ hx_g4
  have h32 : (Alg).act (num (Alg) z 32) x = x := (Alg).crit_fix _ _ hx_g5
  have h4_lo : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 4) x := by
    rw [← act_num_four_gamma_three z]; exact ((Alg).act_strictMono _).monotone hlo
  have h4_lt : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 5 :=
    (act_num_four_lt_gamma_five_iff z x).mpr hhi
  have h8_eq_4 : (Alg).act (num (Alg) z 8) x = (Alg).act (num (Alg) z 4) x := by
    have h44 := (self_app_eq_iff_mem_range (num (Alg) z 4) x).mpr hrng
    have hm := (agree_shifted_four z 2 (by omega) (by omega)).act x
    change RealizeAbstractRestriction.MatchAt (gamma (Alg) z 5)
      ((Alg).act ((Alg).app (num (Alg) z 4) (num (Alg) z 4)) x)
      ((Alg).act (num (Alg) z 8) x) at hm
    exact (eq_of_match_lt hm (by rw [h44]; exact h4_lt)).trans h44
  have hdead := dead_at_gamma_three z hlo
  let v : ℕ → Set.Iio o := fun i => match i with | 0 => x | _ => (Alg).act (num (Alg) z 4) x
  refine sig_eq_sigOfRank z 5 2 x v rk5_R7a
    (mono_of_step (n := 2) (fun k hk => by interval_cases k; exact hx_g4.trans_le h4_lo))
    (fun i hi => by interval_cases i; exact hx_g5; exact h4_lt) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R7a, output]
  · exact hdead 1 (by decide)
  · exact hdead 2 (by decide)
  · exact hdead 3 (by decide)
  · exact ⟨by omega, rfl⟩
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact ⟨by omega, h8_eq_4⟩
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact hdead 12 (by decide)
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact ⟨by omega, h16⟩
  · exact hdead 17 (by decide)
  · exact hdead 18 (by decide)
  · exact hdead 19 (by decide)
  · exact hdead 20 (by decide)
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact hdead 24 (by decide)
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact hdead 28 (by decide)
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

private theorem sig5_R7b (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 3 ≤ x) (hhi : x < mu4 z) (hnrng : ¬ ∃ u, (Alg).act (num (Alg) z 4) u = x) :
    sig z 5 x = sigOfRank 5 rk5_R7b := by
  have hx_g4 : x < gamma (Alg) z 4 := hhi.trans (mu4_lt_gamma_four z)
  have hx_g5 : x < gamma (Alg) z 5 := hx_g4.trans (gamma_lt z (by omega))
  have h16 : (Alg).act (num (Alg) z 16) x = x := (Alg).crit_fix _ _ hx_g4
  have h32 : (Alg).act (num (Alg) z 32) x = x := (Alg).crit_fix _ _ hx_g5
  have h8_lo : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 8) x := by
    rw [← act_num_eight_gamma_three z]; exact ((Alg).act_strictMono _).monotone hlo
  have h4_lt : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 5 :=
    (act_num_four_lt_gamma_five_iff z x).mpr hhi
  have h8_lt_4 : (Alg).act (num (Alg) z 8) x < (Alg).act (num (Alg) z 4) x := by
    have h44_lt := (self_app_lt_iff_not_mem_range (num (Alg) z 4) x).mpr hnrng
    have hm := (agree_shifted_four z 2 (by omega) (by omega)).act x
    rw [eq_of_match_lt hm (h44_lt.trans h4_lt)]
    exact h44_lt
  have hdead := dead_at_gamma_three z hlo
  let v : ℕ → Set.Iio o := fun i =>
    match i with | 0 => x | 1 => (Alg).act (num (Alg) z 8) x | _ => (Alg).act (num (Alg) z 4) x
  have h01 : v 0 < v 1 := hx_g4.trans_le h8_lo
  refine sig_eq_sigOfRank z 5 3 x v rk5_R7b
    (mono_of_step (n := 3) (fun k hk => by interval_cases k; exact h01; exact h8_lt_4))
    (fun i hi => by
      interval_cases i
      · exact hx_g5
      · exact h8_lt_4.trans h4_lt
      · exact h4_lt) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R7b, output]
  · exact hdead 1 (by decide)
  · exact hdead 2 (by decide)
  · exact hdead 3 (by decide)
  · exact ⟨by omega, rfl⟩
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact ⟨by omega, rfl⟩
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact hdead 12 (by decide)
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact ⟨by omega, h16⟩
  · exact hdead 17 (by decide)
  · exact hdead 18 (by decide)
  · exact hdead 19 (by decide)
  · exact hdead 20 (by decide)
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact hdead 24 (by decide)
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact hdead 28 (by decide)
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

private theorem sig5_R8 (z : Self ho) (x : Set.Iio o)
    (hlo : mu4 z ≤ x) (hhi : x < gamma (Alg) z 4) :
    sig z 5 x = sigOfRank 5 rk5_R8 := by
  have hx_g3 : gamma (Alg) z 3 ≤ x := (gamma_three_lt_mu4 z).le.trans hlo
  have hx_g5 : x < gamma (Alg) z 5 := hhi.trans (gamma_lt z (by omega))
  have h16 : (Alg).act (num (Alg) z 16) x = x := (Alg).crit_fix _ _ hhi
  have h32 : (Alg).act (num (Alg) z 32) x = x := (Alg).crit_fix _ _ hx_g5
  have h4_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 4) x := by
    by_contra! hlt; exact hlo.not_gt ((act_num_four_lt_gamma_five_iff z x).mp hlt)
  have h8_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 8) x := by
    by_contra! hlt; exact hlo.not_gt ((act_num_eight_lt_gamma_five_iff z x).mp hlt)
  have hdead := dead_at_gamma_three z hx_g3
  refine sig_eq_sigOfRank z 5 1 x (fun _ => x) rk5_R8
    (fun i j hij hj => by omega) (fun i hi => hx_g5) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R8, output]
  · exact hdead 1 (by decide)
  · exact hdead 2 (by decide)
  · exact hdead 3 (by decide)
  · exact h4_ge
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact h8_ge
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact hdead 12 (by decide)
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact ⟨by omega, h16⟩
  · exact hdead 17 (by decide)
  · exact hdead 18 (by decide)
  · exact hdead 19 (by decide)
  · exact hdead 20 (by decide)
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact hdead 24 (by decide)
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact hdead 28 (by decide)
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

private theorem sig5_R9 (z : Self ho) (x : Set.Iio o)
    (hlo : gamma (Alg) z 4 ≤ x) (hhi : x < gamma (Alg) z 5) :
    sig z 5 x = sigOfRank 5 rk5_R9 := by
  have hx_g3 : gamma (Alg) z 3 ≤ x := (gamma_lt z (by omega)).le.trans hlo
  have hmu4_le : mu4 z ≤ x := (mu4_lt_gamma_four z).le.trans hlo
  have h32 : (Alg).act (num (Alg) z 32) x = x := (Alg).crit_fix _ _ hhi
  have h16_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 16) x := by
    rw [← act_num_sixteen_gamma_four z]; exact ((Alg).act_strictMono _).monotone hlo
  have h4_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 4) x := by
    by_contra! hlt; exact hmu4_le.not_gt ((act_num_four_lt_gamma_five_iff z x).mp hlt)
  have h8_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 8) x := by
    by_contra! hlt; exact hmu4_le.not_gt ((act_num_eight_lt_gamma_five_iff z x).mp hlt)
  have hdead := dead_at_gamma_three z hx_g3
  refine sig_eq_sigOfRank z 5 1 x (fun _ => x) rk5_R9
    (fun i j hij hj => by omega) (fun i hi => hhi) ?_
  intro ⟨a, ha⟩
  interval_cases a <;> simp only [rk5_R9, output]
  · exact hdead 1 (by decide)
  · exact hdead 2 (by decide)
  · exact hdead 3 (by decide)
  · exact h4_ge
  · exact hdead 5 (by decide)
  · exact hdead 6 (by decide)
  · exact hdead 7 (by decide)
  · exact h8_ge
  · exact hdead 9 (by decide)
  · exact hdead 10 (by decide)
  · exact hdead 11 (by decide)
  · exact hdead 12 (by decide)
  · exact hdead 13 (by decide)
  · exact hdead 14 (by decide)
  · exact hdead 15 (by decide)
  · exact h16_ge
  · exact hdead 17 (by decide)
  · exact hdead 18 (by decide)
  · exact hdead 19 (by decide)
  · exact hdead 20 (by decide)
  · exact hdead 21 (by decide)
  · exact hdead 22 (by decide)
  · exact hdead 23 (by decide)
  · exact hdead 24 (by decide)
  · exact hdead 25 (by decide)
  · exact hdead 26 (by decide)
  · exact hdead 27 (by decide)
  · exact hdead 28 (by decide)
  · exact hdead 29 (by decide)
  · exact hdead 30 (by decide)
  · exact hdead 31 (by decide)
  · exact ⟨by omega, h32⟩

private theorem sig5_R10 (z : Self ho) (x : Set.Iio o) (hlo : gamma (Alg) z 5 ≤ x) :
    sig z 5 x = sigOfRank 5 rk5_R10 := by
  refine sig_eq_sigOfRank z 5 0 x (fun _ => x) rk5_R10
    (fun _ _ _ h => by omega) (fun _ h => by omega) ?_
  intro a
  exact hlo.trans (act_num_ge_self z (a.val + 1) x)

/-! ### Universal Additive Witnesses for All 16 Regions -/

/-- For any strong mover `g`, `k1 g + k0 g ∈ (k1 g, mu g) \ range(g)`. -/
private theorem gap_below_mu_general (g : Self ho) :
    ∃ x : Set.Iio o, k1 g < x ∧ x < mu g ∧ ¬ ∃ u, (Alg).act g u = x := by
  have hk00 : (k0 g).val + (k0 g).val < (k1 g).val := by
    have h := add_lt_crit (num (Alg) g 2)
      (by rw [crit_num_two]; exact k0_lt_k1 g) (by rw [crit_num_two]; exact k0_lt_k1 g)
    rwa [crit_num_two] at h
  let a00 : Set.Iio o := ⟨(k0 g).val + (k0 g).val, hk00.trans (k1 g).prop⟩
  have hk11_eq : ((Alg).act g a00).val = (k1 g).val + (k1 g).val := act_add g (k0 g) (k0 g) (hk00.trans (k1 g).prop)
  have hk10_lt : (k1 g).val + (k0 g).val < ((Alg).act g a00).val := by
    rw [hk11_eq]; exact ord_add_lt_add_left (k0_lt_k1 g) (k1 g).val
  let x : Set.Iio o := ⟨(k1 g).val + (k0 g).val, hk10_lt.trans ((Alg).act g a00).prop⟩
  refine ⟨x, ?_, hk10_lt.trans (act_z_lt_mu g hk00), ?_⟩
  · change (k1 g).val < (k1 g).val + (k0 g).val
    simpa using ord_add_lt_add_left (show (0 : Ordinal.{u}) < (k0 g).val from Strong.positive g.prop) (k1 g).val
  · rintro ⟨u, hu⟩
    have hu_gt : k0 g < u := by
      by_contra! hle
      have h1 : (Alg).act g u ≤ k1 g := ((Alg).act_strictMono g).monotone hle
      rw [hu] at h1
      exact (show (k1 g).val < (k1 g).val + (k0 g).val by
        simpa using ord_add_lt_add_left (show (0 : Ordinal.{u}) < (k0 g).val from Strong.positive g.prop) (k1 g).val).not_ge h1
    let δ : Ordinal.{u} := u.val - (k0 g).val
    have hadd : (k0 g).val + δ = u.val := Ordinal.add_sub_cancel_of_le hu_gt.le
    have hδ_lt_o : δ < o := (le_add_self : δ ≤ (k0 g).val + δ).trans_lt (hadd.symm ▸ u.prop)
    have hgu : ((Alg).act g u).val = (k1 g).val + ((Alg).act g ⟨δ, hδ_lt_o⟩).val := by
      have h := act_add g (k0 g) ⟨δ, hδ_lt_o⟩ (hadd.symm ▸ u.prop)
      have heq : (⟨(k0 g).val + δ, hadd.symm ▸ u.prop⟩ : Set.Iio o) = u := Subtype.ext hadd
      rwa [heq] at h
    rw [hu] at hgu
    change (k1 g).val + (k0 g).val = (k1 g).val + ((Alg).act g ⟨δ, hδ_lt_o⟩).val at hgu
    have hgd : ((Alg).act g ⟨δ, hδ_lt_o⟩).val = (k0 g).val :=
      ord_add_left_cancel (k1 g).val hgu.symm
    by_cases hδ : (⟨δ, hδ_lt_o⟩ : Set.Iio o) < k0 g
    · have hfix := (Alg).crit_fix g ⟨δ, hδ_lt_o⟩ hδ
      rw [hfix] at hgd; exact hδ.ne (Subtype.ext hgd)
    · push Not at hδ
      have hge : (k1 g).val ≤ ((Alg).act g ⟨δ, hδ_lt_o⟩).val := ((Alg).act_strictMono g).monotone hδ
      rw [hgd] at hge; exact (k0_lt_k1 g).not_ge hge

/-- Explicit additive witnesses for `R5b`, `R5c`, `R5d`, `R5e`. -/
private theorem witnesses_R5 (z : Self ho) :
    (∃ x, gamma (Alg) z 2 ≤ x ∧ x < sigma z ∧ (∃ u, (Alg).act z u = x) ∧
          ¬ ∃ w, (Alg).act z ((Alg).act z w) = x) ∧
    (∃ x, gamma (Alg) z 2 ≤ x ∧ x < sigma z ∧ (∃ u, (Alg).act (num (Alg) z 2) u = x) ∧
          ¬ ∃ u, (Alg).act z u = x) ∧
    (∃ x, gamma (Alg) z 2 ≤ x ∧ x < sigma z ∧ (¬ ∃ u, (Alg).act z u = x) ∧
          (¬ ∃ u, (Alg).act (num (Alg) z 2) u = x) ∧
          (Alg).act (num (Alg) z 2) (adj z x) ≤ x) ∧
    (∃ x, gamma (Alg) z 2 ≤ x ∧ x < sigma z ∧
          x < (Alg).act (num (Alg) z 2) (adj z x)) := by
  have h0pos : (0 : Ordinal.{u}) < (k0 z).val := Strong.positive z.prop
  have hk00 : (k0 z).val + (k0 z).val < (k1 z).val := by
    have h := add_lt_crit (num (Alg) z 2)
      (by rw [crit_num_two]; exact k0_lt_k1 z) (by rw [crit_num_two]; exact k0_lt_k1 z)
    rwa [crit_num_two] at h
  have hk11_lt_mu : (k1 z).val + (k1 z).val < (mu z).val := by
    let a00 : Set.Iio o := ⟨(k0 z).val + (k0 z).val, hk00.trans (k1 z).prop⟩
    have h := act_add z (k0 z) (k0 z) (hk00.trans (k1 z).prop)
    rw [← h]; exact act_z_lt_mu z hk00
  have hk11_lt_o : (k1 z).val + (k1 z).val < o := hk11_lt_mu.trans (mu z).prop
  let a11 : Set.Iio o := ⟨(k1 z).val + (k1 z).val, hk11_lt_o⟩
  have hk22_eq : ((Alg).act z a11).val = (k2 z).val + (k2 z).val := act_add z (k1 z) (k1 z) hk11_lt_o
  have hk22_lt_s : (k2 z).val + (k2 z).val < (sigma z).val := by
    rw [← hk22_eq]; exact act_z_lt_sigma z hk11_lt_mu
  have hk22_lt_o : (k2 z).val + (k2 z).val < o := hk22_lt_s.trans (sigma z).prop
  -- Helper: any u = k1 + δ with δ < k1 has 2(u) = k2 + δ
  have h2_k1_add : ∀ (δ : Set.Iio o) (hδ : δ < k1 z),
      ((Alg).act (num (Alg) z 2) ⟨(k1 z).val + δ.val,
        ((ord_add_lt_add_left hδ (k1 z).val).trans hk11_lt_o)⟩).val =
        (k2 z).val + δ.val := by
    intro δ hδ
    have h := act_add (num (Alg) z 2) (k1 z) δ ((ord_add_lt_add_left hδ (k1 z).val).trans hk11_lt_o)
    rw [act_num_two_k1 z, (Alg).crit_fix (num (Alg) z 2) δ (by rw [crit_num_two]; exact hδ)] at h
    exact h
  -- Witness R5b: x = 1(g) where g ∈ (k1, mu) \ range(1)
  have hw5b : ∃ x, gamma (Alg) z 2 ≤ x ∧ x < sigma z ∧ (∃ u, (Alg).act z u = x) ∧
      ¬ ∃ w, (Alg).act z ((Alg).act z w) = x := by
    obtain ⟨g, hg1, hgmu, hgnrng⟩ := gap_below_mu_general z
    refine ⟨(Alg).act z g, by rw [gamma_two]; exact ((Alg).act_strictMono z).monotone hg1.le,
      act_z_lt_sigma z hgmu, ⟨g, rfl⟩, ?_⟩
    rintro ⟨w, hw⟩
    exact hgnrng ⟨w, ((Alg).act_strictMono z).injective hw⟩
  -- Witness R5c: x = k2 + k0 = 2(k1 + k0)
  have hk10_lt_k11 : (k1 z).val + (k0 z).val < (k1 z).val + (k1 z).val :=
    ord_add_lt_add_left (k0_lt_k1 z) (k1 z).val
  let a10 : Set.Iio o := ⟨(k1 z).val + (k0 z).val, hk10_lt_k11.trans hk11_lt_o⟩
  have h1_a10 : ((Alg).act z a10).val = (k2 z).val + (k1 z).val :=
    act_add z (k1 z) (k0 z) (hk10_lt_k11.trans hk11_lt_o)
  have h2_a10 : ((Alg).act (num (Alg) z 2) a10).val = (k2 z).val + (k0 z).val :=
    h2_k1_add (k0 z) (k0_lt_k1 z)
  have hw5c : ∃ x, gamma (Alg) z 2 ≤ x ∧ x < sigma z ∧ (∃ u, (Alg).act (num (Alg) z 2) u = x) ∧
      ¬ ∃ u, (Alg).act z u = x := by
    let x := (Alg).act (num (Alg) z 2) a10
    have hx_lo : gamma (Alg) z 2 ≤ x := by
      rw [gamma_two]; change (k2 z).val ≤ x.val; rw [h2_a10]; exact le_self_add
    have hx_hi : x < sigma z := by
      have h1 : x < (Alg).act z a10 := by
        change x.val < ((Alg).act z a10).val; rw [h2_a10, h1_a10]
        exact ord_add_lt_add_left (k0_lt_k1 z) (k2 z).val
      exact h1.trans (act_z_lt_sigma z (hk10_lt_k11.trans hk11_lt_mu))
    refine ⟨x, hx_lo, hx_hi, ⟨a10, rfl⟩, ?_⟩
    rintro ⟨u, hu⟩
    have hu_gt : k1 z < u := by
      by_contra! hle
      have h1 : ((Alg).act z u).val ≤ (k2 z).val := ((Alg).act_strictMono z).monotone hle
      rw [hu, h2_a10] at h1
      exact (show (k2 z).val < (k2 z).val + (k0 z).val by simpa using ord_add_lt_add_left h0pos (k2 z).val).not_ge h1
    let δ := u.val - (k1 z).val
    have hadd : (k1 z).val + δ = u.val := Ordinal.add_sub_cancel_of_le hu_gt.le
    have hδo : δ < o := le_add_self.trans_lt (hadd.symm ▸ u.prop)
    have hgu : ((Alg).act z u).val = (k2 z).val + ((Alg).act z ⟨δ, hδo⟩).val := by
      have h := act_add z (k1 z) ⟨δ, hδo⟩ (hadd.symm ▸ u.prop)
      have heq : (⟨(k1 z).val + δ, hadd.symm ▸ u.prop⟩ : Set.Iio o) = u := Subtype.ext hadd
      rwa [heq] at h
    rw [hu, h2_a10] at hgu
    have hgd : ((Alg).act z ⟨δ, hδo⟩).val = (k0 z).val := ord_add_left_cancel (k2 z).val hgu.symm
    by_cases hδ : (⟨δ, hδo⟩ : Set.Iio o) < k0 z
    · rw [(Alg).crit_fix z ⟨δ, hδo⟩ hδ] at hgd; exact hδ.ne (Subtype.ext hgd)
    · push Not at hδ
      have hge : (k1 z).val ≤ ((Alg).act z ⟨δ, hδo⟩).val := ((Alg).act_strictMono z).monotone hδ
      rw [hgd] at hge; exact (k0_lt_k1 z).not_ge hge
  -- Witness R5d: x = k2 + k1 + k0
  have hk210_lt_k22 : ((k2 z).val + (k1 z).val) + (k0 z).val < (k2 z).val + (k2 z).val := by
    rw [add_assoc]
    exact ord_add_lt_add_left (by
      have h := add_lt_crit (num (Alg) z 4) (by rw [crit_num_four]; exact k1_lt_k2 z)
        (by rw [crit_num_four]; exact (k0_lt_k1 z).trans (k1_lt_k2 z))
      rwa [crit_num_four] at h) (k2 z).val
  have hw5d : ∃ x, gamma (Alg) z 2 ≤ x ∧ x < sigma z ∧ (¬ ∃ u, (Alg).act z u = x) ∧
      (¬ ∃ u, (Alg).act (num (Alg) z 2) u = x) ∧
      (Alg).act (num (Alg) z 2) (adj z x) ≤ x := by
    let x : Set.Iio o := ⟨((k2 z).val + (k1 z).val) + (k0 z).val, hk210_lt_k22.trans hk22_lt_o⟩
    have hx_lo : gamma (Alg) z 2 ≤ x := by
      rw [gamma_two]; change (k2 z).val ≤ ((k2 z).val + (k1 z).val) + (k0 z).val
      exact le_self_add.trans le_self_add
    have hx_hi : x < sigma z := hk210_lt_k22.trans hk22_lt_s
    have hk100_lt : ((k1 z).val + (k0 z).val) + (k0 z).val < (k1 z).val + (k1 z).val := by
      rw [add_assoc]; exact ord_add_lt_add_left hk00 (k1 z).val
    let a100 : Set.Iio o := ⟨((k1 z).val + (k0 z).val) + (k0 z).val, hk100_lt.trans hk11_lt_o⟩
    have h1_a100 : ((Alg).act z a100).val = ((k2 z).val + (k1 z).val) + (k1 z).val := by
      have h := act_add z a10 (k0 z) (hk100_lt.trans hk11_lt_o)
      rwa [h1_a10] at h
    have h2_a100 : ((Alg).act (num (Alg) z 2) a100).val = ((k2 z).val + (k0 z).val) + (k0 z).val := by
      have h := act_add (num (Alg) z 2) a10 (k0 z) (hk100_lt.trans hk11_lt_o)
      rw [h2_a10, (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [crit_num_two]; exact k0_lt_k1 z)] at h
      exact h
    have hadj_le : adj z x ≤ a100 := by
      rw [adj_le_iff]; change x.val ≤ ((Alg).act z a100).val
      rw [h1_a100]; exact (ord_add_lt_add_left (k0_lt_k1 z) _).le
    have h2_le_x : (Alg).act (num (Alg) z 2) (adj z x) ≤ x := by
      have h1 : (Alg).act (num (Alg) z 2) (adj z x) ≤ (Alg).act (num (Alg) z 2) a100 :=
        ((Alg).act_strictMono _).monotone hadj_le
      refine h1.trans ?_
      change ((Alg).act (num (Alg) z 2) a100).val ≤ ((k2 z).val + (k1 z).val) + (k0 z).val
      rw [h2_a100, add_assoc, add_assoc]
      exact (ord_add_lt_add_left (hk00.trans_le (le_self_add)) (k2 z).val).le
    have hnrng1 : ¬ ∃ u, (Alg).act z u = x := by
      rintro ⟨u, hu⟩
      have hu_gt : a10 < u := by
        by_contra! hle
        have h1 : ((Alg).act z u).val ≤ (k2 z).val + (k1 z).val := by
          rw [← h1_a10]; exact ((Alg).act_strictMono z).monotone hle
        rw [hu] at h1
        exact (show (k2 z).val + (k1 z).val < ((k2 z).val + (k1 z).val) + (k0 z).val by
          simpa using ord_add_lt_add_left h0pos ((k2 z).val + (k1 z).val)).not_ge h1
      let δ := u.val - a10.val
      have hadd : a10.val + δ = u.val := Ordinal.add_sub_cancel_of_le hu_gt.le
      have hδo : δ < o := (le_add_self).trans_lt (hadd.symm ▸ u.prop)
      have hgu : ((Alg).act z u).val = ((k2 z).val + (k1 z).val) + ((Alg).act z ⟨δ, hδo⟩).val := by
        have h := act_add z a10 ⟨δ, hδo⟩ (hadd.symm ▸ u.prop)
        have heq : (⟨a10.val + δ, hadd.symm ▸ u.prop⟩ : Set.Iio o) = u := Subtype.ext hadd
        rw [heq, h1_a10] at h; exact h
      rw [hu] at hgu
      have hgd : ((Alg).act z ⟨δ, hδo⟩).val = (k0 z).val := ord_add_left_cancel _ hgu.symm
      by_cases hδ : (⟨δ, hδo⟩ : Set.Iio o) < k0 z
      · rw [(Alg).crit_fix z ⟨δ, hδo⟩ hδ] at hgd; exact hδ.ne (Subtype.ext hgd)
      · push Not at hδ
        have hge : (k1 z).val ≤ ((Alg).act z ⟨δ, hδo⟩).val := ((Alg).act_strictMono z).monotone hδ
        rw [hgd] at hge; exact (k0_lt_k1 z).not_ge hge
    have hnrng2 : ¬ ∃ u, (Alg).act (num (Alg) z 2) u = x := by
      rintro ⟨u, hu⟩
      have hu_lt : u < a11 := by
        by_contra! hge
        have h1 : (k2 z).val + (k2 z).val ≤ ((Alg).act (num (Alg) z 2) u).val := by
          have h2a11 : ((Alg).act (num (Alg) z 2) a11).val = (k2 z).val + (k2 z).val := by
            have h := act_add (num (Alg) z 2) (k1 z) (k1 z) hk11_lt_o
            rwa [act_num_two_k1 z] at h
          rw [← h2a11]; exact ((Alg).act_strictMono _).monotone hge
        rw [hu] at h1; exact hk210_lt_k22.not_ge h1
      by_cases hu1 : u < k1 z
      · have hfix := (Alg).crit_fix (num (Alg) z 2) u (by rw [crit_num_two]; exact hu1)
        rw [hfix] at hu; exact hx_lo.not_gt (by rw [← hu, gamma_two]; exact hu1.trans (k1_lt_k2 z))
      · push Not at hu1
        let δ := u.val - (k1 z).val
        have hadd : (k1 z).val + δ = u.val := Ordinal.add_sub_cancel_of_le hu1
        have hδ1 : δ < (k1 z).val := by
          by_contra! hge
          exact (hadd ▸ ord_add_le_add_left hge (k1 z).val).not_gt hu_lt
        have h2u := h2_k1_add ⟨δ, hδ1.trans (k1 z).prop⟩ hδ1
        have heq : (⟨(k1 z).val + δ, (ord_add_lt_add_left hδ1 (k1 z).val).trans hk11_lt_o⟩ : Set.Iio o) = u := Subtype.ext hadd
        rw [heq, hu] at h2u
        change ((k2 z).val + (k1 z).val) + (k0 z).val = (k2 z).val + δ at h2u
        rw [add_assoc] at h2u
        have hbad : (k1 z).val + (k0 z).val = δ := ord_add_left_cancel (k2 z).val h2u
        exact hδ1.not_ge (hbad ▸ le_self_add)
    exact ⟨x, hx_lo, hx_hi, hnrng1, hnrng2, h2_le_x⟩
  -- Witness R5e: x = k2 + mu
  have hk2mu_lt : (k2 z).val + (mu z).val < (k2 z).val + (k2 z).val :=
    ord_add_lt_add_left (mu_lt_k2 z) (k2 z).val
  have hw5e : ∃ x, gamma (Alg) z 2 ≤ x ∧ x < sigma z ∧
      x < (Alg).act (num (Alg) z 2) (adj z x) := by
    let x : Set.Iio o := ⟨(k2 z).val + (mu z).val, hk2mu_lt.trans hk22_lt_o⟩
    have hx_lo : gamma (Alg) z 2 ≤ x := by rw [gamma_two]; change (k2 z).val ≤ (k2 z).val + (mu z).val; exact le_self_add
    have hx_hi : x < sigma z := hk2mu_lt.trans hk22_lt_s
    have hadj_ge : a11 ≤ adj z x := by
      rw [← not_lt]; intro hlt
      have h1 : (Alg).act z (adj z x) < x := by
        by_cases ha1 : adj z x < k1 z
        · exact (act_z_lt_mu z ha1).trans ((mu_lt_k2 z).trans_le (by rwa [gamma_two] at hx_lo))
        · push Not at ha1
          let δ := (adj z x).val - (k1 z).val
          have hadd : (k1 z).val + δ = (adj z x).val := Ordinal.add_sub_cancel_of_le ha1
          have hδ1 : δ < (k1 z).val := by
            by_contra! hge
            exact (hadd ▸ ord_add_le_add_left hge (k1 z).val).not_gt hlt
          have hgu := act_add z (k1 z) ⟨δ, hδ1.trans (k1 z).prop⟩ (hadd.symm ▸ (adj z x).prop)
          have heq : (⟨(k1 z).val + δ, hadd.symm ▸ (adj z x).prop⟩ : Set.Iio o) = adj z x := Subtype.ext hadd
          rw [heq] at hgu
          change ((Alg).act z (adj z x)).val < (k2 z).val + (mu z).val
          rw [hgu]
          exact ord_add_lt_add_left (act_z_lt_mu z hδ1) (k2 z).val
      exact (le_act_adj z x).not_gt h1
    have h2_a11 : ((Alg).act (num (Alg) z 2) a11).val = (k2 z).val + (k2 z).val := by
      have h := act_add (num (Alg) z 2) (k1 z) (k1 z) hk11_lt_o
      rwa [act_num_two_k1 z] at h
    refine ⟨x, hx_lo, hx_hi, ?_⟩
    exact (show x < (Alg).act (num (Alg) z 2) a11 from by
      change (k2 z).val + (mu z).val < ((Alg).act (num (Alg) z 2) a11).val
      rw [h2_a11]; exact hk2mu_lt).trans_le (((Alg).act_strictMono _).monotone hadj_ge)
  exact ⟨hw5b, hw5c, hw5d, hw5e⟩

/-! ### Main Theorems: Exhaustiveness and Cross-Rank Invariance at `n = 5` -/

/-- **Complete canonical characterization of `Atlas z 5`**:
    for every strong mover `z : Self ho` at any limit rank `o`, `Atlas z 5 = ↑canonicalAtlas5`. -/
theorem atlas_eq_canonical5 (z : Self ho) :
    Atlas z 5 = (canonicalAtlas5 : Set (Signature 5)) := by
  ext s
  simp only [Atlas, Set.mem_range, canonicalAtlas5, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases h0 : x < gamma (Alg) z 0
    · exact Or.inl (sig5_R0 z x h0)
    push Not at h0
    by_cases h1 : x < gamma (Alg) z 1
    · exact Or.inr (Or.inl (sig5_R1 z x h0 h1))
    push Not at h1
    by_cases hmu : x < mu z
    · by_cases hr : ∃ u, (Alg).act z u = x
      · exact Or.inr (Or.inr (Or.inl (sig5_R2 z x h1 hmu hr)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (sig5_R3 z x h1 hmu hr))))
    push Not at hmu
    by_cases h2 : x < gamma (Alg) z 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sig5_R4 z x hmu h2)))))
    push Not at h2
    by_cases hs : x < sigma z
    · by_cases hlt2 : x < (Alg).act (num (Alg) z 2) (adj z x)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (sig5_R5e z x h2 hs hlt2))))))))))
      push Not at hlt2
      by_cases hr1 : ∃ u, (Alg).act z u = x
      · by_cases hr11 : ∃ w, (Alg).act z ((Alg).act z w) = x
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sig5_R5a z x h2 hs hr11))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sig5_R5b z x h2 hs hr1 hr11)))))))
      · by_cases hr2 : ∃ u, (Alg).act (num (Alg) z 2) u = x
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sig5_R5c z x h2 hs hr2 hr1))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sig5_R5d z x h2 hs hr1 hr2 hlt2)))))))))
    push Not at hs
    by_cases h3 : x < gamma (Alg) z 3
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (sig5_R6 z x hs h3)))))))))))
    push Not at h3
    by_cases hmu4 : x < mu4 z
    · by_cases hr4 : ∃ u, (Alg).act (num (Alg) z 4) u = x
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (sig5_R7a z x h3 hmu4 hr4))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl (sig5_R7b z x h3 hmu4 hr4)))))))))))))
    push Not at hmu4
    by_cases h4 : x < gamma (Alg) z 4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl (sig5_R8 z x hmu4 h4))))))))))))))
    push Not at h4
    by_cases h5 : x < gamma (Alg) z 5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sig5_R9 z x h4 h5)))))))))))))))
    push Not at h5
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (sig5_R10 z x h5)))))))))))))))
  · obtain ⟨hw5b, hw5c, hw5d, hw5e⟩ := witnesses_R5 z
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨zeroPt z, sig5_R0 z _ (zeroPt_lt_k0 z)⟩
    · exact ⟨gamma (Alg) z 0, sig5_R1 z _ le_rfl (gamma_lt z (by omega))⟩
    · exact ⟨gamma (Alg) z 1, sig5_R2 z _ le_rfl (by rw [gamma_one]; exact k1_lt_mu z) ⟨k0 z, (gamma_one z).symm⟩⟩
    · obtain ⟨x, hx1, hxmu, hnr⟩ := gap_below_mu_general z
      exact ⟨x, sig5_R3 z x (by rw [gamma_one]; exact hx1.le) hxmu hnr⟩
    · exact ⟨mu z, sig5_R4 z _ le_rfl (by rw [gamma_two]; exact mu_lt_k2 z)⟩
    · exact ⟨gamma (Alg) z 2, sig5_R5a z _ le_rfl (by rw [gamma_two]; exact k2_lt_sigma z) ⟨k0 z, (gamma_two z).symm⟩⟩
    · obtain ⟨x, h1, h2, h3, h4⟩ := hw5b; exact ⟨x, sig5_R5b z x h1 h2 h3 h4⟩
    · obtain ⟨x, h1, h2, h3, h4⟩ := hw5c; exact ⟨x, sig5_R5c z x h1 h2 h3 h4⟩
    · obtain ⟨x, h1, h2, h3, h4, h5⟩ := hw5d; exact ⟨x, sig5_R5d z x h1 h2 h3 h4 h5⟩
    · obtain ⟨x, h1, h2, h3⟩ := hw5e; exact ⟨x, sig5_R5e z x h1 h2 h3⟩
    · exact ⟨sigma z, sig5_R6 z _ le_rfl (sigma_lt_gamma_three z)⟩
    · exact ⟨gamma (Alg) z 3, sig5_R7a z _ le_rfl (gamma_three_lt_mu4 z) ⟨k2 z, (gamma_three_eq_num_four_k2 z).symm⟩⟩
    · obtain ⟨x, hx1, hxmu, hnr⟩ := gap_below_mu_general (num (Alg) z 4)
      have hk1b : k1 (num (Alg) z 4) = gamma (Alg) z 3 := by
        change (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4)) = _
        rw [crit_num_four, ← gamma_three_eq_num_four_k2]
      rw [hk1b] at hx1
      exact ⟨x, sig5_R7b z x hx1.le hxmu hnr⟩
    · exact ⟨mu4 z, sig5_R8 z _ le_rfl (mu4_lt_gamma_four z)⟩
    · exact ⟨gamma (Alg) z 4, sig5_R9 z _ le_rfl (gamma_lt z (by omega))⟩
    · exact ⟨gamma (Alg) z 5, sig5_R10 z _ le_rfl⟩

end Helpers5

/-- **Main Theorem**: Complete cross-rank, unrelated-mover invariance of `Atlas z 5`
    with no relatedness hypothesis between `z` and `z'` and across arbitrary limit ranks
    `o : Ordinal.{u}`, `o' : Ordinal.{v}`. -/
theorem atlas_five_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    Atlas z 5 = Atlas z' 5 := by
  rw [atlas_eq_canonical5 z, atlas_eq_canonical5 z']

end AtlasInvarianceAtFive

#print axioms bounded_below_crit
#print axioms add_lt_crit
#print axioms act_add
#print axioms gamma_four_eq_k3
#print axioms discontinuous_at_kappa_one
#print axioms mu4_le_act_num_three_mu
#print axioms act_num_four_lt_gamma_five_iff
#print axioms act_num_eight_lt_gamma_five_iff
#print axioms act_z_lt_gamma_five_iff
#print axioms act_num_two_lt_gamma_five_iff
#print axioms canonicalAtlas5_card
#print axioms atlas_eq_canonical5
#print axioms atlas_five_eq

end LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers2
