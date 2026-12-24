import LogicUnity.CrossRepo.RoadCrossRootMainCoitMixTwo

/-!
# Small levels at κ that disagree with the measure

U is a normal measure on all subsets of κ, V = `fam U`.
* `disagree_kap`: **two small levels at κ itself disagree.** So for each normal measure U' on κ one of the two disagrees with U'.
* `disagree_measure`: **there are a small level L_d[W] at κ and y in L_d[W] and in L_d[V] with y ∈ W, y ∉ V.** `disagree_list`: W can be chosen such that it contains all sets of a list S ∈ L[V] of κ sets of V. So no such list decides the measure.
* `disagree_infinite`: **there are infinitely many small levels at κ, any two of which disagree, and each disagrees with V.**
* `disagree_many`: the same for a family over any well-order I, if the sets of V that occur, for an initial part of I, are always contained in one list S ∈ L[V].
* `disagree_succ`: κ⁺ many, if every relation on κ is in L[V].
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (pair_iff)
open Sam (fam SmL)
open Dis

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Mix

/-! ### Complements, and the first common set -/

theorem lev_sdiff {V : Set ZFSet.{u}} {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) {x y : ZFSet.{u}} (hx : x ∈ Lev V δ) (hy : y ∈ Lev V δ) : x \ y ∈ Lev V δ :=
  lev_sep hδ (Q := fun S x => ¬ S.E (x 1) (x 0)) (Bd.not (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩)) ![y] (fun i => by rw [Subsingleton.elim i 0]; exact hy) hx

theorem sdiff_sdiff' {k y : ZFSet.{u}} (h : y ⊆ k) : k \ (k \ y) = y := by
  ext z; simp only [ZFSet.mem_sdiff]; constructor
  · rintro ⟨h1, h2⟩; by_contra no; exact h2 ⟨h1, no⟩
  · exact fun h1 => ⟨h h1, fun h2 => h2.2 h1⟩

/-- Not both y and its complement. -/
theorem not_both {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (H : NormalAt V κ δ) (hδ : Order.IsSuccLimit δ) (κδ : κ < δ) {y : ZFSet.{u}} (hy : y ∈ Lev V δ) (h : y ∈ V) : κ.toZFSet \ y ∉ V := fun k => by
  have := H.inter _ hy _ (lev_sdiff hδ ((ord_mem _ _).mpr κδ) hy) h k
  refine H.empty (Eq.mp (congrArg (· ∈ V) ?_) this)
  ext z; simp only [ZFSet.mem_inter, ZFSet.mem_sdiff]
  exact ⟨fun h => absurd h.1 h.2.2, fun h => absurd h (ZFSet.notMem_empty _)⟩

/-- **If W and V differ on a set of L_d[W], they differ on a set that is in L_d[V] too.** -/
theorem first_common {W V : Set ZFSet.{u}} {κ d : Ordinal.{u}} (H : NormalAt W κ d) (H' : NormalAt V κ d) (hd : Order.IsSuccLimit d) (κd : κ < d) {y : ZFSet.{u}} (hy : y ∈ Lev W d) (k : ¬ (y ∈ W ↔ y ∈ V)) :
    ∃ z, z ∈ Lev W d ∧ z ∈ Lev V d ∧ z ∈ W ∧ z ∉ V := by
  obtain ⟨z, h1, h2, h3⟩ : ∃ z, z ∈ Lev W d ∧ z ∈ Lev V d ∧ ¬ (z ∈ W ↔ z ∈ V) := by
    by_contra no
    push Not at no
    have ag : ∀ x ∈ Lev W d, x ∈ Lev V d → (x ∈ W ↔ x ∈ V) := fun x h1 h2 => by have := no x h1 h2; tauto
    exact k (ag y hy (lev_common ag d le_rfl le_rfl ▸ hy))
  by_cases h : z ∈ W
  · exact ⟨z, h1, h2, h, fun k => h3 ⟨fun _ => k, fun _ => h⟩⟩
  · have h' : z ∈ V := by tauto
    have kW : κ.toZFSet ∈ Lev W d := (ord_mem _ _).mpr κd
    have kV : κ.toZFSet ∈ Lev V d := (ord_mem _ _).mpr κd
    exact ⟨_, lev_sdiff hd kW h1, lev_sdiff hd kV h2, (H.ultra z h1 (H'.sub z h')).resolve_left h, not_both H' hd κd h2 h'⟩

section Kap
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- W contains the rows of S up to κ, at d. -/
def Rk (S : ZFSet.{u}) (κ : Ordinal.{u}) (W : Set ZFSet.{u}) (d : Ordinal.{u}) : Prop := ∀ a < κ, row S κ a ∈ Lev W d ∧ row S κ a ∈ W

theorem disagree_rel_kap {S : ZFSet.{u}} (Sκ : ∀ s ∈ S, s.rank < typeLT Ω) {E : Ordinal.{u}} (hS : S ∈ Lev (fam U) E) (rows : ∀ a < typeLT Ω, row S (typeLT Ω) a ∈ fam U) :
    ∃ W d W' d', (SmL.{u} W (typeLT Ω) d ∧ LongC (typeLT Ω) d) ∧ (SmL W' (typeLT Ω) d' ∧ LongC (typeLT Ω) d') ∧ Rk S (typeLT Ω) W d ∧ Rk S (typeLT Ω) W' d' ∧ ∃ y, Dgr W d W' d' y := by
  have h : ∀ᶠ x in (U.U : Filter Ω), ∃ q : Set ZFSet.{u} × Ordinal.{u} × Set ZFSet.{u} × Ordinal.{u} × ZFSet.{u}, (SmL q.1 (place x) q.2.1 ∧ LongC (place x) q.2.1) ∧ (SmL q.2.2.1 (place x) q.2.2.2.1 ∧ LongC (place x) q.2.2.2.1) ∧
      Rc S (place x) q.1 q.2.1 ∧ Rc S (place x) q.2.2.1 q.2.2.2.1 ∧ Dgr q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    filter_upwards [disagree_rel U Sκ hS rows] with x ⟨W, d, W', d', h1, h2, h3, h4, y, h5⟩
    exact ⟨⟨W, d, W', d', y⟩, h1, h2, h3, h4, h5⟩
  haveI : Nonempty (Set ZFSet.{u} × Ordinal.{u} × Set ZFSet.{u} × Ordinal.{u} × ZFSet.{u}) := ⟨⟨∅, 0, ∅, 0, ∅⟩⟩
  obtain ⟨q, hq⟩ := h.choice
  obtain ⟨W₁, d₁, s1, l1, t1⟩ := exists_lim U (W := fun x => (q x).1) (d := fun x => (q x).2.1) (hq.mono fun x h => h.1)
  obtain ⟨W₂, d₂, s2, l2, t2⟩ := exists_lim U (W := fun x => (q x).2.2.1) (d := fun x => (q x).2.2.2.1) (hq.mono fun x h => h.2.1)
  have rk {W : Ω → Set ZFSet.{u}} {d : Ω → Ordinal.{u}} {W' : Set ZFSet.{u}} {d' : Ordinal.{u}} (R : ∀ᶠ x in (U.U : Filter Ω), Rc S (place x) (W x) (d x)) (t : ∀ t : Ω → ZFSet.{u}, (∀ᶠ x in (U.U : Filter Ω), t x ∈ Lev (W x) (d x) ∧ t x ⊆ (place x).toZFSet) →
      ∃ y ∈ Lev W' d', (∀ z, z ∈ y ↔ ∃ b : Ω, z = (place b).toZFSet ∧ ∀ᶠ x in (U.U : Filter Ω), (place b).toZFSet ∈ t x) ∧ (y ∈ W' ↔ ∀ᶠ x in (U.U : Filter Ω), t x ∈ W x)) : Rk S (typeLT Ω) W' d' := by
    intro a ha
    obtain ⟨a, rfl⟩ := place_onto (A := Ω) ha
    have R : ∀ᶠ x in (U.U : Filter Ω), row S (place x) (place a) ∈ Lev (W x) (d x) ∧ row S (place x) (place a) ∈ W x := by
      filter_upwards [R, U.tail a] with x h1 h2; exact h1 _ (place_lt.mpr h2)
    obtain ⟨y, m, h1, h2⟩ := t (fun x => row S (place x) (place a)) (R.mono fun x h => ⟨h.1, row_sub⟩)
    have e : y = row S (typeLT Ω) (place a) := by
      ext z
      rw [h1, mem_row]
      constructor
      · rintro ⟨b, rfl, h⟩
        exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ b), (mem_row.mp h.exists.choose_spec).2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
        obtain ⟨b, rfl⟩ := place_onto (A := Ω) ho
        refine ⟨b, rfl, ?_⟩
        filter_upwards [U.tail b] with x h3
        exact mem_row.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr h3), h2⟩
    exact e ▸ ⟨m, h2.mpr (R.mono fun x h => h.2)⟩
  obtain ⟨y, m, h1, h2⟩ := t1 (fun x => (q x).2.2.2.2) (hq.mono fun x h => ⟨h.2.2.2.2.1, h.1.1.normal.sub _ h.2.2.2.2.2.2.1⟩)
  obtain ⟨y', m', h1', h2'⟩ := t2 (fun x => (q x).2.2.2.2) (hq.mono fun x h => ⟨h.2.2.2.2.2.1, h.1.1.normal.sub _ h.2.2.2.2.2.2.1⟩)
  obtain rfl : y = y' := ZFSet.ext fun z => (h1 z).trans (h1' z).symm
  refine ⟨W₁, d₁, W₂, d₂, ⟨s1, l1⟩, ⟨s2, l2⟩, rk (hq.mono fun x h => h.2.2.1) t1, rk (hq.mono fun x h => h.2.2.2.1) t2, y, m, m', h2.mpr (hq.mono fun x h => h.2.2.2.2.2.2.1), fun k => ?_⟩
  obtain ⟨x, k1, k2⟩ := ((h2'.mp k).and hq).exists
  exact k2.2.2.2.2.2.2.2 k1

/-- A small level at κ, with a set in it and in the level of V of the same length, which is large for W and not for V. -/
structure Bad (W : Set ZFSet.{u}) (d : Ordinal.{u}) (y : ZFSet.{u}) : Prop where
  small : SmL W (typeLT Ω) d
  long : LongC (typeLT Ω) d
  mem : y ∈ Lev W d
  memV : y ∈ Lev (fam U) d
  big : y ∈ W
  not : y ∉ fam U

/-- **No list in L[V] of κ sets of V decides the measure**: some small level at κ has all of them as large sets, and disagrees with V. -/
theorem disagree_list {S : ZFSet.{u}} (Sκ : ∀ s ∈ S, s.rank < typeLT Ω) {E : Ordinal.{u}} (hS : S ∈ Lev (fam U) E) (rows : ∀ a < typeLT Ω, row S (typeLT Ω) a ∈ fam U) : ∃ W d y, Bad U W d y ∧ Rk S (typeLT Ω) W d := by
  obtain ⟨W, d, W', d', ⟨s, l⟩, ⟨s', l'⟩, R, R', y, m, m', k, k'⟩ := disagree_rel_kap U Sκ hS rows
  have lim {d : Ordinal.{u}} (l : LongC (typeLT Ω) d) (h : typeLT Ω < d) : Order.IsSuccLimit d := (l.ample.closed (pos_of_gt h)).limit
  by_cases h : y ∈ fam U
  · obtain ⟨z, h1, h2, h3, h4⟩ := first_common s'.normal (fam_normal U d') (lim l' s'.lt) s'.lt m' (fun e => k' (e.mpr h))
    exact ⟨W', d', z, ⟨s', l', h1, h2, h3, h4⟩, R'⟩
  · obtain ⟨z, h1, h2, h3, h4⟩ := first_common s.normal (fam_normal U d) (lim l s.lt) s.lt m (fun e => h (e.mp k))
    exact ⟨W, d, z, ⟨s, l, h1, h2, h3, h4⟩, R⟩

/-! ### Finite lists -/

theorem exists_above (a b : Ordinal.{u}) : ∃ c, Order.IsSuccLimit c ∧ a < c ∧ b < c := by
  let ν := Order.succ (max (max a.card b.card) ℵ₀)
  have ν0 : ℵ₀ < ν := (le_max_right _ _).trans_lt (Order.lt_succ _)
  exact ⟨ν.ord, isSuccLimit_ord ν0.le, lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)), lt_ord.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))⟩

/-- A list for finitely many sets. -/
theorem exists_finite (l : List ZFSet.{u}) (hl : ∀ t ∈ l, t ∈ fam U ∧ ∃ E, t ∈ Lev (fam U) E) : ∃ S, (∀ s ∈ S, s.rank < typeLT Ω) ∧ (∃ E, S ∈ Lev (fam U) E) ∧ (∀ a < typeLT Ω, row S (typeLT Ω) a ∈ fam U) ∧
    (∀ a < typeLT Ω, (l.length : Ordinal.{u}) ≤ a → row S (typeLT Ω) a = (typeLT Ω).toZFSet) ∧ ∀ t ∈ l, ∃ a < typeLT Ω, row S (typeLT Ω) a = t := by
  have hV := (fam_normal U 0).sub
  obtain ⟨θ, r, hθ, eθ⟩ := fam_card U
  have Lκ : Order.IsSuccLimit (typeLT Ω) := by rw [← eθ]; exact isSuccLimit_ord hθ.le
  have ωκ : ω < typeLT Ω := by rw [← eθ, ← Cardinal.ord_aleph0]; exact Cardinal.ord_lt_ord.mpr hθ
  have top : (typeLT Ω).toZFSet ∈ fam U := by
    refine ⟨fun _ h => h, Filter.mem_of_superset Filter.univ_mem fun x _ => ?_⟩
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ x)
  induction l with
  | nil =>
    obtain ⟨b, Lb, κb, -⟩ := exists_above (typeLT Ω) (typeLT Ω)
    have mκ : (typeLT Ω).toZFSet ∈ Lev (fam U) b := (ord_mem _ _).mpr κb
    have t := lev_transitive (V := fam U) b
    obtain ⟨S, hS, eS⟩ := Dl.cut (V := fam U) (a := b) (Q := fun w => ∃ x z : Lev (fam U) b, x.1 ∈ (typeLT Ω).toZFSet ∧ z.1 ∈ (typeLT Ω).toZFSet ∧ w = ZFSet.pair x.1 z.1)
      (Df.ex (Q := fun (v : Fin 1 → Lev (fam U) b) (x : Lev (fam U) b) => ∃ z : Lev (fam U) b, x.1 ∈ (typeLT Ω).toZFSet ∧ z.1 ∈ (typeLT Ω).toZFSet ∧ (v 0).1 = ZFSet.pair x.1 z.1)
        (Df.ex (Q := fun (v : Fin 2 → Lev (fam U) b) (z : Lev (fam U) b) => (v 1).1 ∈ (typeLT Ω).toZFSet ∧ z.1 ∈ (typeLT Ω).toZFSet ∧ (v 0).1 = ZFSet.pair (v 1).1 z.1)
          ((Dl.memc mκ 1).and ((Dl.memc mκ 2).and (Dl.pair t 0 1 2)))))
    have R : ∀ a < typeLT Ω, row S (typeLT Ω) a = (typeLT Ω).toZFSet := fun a ha => by
      ext z
      rw [mem_row]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have h1 : a.toZFSet ∈ (typeLT Ω).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
      exact (eS _).mpr ⟨pair_lim Lb (t _ mκ _ h1) (t _ mκ _ h), ⟨_, t _ mκ _ h1⟩, ⟨_, t _ mκ _ h⟩, h1, h, rfl⟩
    refine ⟨S, fun s hs => ?_, ⟨_, hS⟩, fun a ha => by rw [R a ha]; exact top, fun a ha _ => R a ha, fun t ht => by simp at ht⟩
    obtain ⟨-, x, z, h1, h2, rfl⟩ := (eS s).mp hs
    exact pair_rank Lκ (rank_mem_ord h1) (rank_mem_ord h2)
  | cons y l ih =>
    obtain ⟨S, Sκ, ⟨E, hS⟩, h1, h2, h3⟩ := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
    obtain ⟨yV, E', hy⟩ := hl y List.mem_cons_self
    let n : Ordinal.{u} := l.length
    have nκ : n < typeLT Ω := (Ordinal.natCast_lt_omega0 _).trans ωκ
    obtain ⟨b, Lb, l1, l2⟩ := exists_above (max E E') (typeLT Ω)
    have mS := lev_mono ((le_max_left _ _).trans l1.le) hS
    have my := lev_mono ((le_max_right _ _).trans l1.le) hy
    have mn : n.toZFSet ∈ Lev (fam U) b := (ord_mem _ _).mpr (nκ.trans l2)
    have t := lev_transitive (V := fam U) b
    obtain ⟨S', hS', eS⟩ := Dl.cut (V := fam U) (a := b) (Q := fun w => (w ∈ S ∧ ¬ ∃ z : Lev (fam U) b, w = ZFSet.pair n.toZFSet z.1) ∨ ∃ z : Lev (fam U) b, z.1 ∈ y ∧ w = ZFSet.pair n.toZFSet z.1)
      (((Dl.memc mS 0).and (Df.not (Df.ex (Q := fun (v : Fin 1 → Lev (fam U) b) (z : Lev (fam U) b) => (v 0).1 = ZFSet.pair n.toZFSet z.1) (((Dl.pair t (0 : Fin 3) 2 1).fix (⟨_, mn⟩ : Lev (fam U) b)).congr fun v => Iff.rfl)))).or
        (Df.ex (Q := fun (v : Fin 1 → Lev (fam U) b) (z : Lev (fam U) b) => z.1 ∈ y ∧ (v 0).1 = ZFSet.pair n.toZFSet z.1) ((Dl.memc my 1).and (((Dl.pair t (0 : Fin 3) 2 1).fix (⟨_, mn⟩ : Lev (fam U) b)).congr fun v => Iff.rfl))))
    have Rn : row S' (typeLT Ω) n = y := by
      ext z
      rw [mem_row, eS]
      constructor
      · rintro ⟨-, m, (⟨-, k⟩ | ⟨z', k, e⟩)⟩
        · exact absurd ⟨⟨z, right_mem t m⟩, rfl⟩ k
        · exact (pair_iff.mp e).2 ▸ k
      · intro hz
        have mz := t _ my _ hz
        exact ⟨hV y yV hz, pair_lim Lb mn mz, .inr ⟨⟨z, mz⟩, hz, rfl⟩⟩
    have Ra : ∀ a, a ≠ n → row S' (typeLT Ω) a = row S (typeLT Ω) a := fun a ne => by
      ext z
      rw [mem_row, mem_row, eS]
      refine and_congr_right fun _ => ⟨?_, fun h => ⟨t _ mS _ h, .inl ⟨h, fun ⟨z', e⟩ => ne (Ordinal.toZFSet_injective (pair_iff.mp e).1)⟩⟩⟩
      rintro ⟨-, (⟨k, -⟩ | ⟨z', -, e⟩)⟩
      · exact k
      · exact absurd (Ordinal.toZFSet_injective (pair_iff.mp e).1) ne
    refine ⟨S', fun s hs => ?_, ⟨_, hS'⟩, fun a ha => ?_, fun a ha k => ?_, fun t' ht => ?_⟩
    · obtain ⟨-, (⟨k, -⟩ | ⟨z, k, rfl⟩)⟩ := (eS s).mp hs
      · exact Sκ s k
      · exact pair_rank Lκ (by rwa [Ordinal.rank_toZFSet]) (rank_mem_ord (hV y yV k))
    · by_cases e : a = n
      · rw [e, Rn]; exact yV
      · rw [Ra a e]; exact h1 a ha
    · have k' : n < a := lt_of_lt_of_le (by simp only [n]; exact_mod_cast Nat.lt_succ_self l.length) k
      rw [Ra a k'.ne']; exact h2 a ha k'.le
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨n, nκ, Rn⟩
      · by_cases e : t' = y
        · exact ⟨n, nκ, Rn.trans e.symm⟩
        · obtain ⟨a, ha, rfl⟩ := h3 t' ht
          by_cases en : a = n
          · -- the old row n is κ; take the next free row
            have fr : row S (typeLT Ω) n = (typeLT Ω).toZFSet := h2 n nκ le_rfl
            have sκ := Lκ.succ_lt nκ
            refine ⟨Order.succ n, sκ, ?_⟩
            rw [Ra _ (Order.lt_succ n).ne', h2 _ sκ (Order.le_succ n), en, fr]
          · exact ⟨a, ha, Ra a en⟩

/-! ### The theorems -/

/-- **Some small level at κ disagrees with the measure**, on a set that is also in the level of V of the same length. -/
theorem disagree_measure (U : NormalMeasure Ω) : ∃ W d y, Bad U W d y := by
  obtain ⟨S, Sκ, ⟨E, hS⟩, h, -, -⟩ := exists_finite U [] (fun _ h => by simp at h)
  obtain ⟨W, d, y, h, -⟩ := disagree_list U Sκ hS h
  exact ⟨W, d, y, h⟩

/-- **Two small levels at κ disagree.** -/
theorem disagree_kap (U : NormalMeasure Ω) : ∃ W d W' d', SmL.{u} W (typeLT Ω) d ∧ SmL W' (typeLT Ω) d' ∧ ∃ y, Dgr W d W' d' y := by
  obtain ⟨S, Sκ, ⟨E, hS⟩, h, -, -⟩ := exists_finite U [] (fun _ h => by simp at h)
  obtain ⟨W, d, W', d', h1, h2, -, -, h3⟩ := disagree_rel_kap U Sκ hS h
  exact ⟨W, d, W', d', h1.1, h2.1, h3⟩

variable {U} in
theorem Bad.compl {W : Set ZFSet.{u}} {d : Ordinal.{u}} {y : ZFSet.{u}} (h : Bad U W d y) : (typeLT Ω).toZFSet \ y ∈ fam U ∧ (typeLT Ω).toZFSet \ y ∈ Lev (fam U) d := by
  have L : Order.IsSuccLimit d := (h.long.ample.closed (pos_of_gt h.small.lt)).limit
  exact ⟨((fam_normal U d).ultra y h.memV (h.small.normal.sub y h.big)).resolve_left h.not, lev_sdiff L ((ord_mem _ _).mpr h.small.lt) h.memV⟩

variable {U} in
/-- If W' has the complement of y as a large set, then W and W' disagree on y. -/
theorem Bad.dgr {W W' : Set ZFSet.{u}} {d d' : Ordinal.{u}} {y y' : ZFSet.{u}} (h : Bad U W d y) (h' : Bad U W' d' y') (m : (typeLT Ω).toZFSet \ y ∈ Lev W' d') (k : (typeLT Ω).toZFSet \ y ∈ W') : Dgr W d W' d' y := by
  have L : Order.IsSuccLimit d' := (h'.long.ample.closed (pos_of_gt h'.small.lt)).limit
  have e := sdiff_sdiff' (h.small.normal.sub y h.big)
  have m' : y ∈ Lev W' d' := e ▸ lev_sdiff L ((ord_mem _ _).mpr h'.small.lt) m
  exact ⟨h.mem, m', h.big, fun k' => not_both h'.small.normal L h'.small.lt m' k' k⟩

/-- **Infinitely many small levels at κ, pairwise in disagreement**, and each in disagreement with V. -/
theorem disagree_infinite : ∃ (W : ℕ → Set ZFSet.{u}) (d : ℕ → Ordinal.{u}) (y : ℕ → ZFSet.{u}), (∀ n, Bad U (W n) (d n) (y n)) ∧ ∀ m n, m < n → Dgr (W m) (d m) (W n) (d n) (y m) := by
  classical
  obtain ⟨f, h1, h2⟩ := exists_seq_of_forall_finset_exists (fun q : Set ZFSet.{u} × Ordinal.{u} × ZFSet.{u} => Bad U q.1 q.2.1 q.2.2) (fun q q' => Dgr q.1 q.2.1 q'.1 q'.2.1 q.2.2) (by
    intro s hs
    obtain ⟨S, Sκ, ⟨E, hS⟩, h, -, h3⟩ := exists_finite U (s.toList.map fun q => (typeLT Ω).toZFSet \ q.2.2) (fun t ht => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      have := (hs q (Finset.mem_toList.mp hq)).compl
      exact ⟨this.1, _, this.2⟩)
    obtain ⟨W, d, y, h4, R⟩ := disagree_list U Sκ hS h
    refine ⟨⟨W, d, y⟩, h4, fun q hq => ?_⟩
    obtain ⟨a, ha, e⟩ := h3 _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩)
    have := R a ha
    rw [e] at this
    exact (hs q hq).dgr h4 this.1 this.2)
  exact ⟨fun n => (f n).1, fun n => (f n).2.1, fun n => (f n).2.2, h1, h2⟩

/-- **A family over a well-order I**, if for each i ∈ I any family of sets of V in L[V] over the points below i is contained in one list from L[V]. -/
theorem disagree_many (I : Type v) [LinearOrder I] [WellFoundedLT I] (cov : ∀ i : I, ∀ t : Iio i → ZFSet.{u}, (∀ j, t j ∈ fam U ∧ ∃ E, t j ∈ Lev (fam U) E) →
      ∃ S, (∀ s ∈ S, s.rank < typeLT Ω) ∧ (∃ E, S ∈ Lev (fam U) E) ∧ (∀ a < typeLT Ω, row S (typeLT Ω) a ∈ fam U) ∧ ∀ j, ∃ a < typeLT Ω, row S (typeLT Ω) a = t j) :
    ∃ (W : I → Set ZFSet.{u}) (d : I → Ordinal.{u}) (y : I → ZFSet.{u}), (∀ i, Bad U (W i) (d i) (y i)) ∧ ∀ i j, i < j → Dgr (W i) (d i) (W j) (d j) (y i) := by
  let B := {q : Set ZFSet.{u} × Ordinal.{u} × ZFSet.{u} // Bad U q.1 q.2.1 q.2.2}
  have step (i : I) (p : Iio i → B) : ∃ q : B, ∀ j, Dgr (p j).1.1 (p j).1.2.1 q.1.1 q.1.2.1 (p j).1.2.2 := by
    obtain ⟨S, Sκ, ⟨E, hS⟩, h, h3⟩ := cov i (fun j => (typeLT Ω).toZFSet \ (p j).1.2.2) fun j => ⟨(p j).2.compl.1, _, (p j).2.compl.2⟩
    obtain ⟨W, d, y, h4, R⟩ := disagree_list U Sκ hS h
    refine ⟨⟨⟨W, d, y⟩, h4⟩, fun j => ?_⟩
    obtain ⟨a, ha, e⟩ := h3 j
    have := R a ha
    rw [e] at this
    exact (p j).2.dgr h4 this.1 this.2
  choose g hg using step
  let f : I → B := (wellFounded_lt (α := I)).fix fun i r => g i fun j => r j.1 j.2
  have hf (i : I) : f i = g i fun j => f j.1 := (wellFounded_lt (α := I)).fix_eq _ i
  refine ⟨fun i => (f i).1.1, fun i => (f i).1.2.1, fun i => (f i).1.2.2, fun i => (f i).2, fun i j l => ?_⟩
  have := hg j (fun j => f j.1) ⟨i, l⟩
  rw [← hf] at this
  exact this

/-- **κ⁺ many small levels at κ, pairwise in disagreement**, if every relation on κ is in L[V] (for example if all sets are in L[V]). -/
theorem disagree_succ (H : ∀ S ⊆ ZFSet.prod (typeLT Ω).toZFSet (typeLT Ω).toZFSet, ∃ E, S ∈ Lev (fam U) E) :
    ∃ (W : (Order.succ #Ω).ord.ToType → Set ZFSet.{u}) (d : (Order.succ #Ω).ord.ToType → Ordinal.{u}) (y : (Order.succ #Ω).ord.ToType → ZFSet.{u}),
      (∀ i, Bad U (W i) (d i) (y i)) ∧ ∀ i j, i < j → Dgr (W i) (d i) (W j) (d j) (y i) := by
  classical
  refine disagree_many U _ fun i t ht => ?_
  have hV := (fam_normal U 0).sub
  obtain ⟨θ, r, hθ, eθ⟩ := fam_card U
  have Lκ : Order.IsSuccLimit (typeLT Ω) := by rw [← eθ]; exact isSuccLimit_ord hθ.le
  have top : (typeLT Ω).toZFSet ∈ fam U := ⟨fun _ h => h, Filter.mem_of_superset Filter.univ_mem fun x _ => Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ x)⟩
  have c : #(Iio i) ≤ #Ω := Order.lt_succ_iff.mp (Cardinal.mk_Iio_toType_ord_lt i)
  obtain ⟨g⟩ : Nonempty (Iio i ↪ Ω) := c
  let T (a : Ω) : ZFSet.{u} := if h : ∃ j, g j = a then t h.choose else (typeLT Ω).toZFSet
  have Tg (j) : T (g j) = t j := by
    have h : ∃ j', g j' = g j := ⟨j, rfl⟩
    have e : T (g j) = t h.choose := dif_pos h
    rw [e, g.injective h.choose_spec]
  have TV (a) : T a ∈ fam U := by
    by_cases h : ∃ j, g j = a
    · rw [show T a = t h.choose from dif_pos h]; exact (ht _).1
    · rw [show T a = (typeLT Ω).toZFSet from dif_neg h]; exact top
  let S : ZFSet.{u} := ZFSet.sep (fun w => ∃ a z, w = ZFSet.pair (place a).toZFSet z ∧ z ∈ T a) (ZFSet.prod (typeLT Ω).toZFSet (typeLT Ω).toZFSet)
  have R (a : Ω) : row S (typeLT Ω) (place a) = T a := by
    ext z
    rw [mem_row, ZFSet.mem_sep]
    constructor
    · rintro ⟨-, -, b, z', e, h⟩
      obtain ⟨e1, e2⟩ := pair_iff.mp e
      have : a = b := typein_injective (· < ·) (Ordinal.toZFSet_injective e1)
      rw [this, e2]; exact h
    · intro h
      have hz := hV _ (TV a) h
      exact ⟨hz, ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ a), hz⟩, a, z, rfl, h⟩
  refine ⟨S, fun s hs => ?_, H S fun w hw => (ZFSet.mem_sep.mp hw).1, fun a ha => ?_, fun j => ⟨place (g j), typein_lt_type _ _, (R _).trans (Tg j)⟩⟩
  · obtain ⟨x, h1, z, h2, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hs).1
    exact pair_rank Lκ (rank_mem_ord h1) (rank_mem_ord h2)
  · obtain ⟨a, rfl⟩ := place_onto (A := Ω) ha
    rw [R]; exact TV a

end Kap

end Mix
end LogicUnity.CrossRepo.MainCoitPart
