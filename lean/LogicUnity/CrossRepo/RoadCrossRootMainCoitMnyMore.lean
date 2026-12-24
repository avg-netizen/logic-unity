import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyMain

/-!
# When κ⁺ of L[V] is κ⁺, and how many there can be

* `onto_of_rel`: if every relation on κ is in L[V], then κ⁺ of L[V] is κ⁺. So the condition of `disagree_full` follows from the condition of `disagree_succ`.
* `family_inj`: in a family as in `disagree_plus`, over any linear order I, the sets y i are different subsets of κ in L[V]. So **I has at most as many elements as L[V] has subsets of κ**.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (pair_iff)
open Sam (fam)
open Dis Mix

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Mny

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- The element of κ whose R-predecessors are the values of f: as the union of all such elements. -/
noncomputable def nt (κ : Ordinal.{u}) (R f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ a ∈ κ.toZFSet, x ∈ a ∧ ZFSet.pair a a ∈ R ∧ ∀ b ∈ κ.toZFSet, (ZFSet.pair b a ∈ R ∧ b ≠ a) ↔ ∃ l, ZFSet.pair l b ∈ f) κ.toZFSet

theorem dl_nt {V : Set ZFSet.{u}} {b κ : Ordinal.{u}} {R : ZFSet.{u}} (hR : R ∈ Lev V b) (κb : κ < b) : Dl V (Lev V b) 2 fun v => (v 1).1 = nt κ R (v 0).1 := by
  let S := Lev V b
  have t := lev_transitive (V := V) b
  have mκ : κ.toZFSet ∈ Lev V b := (ord_mem _ _).mpr κb
  have d1 : Dl V S 5 fun v => (ZFSet.pair (v 4).1 (v 3).1 ∈ R ∧ ¬ (v 4).1 = (v 3).1) ↔ ∃ l : S, ZFSet.pair l.1 (v 4).1 ∈ (v 0).1 :=
    ((Dl.atc t hR 4 3).and (Df.not (Dl.eq 4 3))).iff (Df.ex (Q := fun (v : Fin 5 → S) (l : S) => ZFSet.pair l.1 (v 4).1 ∈ (v 0).1) (Dl.at t 0 5 4))
  have d2 : Dl V S 3 fun v => (v 2).1 ∈ κ.toZFSet ∧ ∃ a : S, a.1 ∈ κ.toZFSet ∧ (v 2).1 ∈ a.1 ∧ ZFSet.pair a.1 a.1 ∈ R ∧ ∀ b : S, b.1 ∈ κ.toZFSet → ((ZFSet.pair b.1 a.1 ∈ R ∧ ¬ b.1 = a.1) ↔ ∃ l : S, ZFSet.pair l.1 b.1 ∈ (v 0).1) :=
    (Dl.memc mκ 2).and (Df.ex (Q := fun (v : Fin 3 → S) (a : S) => a.1 ∈ κ.toZFSet ∧ (v 2).1 ∈ a.1 ∧ ZFSet.pair a.1 a.1 ∈ R ∧ ∀ b : S, b.1 ∈ κ.toZFSet → ((ZFSet.pair b.1 a.1 ∈ R ∧ ¬ b.1 = a.1) ↔ ∃ l : S, ZFSet.pair l.1 b.1 ∈ (v 0).1))
      ((Dl.memc mκ 3).and ((Dl.mem 2 3).and ((Dl.atc t hR 3 3).and (Df.all (Q := fun (v : Fin 4 → S) (b : S) => b.1 ∈ κ.toZFSet → ((ZFSet.pair b.1 (v 3).1 ∈ R ∧ ¬ b.1 = (v 3).1) ↔ ∃ l : S, ZFSet.pair l.1 b.1 ∈ (v 0).1))
        ((Dl.memc mκ 4).imp d1))))))
  refine (Df.all (Q := fun (v : Fin 2 → S) (x : S) => x.1 ∈ (v 1).1 ↔ x.1 ∈ κ.toZFSet ∧ ∃ a : S, a.1 ∈ κ.toZFSet ∧ x.1 ∈ a.1 ∧ ZFSet.pair a.1 a.1 ∈ R ∧ ∀ b : S, b.1 ∈ κ.toZFSet → ((ZFSet.pair b.1 a.1 ∈ R ∧ ¬ b.1 = a.1) ↔ ∃ l : S, ZFSet.pair l.1 b.1 ∈ (v 0).1))
    ((Dl.mem 2 1).iff d2)).congr fun v => ?_
  have key (x : ZFSet.{u}) : x ∈ nt κ R (v 0).1 ↔ x ∈ κ.toZFSet ∧ ∃ a : S, a.1 ∈ κ.toZFSet ∧ x ∈ a.1 ∧ ZFSet.pair a.1 a.1 ∈ R ∧ ∀ b : S, b.1 ∈ κ.toZFSet → ((ZFSet.pair b.1 a.1 ∈ R ∧ ¬ b.1 = a.1) ↔ ∃ l : S, ZFSet.pair l.1 b.1 ∈ (v 0).1) := by
    rw [nt, ZFSet.mem_sep]
    refine and_congr_right fun _ => ?_
    have ex (b : ZFSet.{u}) : (∃ l, ZFSet.pair l b ∈ (v 0).1) ↔ ∃ l : S, ZFSet.pair l.1 b ∈ (v 0).1 :=
      ⟨fun ⟨l, h⟩ => ⟨⟨l, left_of t (t _ (v 0).2 _ h)⟩, h⟩, fun ⟨l, h⟩ => ⟨l.1, h⟩⟩
    constructor
    · rintro ⟨a, ha, h1, h2, h3⟩; exact ⟨⟨a, t _ mκ _ ha⟩, ha, h1, h2, fun b hb => (h3 b.1 hb).trans (ex _)⟩
    · rintro ⟨a, ha, h1, h2, h3⟩; exact ⟨a.1, ha, h1, h2, fun b hb => (h3 ⟨b, t _ mκ _ hb⟩ hb).trans (ex _).symm⟩
  refine Iff.symm (Iff.intro ?_ ?_)
  · intro h; ext x
    exact ⟨fun hx => (key x).mpr ((h ⟨x, t _ (v 1).2 _ hx⟩).mp hx), fun hx => (h ⟨x, t _ mκ _ ((key x).mp hx).1⟩).mpr ((key x).mp hx)⟩
  · intro h x; rw [h]; exact key x.1

/-- **If every relation on κ is in L[V], then κ⁺ of L[V] is κ⁺.** -/
theorem plus_full (H : ∀ S ⊆ ZFSet.prod (typeLT Ω).toZFSet (typeLT Ω).toZFSet, ∃ E, S ∈ Lev (fam U) E) : plusL (fam U) (typeLT Ω) = (Order.succ #Ω).ord := by
  classical
  have hV := (fam_normal U 0).sub
  have cc : (typeLT Ω).card = #Ω := Ordinal.card_type (· < ·)
  refine le_antisymm (cc ▸ plus_le) (not_lt.mp fun lt => not_onto_plus (V := fam U) (κ := typeLT Ω) ?_)
  have κi : typeLT Ω < plusL (fam U) (typeLT Ω) := kap_lt_plus
  generalize plusL (fam U) (typeLT Ω) = i at lt κi
  -- an injection of i into κ, as a relation
  have ci : #(Iio i) ≤ #(Iio (typeLT Ω)) := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le, cc]; exact Order.lt_succ_iff.mp (lt_ord.mp lt)
  obtain ⟨⟨e, ie⟩⟩ := Cardinal.le_def _ _ |>.mp ci
  let g (j : Ordinal.{u}) : Ordinal.{u} := if h : j < i then (e ⟨j, h⟩).1 else 0
  have gκ {j} (hj : j < i) : g j < typeLT Ω := by simp only [g, dif_pos hj]; exact (e ⟨j, hj⟩).2
  have gi {j l} (hj : j < i) (hl : l < i) (h : g j = g l) : j = l := by
    simp only [g, dif_pos hj, dif_pos hl] at h; exact congrArg Subtype.val (ie (Subtype.ext h))
  let R : ZFSet.{u} := ZFSet.sep (fun w => ∃ j l, j ≤ l ∧ l < i ∧ w = ZFSet.pair (g j).toZFSet (g l).toZFSet) (ZFSet.prod (typeLT Ω).toZFSet (typeLT Ω).toZFSet)
  have eR {a b : ZFSet.{u}} : ZFSet.pair a b ∈ R ↔ ∃ j l, j ≤ l ∧ l < i ∧ a = (g j).toZFSet ∧ b = (g l).toZFSet := by
    constructor
    · intro h; obtain ⟨-, j, l, h1, h2, h3⟩ := ZFSet.mem_sep.mp h
      exact ⟨j, l, h1, h2, pair_iff.mp h3⟩
    · rintro ⟨j, l, h1, h2, rfl, rfl⟩
      exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (gκ (h1.trans_lt h2)), Ordinal.toZFSet_mem_toZFSet_iff.mpr (gκ h2)⟩, j, l, h1, h2, rfl⟩
  obtain ⟨E, hR⟩ := H R fun w hw => (ZFSet.mem_sep.mp hw).1
  obtain ⟨ν, ν0, -, h1, h2, h3, h4⟩ := exists_big E i (Order.succ (typeLT Ω).card).ord 0
  have L : Order.IsSuccLimit ν.ord := isSuccLimit_ord ν0.le
  have κν : typeLT Ω < ν.ord := κi.trans h2
  have mR := lev_mono h1.le hR
  have t := lev_transitive (V := fam U) ν.ord
  have mκ : (typeLT Ω).toZFSet ∈ Lev (fam U) ν.ord := (ord_mem _ _).mpr κν
  have dN := dl_nt (V := fam U) mR κν
  have N1 : ∀ f ∈ Lev (fam U) ν.ord, nt (typeLT Ω) R f ∈ Lev (fam U) (Order.succ (typeLT Ω).card).ord := fun f hf => by
    obtain ⟨y, hy, ey⟩ := Dl.cut (V := fam U) (a := ν.ord) (Q := fun x => ∃ y : Lev (fam U) ν.ord, y.1 = nt (typeLT Ω) R f ∧ x ∈ y.1)
      (Df.ex (Q := fun (v : Fin 1 → Lev (fam U) ν.ord) (y : Lev (fam U) ν.ord) => y.1 = nt (typeLT Ω) R f ∧ (v 0).1 ∈ y.1)
        ((((dN.rename (![2, 1] : Fin 2 → Fin 3)).fix (⟨f, hf⟩ : Lev (fam U) ν.ord)).congr fun v => Iff.rfl).and (Dl.mem 0 1)))
    have sub : nt (typeLT Ω) R f ⊆ (typeLT Ω).toZFSet := fun x hx => (ZFSet.mem_sep.mp hx).1
    -- each subset of κ is in L[V]
    obtain ⟨E', hE⟩ := H (ZFSet.sep (fun w => ∃ x ∈ nt (typeLT Ω) R f, w = ZFSet.pair (0 : Ordinal.{u}).toZFSet x) (ZFSet.prod (typeLT Ω).toZFSet (typeLT Ω).toZFSet)) fun w hw => (ZFSet.mem_sep.mp hw).1
    obtain ⟨b, Lb, Eb, κb⟩ := exists_above E' (typeLT Ω)
    have r := row_lev U Lb κb (lev_mono Eb.le hE) (a := 0) (kap_lim U).bot_lt
    have e : row (ZFSet.sep (fun w => ∃ x ∈ nt (typeLT Ω) R f, w = ZFSet.pair (0 : Ordinal.{u}).toZFSet x) (ZFSet.prod (typeLT Ω).toZFSet (typeLT Ω).toZFSet)) (typeLT Ω) 0 = nt (typeLT Ω) R f := by
      ext x
      rw [mem_row, ZFSet.mem_sep, ZFSet.pair_mem_prod]
      constructor
      · rintro ⟨-, -, x', hx, e⟩; rw [(pair_iff.mp e).2]; exact hx
      · intro hx; exact ⟨sub hx, ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_lim U).bot_lt, sub hx⟩, x, hx, rfl⟩
    rw [e] at r
    exact in_one U r (kap_sub U sub)
  have F0 := fn_mem hV ν0 κν h3 N1 dN i h2
  -- the recursion gives g
  have val : ∀ j < i, sq (nt (typeLT Ω) R) j = (g j).toZFSet := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hj
      have ef : fn (sq (nt (typeLT Ω) R)) j = fn (fun l => (g l).toZFSet) j := fn_congr fun l hl => ih l hl (hl.trans hj)
      rw [sq_eq, ef]
      have good (a : ZFSet.{u}) : (ZFSet.pair a a ∈ R ∧ ∀ b ∈ (typeLT Ω).toZFSet, (ZFSet.pair b a ∈ R ∧ b ≠ a) ↔ ∃ l, ZFSet.pair l b ∈ fn (fun l => (g l).toZFSet) j) ↔ a = (g j).toZFSet := by
        have rng (b : ZFSet.{u}) : (∃ l, ZFSet.pair l b ∈ fn (fun l => (g l).toZFSet) j) ↔ ∃ l < j, b = (g l).toZFSet := by
          constructor
          · rintro ⟨l, h⟩; obtain ⟨l', h1, h2⟩ := mem_fn.mp h; exact ⟨l', h1, (pair_iff.mp h2).2⟩
          · rintro ⟨l, h1, rfl⟩; exact ⟨_, mem_fn.mpr ⟨l, h1, rfl⟩⟩
        have pre {k} (hk : k < i) (b : ZFSet.{u}) : (ZFSet.pair b (g k).toZFSet ∈ R ∧ b ≠ (g k).toZFSet) ↔ ∃ l < k, b = (g l).toZFSet := by
          rw [eR]
          constructor
          · rintro ⟨⟨l, k', h1, h2, h3, h4⟩, ne⟩
            obtain rfl := gi hk h2 (Ordinal.toZFSet_injective h4)
            exact ⟨l, h1.lt_of_ne (by rintro rfl; exact ne h3), h3⟩
          · rintro ⟨l, hl, rfl⟩
            exact ⟨⟨l, k, hl.le, hk, rfl, rfl⟩, fun e => hl.ne (gi (hl.trans hk) hk (Ordinal.toZFSet_injective e))⟩
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨-, k, -, hk, -, rfl⟩ := eR.mp h1
          have h2 (l : Ordinal.{u}) (hl : l < i) : l < k ↔ l < j := by
            have := h2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (gκ hl))
            rw [pre hk, rng] at this
            constructor
            · intro q; obtain ⟨l', h, e⟩ := this.mp ⟨l, q, rfl⟩
              rwa [gi hl (h.trans hj) (Ordinal.toZFSet_injective e)]
            · intro q; obtain ⟨l', h, e⟩ := this.mpr ⟨l, q, rfl⟩
              rwa [gi hl (h.trans hk) (Ordinal.toZFSet_injective e)]
          congr 1; congr 1
          exact le_antisymm (not_lt.mp fun q => lt_irrefl _ ((h2 j hj).mp q)) (not_lt.mp fun q => lt_irrefl _ ((h2 k hk).mpr q))
        · rintro rfl
          exact ⟨eR.mpr ⟨j, j, le_rfl, hj, rfl, rfl⟩, fun b _ => (pre hj b).trans (rng b).symm⟩
      ext x
      rw [nt, ZFSet.mem_sep]
      constructor
      · rintro ⟨-, a, -, h1, h2⟩; rwa [← (good a).mp h2]
      · intro hx
        have ma : (g j).toZFSet ∈ (typeLT Ω).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (gκ hj)
        obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (ho.trans (gκ hj)), _, ma, hx, (good _).mpr rfl⟩
  rw [fn_congr val] at F0
  set F := fn (fun l => (g l).toZFSet) i with eF
  have mF {l a : ZFSet.{u}} : ZFSet.pair l a ∈ F ↔ ∃ j < i, l = j.toZFSet ∧ a = (g j).toZFSet := by
    rw [eF, mem_fn]; simp only [pair_iff]
  -- the inverse, made total
  let S := Lev (fam U) ν.ord
  have mi : i.toZFSet ∈ Lev (fam U) ν.ord := (ord_mem _ _).mpr h2
  have m0 : (∅ : ZFSet.{u}) ∈ S := by simpa using (ord_mem (V := fam U) ν.ord 0).mpr L.bot_lt
  obtain ⟨h, hh, eh⟩ := Dl.cut (V := fam U) (a := ν.ord) (Q := fun w => ∃ a l : S, a.1 ∈ (typeLT Ω).toZFSet ∧ l.1 ∈ i.toZFSet ∧ w = ZFSet.pair a.1 l.1 ∧ (ZFSet.pair l.1 a.1 ∈ F ∨ l.1 = ∅ ∧ ¬ ∃ l' : S, ZFSet.pair l'.1 a.1 ∈ F))
    (Df.ex (Q := fun (v : Fin 1 → S) (a : S) => ∃ l : S, a.1 ∈ (typeLT Ω).toZFSet ∧ l.1 ∈ i.toZFSet ∧ (v 0).1 = ZFSet.pair a.1 l.1 ∧ (ZFSet.pair l.1 a.1 ∈ F ∨ l.1 = ∅ ∧ ¬ ∃ l' : S, ZFSet.pair l'.1 a.1 ∈ F))
      (Df.ex (Q := fun (v : Fin 2 → S) (l : S) => (v 1).1 ∈ (typeLT Ω).toZFSet ∧ l.1 ∈ i.toZFSet ∧ (v 0).1 = ZFSet.pair (v 1).1 l.1 ∧ (ZFSet.pair l.1 (v 1).1 ∈ F ∨ l.1 = ∅ ∧ ¬ ∃ l' : S, ZFSet.pair l'.1 (v 1).1 ∈ F))
        ((Dl.memc mκ 1).and ((Dl.memc mi 2).and ((Dl.pair t 0 1 2).and ((Dl.atc t F0 2 1).or ((Dl.eqc m0 2).and (Df.not (Df.ex (Q := fun (v : Fin 3 → S) (l' : S) => ZFSet.pair l'.1 (v 1).1 ∈ F) (Dl.atc t F0 3 1))))))))))
  have i0 : 0 < i := (kap_lim U).bot_lt.trans κi
  have key {a j : Ordinal.{u}} (ha : a < typeLT Ω) (hj : j < i) : ZFSet.pair a.toZFSet j.toZFSet ∈ h ↔ a = g j ∨ j = 0 ∧ ∀ l < i, a ≠ g l := by
    have ma : a.toZFSet ∈ S := (ord_mem _ _).mpr (ha.trans κν)
    have mj : j.toZFSet ∈ S := (ord_mem _ _).mpr (hj.trans h2)
    have e1 : ZFSet.pair j.toZFSet a.toZFSet ∈ F ↔ a = g j := by
      rw [mF]
      constructor
      · rintro ⟨j', -, h1, h2⟩; rw [Ordinal.toZFSet_injective h1]; exact Ordinal.toZFSet_injective h2
      · rintro rfl; exact ⟨j, hj, rfl, rfl⟩
    have e2 : (∃ l' : S, ZFSet.pair l'.1 a.toZFSet ∈ F) ↔ ∃ l < i, a = g l := by
      constructor
      · rintro ⟨l', h⟩; obtain ⟨l, h1, -, h2⟩ := mF.mp h; exact ⟨l, h1, Ordinal.toZFSet_injective h2⟩
      · rintro ⟨l, hl, rfl⟩; exact ⟨⟨_, (ord_mem _ _).mpr (hl.trans h2)⟩, mF.mpr ⟨l, hl, rfl, rfl⟩⟩
    have e3 : j.toZFSet = ∅ ↔ j = 0 := by rw [← Ordinal.toZFSet_zero]; exact Ordinal.toZFSet_injective.eq_iff
    have e4 : (¬ ∃ l < i, a = g l) ↔ ∀ l < i, a ≠ g l := by push Not; rfl
    rw [eh]
    constructor
    · rintro ⟨-, a', l', -, -, e, h⟩
      obtain ⟨q1, q2⟩ := pair_iff.mp e
      rw [← q1, ← q2, e1, e2, e3, e4] at h; exact h
    · intro h
      exact ⟨pair_lim L ma mj, ⟨_, ma⟩, ⟨_, mj⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr hj, rfl, by rw [e1, e2, e3, e4]; exact h⟩
  refine ⟨_, h, hh, fun w hw => ?_, fun a ha => ?_, fun j hj => ⟨g j, gκ hj, (key (gκ hj) hj).mpr (.inl rfl)⟩⟩
  · obtain ⟨-, a, l, h1, h2, h3, -⟩ := (eh w).mp hw
    obtain ⟨a', ha, e1⟩ := Ordinal.mem_toZFSet_iff.mp h1
    obtain ⟨l', hl, e2⟩ := Ordinal.mem_toZFSet_iff.mp h2
    exact ⟨a', ha, l', hl, by rw [h3, e1, e2]⟩
  · by_cases q : ∃ l < i, a = g l
    · obtain ⟨l, hl, rfl⟩ := q
      refine ⟨l, ⟨hl, (key ha hl).mpr (.inl rfl)⟩, fun j ⟨hj, k⟩ => ?_⟩
      rcases (key ha hj).mp k with k | ⟨-, k⟩
      · exact (gi hl hj k).symm
      · exact absurd rfl (k l hl)
    · have q' : ∀ l < i, a ≠ g l := fun l hl e => q ⟨l, hl, e⟩
      refine ⟨0, ⟨i0, (key ha i0).mpr (.inr ⟨rfl, q'⟩)⟩, fun j ⟨hj, k⟩ => ?_⟩
      rcases (key ha hj).mp k with k | ⟨k, -⟩
      · exact absurd k (q' j hj)
      · exact k

/-- **An upper bound.** In a family of levels as in `disagree_plus`, the sets y i are different subsets of κ in L[V]. -/
theorem family_inj {I : Type v} [LinearOrder I] {W : I → Set ZFSet.{u}} {d : I → Ordinal.{u}} {y : I → ZFSet.{u}} (h1 : ∀ i, Bad U (W i) (d i) (y i)) (h2 : ∀ i j, i < j → Dgr (W i) (d i) (W j) (d j) (y i)) :
    Function.Injective y ∧ ∀ i, y i ⊆ (typeLT Ω).toZFSet ∧ ∃ E, y i ∈ Lev (fam U) E := by
  have key {i j} (l : i < j) : y i ≠ y j := fun e => (h2 i j l).2.2.2 (e ▸ (h1 j).big)
  refine ⟨fun i j e => ?_, fun i => ⟨(h1 i).small.normal.sub _ (h1 i).big, _, (h1 i).memV⟩⟩
  rcases lt_trichotomy i j with l | l | l
  · exact absurd e (key l)
  · exact l
  · exact absurd e.symm (key l)

end Main
end Mny
end LogicUnity.CrossRepo.MainCoitPart
