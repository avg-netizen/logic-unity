import LogicUnity.CrossRepo.RoadOneMeasureInsideTruth

/-!
# Tuples of ordinals below κ with increasing indices, as one set

`W n u a t`: u is the code of n + 1 ordinals s_0, ..., s_n below κ, a the code of increasing indices i_0 < ... < i_n, and t the set of the pairs (i_j, s_j). With t one can compare tuples over different
sets of indices by inclusion only. **`tp_set`**: the set of the (n, (u, (a, t))) is in L[V'], for every V'.
-/

namespace LogicUnity.CrossRepo.PlainMeas.Inside
open Cardinal Ordinal Set
open MainCoitPart MainCoitPart.Rel MainCoitPart.Cert
open MainCoitPart.Dir.Ale

set_option autoImplicit false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {I : Type u} [LinearOrder I] [WellFoundedLT I]

/-- The code of a tuple of indices. -/
noncomputable def itup {n : ℕ} (i : Fin n → I) : ZFSet.{u} := otup fun j => place (i j)

theorem itup_snoc {n : ℕ} (i : Fin (n+1) → I) (l : I) : itup (MainCoitPart.sn i l) = ZFSet.pair (itup i) (place l).toZFSet := by
  change ZFSet.pair (ztup (Fin.init fun j => (place (MainCoitPart.sn i l j)).toZFSet)) (place (MainCoitPart.sn i l (Fin.last _))).toZFSet = _
  congr 1
  · refine congrArg ztup (funext fun j => ?_)
    simp [Fin.init]
  · simp

theorem itup_inj {n : ℕ} {i j : Fin n → I} (h : itup i = itup j) : i = j := funext fun r => place_inj (congrFun (otup_inj h) r)

/-- A pair is not an ordinal. -/
theorem pair_ne {x y : ZFSet.{u}} {o : Ordinal.{u}} : ZFSet.pair x y ≠ o.toZFSet := fun h => by
  have h1 : ({x} : ZFSet.{u}) ∈ o.toZFSet := by rw [← h, ZFSet.pair]; exact ZFSet.mem_pair.mpr (.inl rfl)
  have h0 : (0 : Ordinal.{u}).toZFSet ∈ o.toZFSet := by
    obtain ⟨l, hl, -⟩ := Ordinal.mem_toZFSet_iff.mp h1
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (zero_le.trans_lt hl)
  rw [← h, ZFSet.pair, Ordinal.toZFSet_zero, ZFSet.mem_pair] at h0
  rcases h0 with e | e
  · exact ZFSet.notMem_empty x (e ▸ ZFSet.mem_singleton.mpr rfl)
  · exact ZFSet.notMem_empty x (e ▸ ZFSet.mem_pair.mpr (.inl rfl))

/-- The code of a tuple of ordinals gives the length. -/
theorem otup_len : ∀ {n m : ℕ} {s : Fin (n+1) → Ordinal.{u}} {t : Fin (m+1) → Ordinal.{u}}, otup s = otup t → n = m
  | 0, 0, _, _, _ => rfl
  | 0, _+1, _, _, h => absurd h.symm pair_ne
  | _+1, 0, _, _, h => absurd h pair_ne
  | n+1, m+1, s, t, h => congrArg (· + 1) (otup_len (n := n) (m := m) (s := fun j => s j.castSucc) (t := fun j => t j.castSucc) (ZFSet.pair_inj.mp h).1)

/-- t is the set of the pairs (i_j, s_j). -/
def Gr {n : ℕ} (s : Fin n → Iio c) (i : Fin n → I) (t : ZFSet.{u}) : Prop := ∀ z, z ∈ t ↔ ∃ j, z = ZFSet.pair (place (i j)).toZFSet (place (s j).1).toZFSet

variable (c I) in
/-- A tuple with its indices. -/
def W (n : ℕ) (q a t : ZFSet.{u}) : Prop := ∃ (s : Fin (n+1) → Iio c) (i : Fin (n+1) → I), StrictMono i ∧ q = otup (pl c s) ∧ a = itup i ∧ Gr s i t

variable (c I) in
def Tp (n : ℕ) (p : ZFSet.{u}) : Prop := ∃ q a t, p = ZFSet.pair q (ZFSet.pair a t) ∧ W c I n q a t

theorem tp_iff {n : ℕ} {q a t : ZFSet.{u}} : Tp c I n (ZFSet.pair q (ZFSet.pair a t)) ↔ W c I n q a t := by
  constructor
  · rintro ⟨q', a', t', e, h⟩
    obtain ⟨rfl, e'⟩ := ZFSet.pair_inj.mp e
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e'
    exact h
  · exact fun h => ⟨_, _, _, rfl, h⟩

omit [WellFoundedLT I] in
theorem mono_snoc {n : ℕ} {i : Fin n → I} (h : StrictMono i) {l : I} (k : ∀ j, i j < l) : StrictMono (MainCoitPart.sn i l) := by
  intro x y
  refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun x => ?_) x
  refine Fin.lastCases (fun _ => ?_) (fun y q => ?_) y
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact k x
  · simp only [Fin.snoc_castSucc]; exact h (Fin.castSucc_lt_castSucc_iff.mp q)

theorem gr_snoc {n : ℕ} {s : Fin n → Iio c} {i : Fin n → I} {t t' : ZFSet.{u}} (h : Gr s i t') (x : Iio c) (l : I) :
    Gr (MainCoitPart.sn s x) (MainCoitPart.sn i l) t ↔ ∀ z, z ∈ t ↔ z ∈ t' ∨ z = ZFSet.pair (place l).toZFSet (place x.1).toZFSet := by
  refine forall_congr' fun z => iff_congr Iff.rfl ?_
  rw [Fin.exists_fin_succ', h z]
  simp

section Mem
variable (V' : Set ZFSet.{u}) {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) (lc : place c ≤ l) (lI : typeLT I ≤ l)
include hl

include lc in
theorem otup_lev {n : ℕ} (s : Fin n → Iio c) : otup (pl c s) ∈ Lev V' l := ztup_mem hl fun j => lev_mono lc (place_lev' (s j))
include lI in
theorem itup_lev {n : ℕ} (i : Fin n → I) : itup i ∈ Lev V' l := ztup_mem hl fun j => (ord_mem _ _).mpr ((typein_lt_type _ _).trans_le lI)

include lc lI in
theorem gr_lev : ∀ {n : ℕ} (s : Fin n → Iio c) (i : Fin n → I), ∃ t ∈ Lev V' l, Gr s i t
  | 0, s, i => by
    haveI : Fact (Order.IsSuccLimit l) := ⟨hl⟩
    exact ⟨∅, (BF.emp (k := 0)).into (v := Fin.elim0) fun i => i.elim0, fun z => ⟨fun h => absurd h (ZFSet.notMem_empty z), fun h => h.elim fun j _ => j.elim0⟩⟩
  | n+1, s, i => by
    haveI : Fact (Order.IsSuccLimit l) := ⟨hl⟩
    obtain ⟨t, ht, k⟩ := gr_lev (fun j => s j.castSucc) fun j => i j.castSucc
    have m1 : (place (i (Fin.last n))).toZFSet ∈ Lev V' l := (ord_mem _ _).mpr ((typein_lt_type _ _).trans_le lI)
    have m2 : (place (s (Fin.last n)).1).toZFSet ∈ Lev V' l := lev_mono lc (place_lev' _)
    refine ⟨t ∪ {ZFSet.pair (place (i (Fin.last n))).toZFSet (place (s (Fin.last n)).1).toZFSet}, (BF.uni (k := 0) (.cst ht) (.sing (.pair (.cst m1) (.cst m2)))).into (v := Fin.elim0) fun i => i.elim0, fun z => ?_⟩
    rw [ZFSet.mem_union, ZFSet.mem_singleton, k z, Fin.exists_fin_succ']

theorem pair_lev {x y : ZFSet.{u}} (hx : x ∈ Lev V' l) (hy : y ∈ Lev V' l) : ZFSet.pair x y ∈ Lev V' l := by
  haveI : Fact (Order.IsSuccLimit l) := ⟨hl⟩
  exact (BF.pair (k := 0) (.cst hx) (.cst hy)).into (v := Fin.elim0) fun i => i.elim0
end Mem

/-- The formula for the set of tuples; the parameters are κ, the order type of the indices, and a transitive set. -/
def ZW (k O X p : ZFSet.{u}) : Prop := ∃ x ∈ k, ∃ j ∈ O, ∃ q ∈ X, ∃ e ∈ X, ∃ t ∈ X, p = ZFSet.pair x q ∧ q = ZFSet.pair j t ∧ e = ZFSet.pair j x ∧ (∀ z ∈ t, z = e) ∧ e ∈ t
def NW (k O X τ g p : ZFSet.{u}) : Prop := ∃ u' ∈ X, ∃ a' ∈ X, ∃ t' ∈ X, ∃ q' ∈ X, ∃ p' ∈ X, ∃ x ∈ k, ∃ j ∈ O, ∃ r ∈ X, ∃ a ∈ X, ∃ t ∈ X, ∃ q ∈ X, ∃ e ∈ X,
  p' = ZFSet.pair u' q' ∧ q' = ZFSet.pair a' t' ∧ ZFSet.pair τ p' ∈ g ∧ (∀ z ∈ t', ∃ l ∈ j, ∃ y ∈ k, z = ZFSet.pair l y) ∧ r = ZFSet.pair u' x ∧ a = ZFSet.pair a' j ∧ e = ZFSet.pair j x ∧
  (∀ z ∈ t, z ∈ t' ∨ z = e) ∧ (∀ z ∈ t', z ∈ t) ∧ e ∈ t ∧ q = ZFSet.pair a t ∧ p = ZFSet.pair r q
def QW (_ : Set ZFSet.{u}) (a : Fin 7 → ZFSet.{u}) : Prop :=
  (∀ z ∈ a 5, False) ∧ ZW (a 0) (a 1) (a 2) (a 4) ∨ ∃ τ ∈ a 5, (∀ z ∈ a 5, z ∈ τ ∨ z = τ) ∧ NW (a 0) (a 1) (a 2) τ (a 6) (a 4)

theorem uf_qw : Uf.{u} 7 QW := by unfold QW ZW NW; uf

theorem tp_eqn (V' : Set ZFSet.{u}) {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) (lc : place c ≤ l) (lI : typeLT I ≤ l) :
    Eqn QW V' ![(place c).toZFSet, (typeLT I).toZFSet, bx V' l, bx V' l] (bx V' l) fun σ p => ∃ n : ℕ, σ = n ∧ Tp c I n p := by
  have mp {x y : ZFSet.{u}} (hx : x ∈ Lev V' l) (hy : y ∈ Lev V' l) := pair_lev V' hl hx hy
  have oI (i : I) : (place i).toZFSet ∈ (typeLT I).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ i)
  have mI (i : I) : (place i).toZFSet ∈ Lev V' l := (ord_mem _ _).mpr ((typein_lt_type _ i).trans_le lI)
  have mc (x : Iio c) : (place x.1).toZFSet ∈ Lev V' l := lev_mono lc (place_lev' x)
  have Io {j : ZFSet.{u}} (h : j ∈ (typeLT I).toZFSet) : ∃ i : I, j = (place i).toZFSet := by
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    obtain ⟨i, rfl⟩ := place_onto ho
    exact ⟨i, rfl⟩
  refine nat_eqn (Z := ZW (place c).toZFSet (typeLT I).toZFSet (bx V' l)) (N := NW (place c).toZFSet (typeLT I).toZFSet (bx V' l)) (fun p σ g => Iff.rfl) (fun p hp => ?_) (fun n g hg p hp => ?_) ?_
  · constructor
    · rintro ⟨q, a, t, rfl, s, i, hi, rfl, rfl, k⟩
      have hp := mem_bx.mp hp
      obtain ⟨t', ht', k'⟩ := gr_lev V' hl lc lI s i
      obtain rfl : t = t' := ZFSet.ext fun z => (k z).trans (k' z).symm
      refine ⟨_, mem_kap.mpr ⟨s 0, rfl⟩, _, oI (i 0), _, mem_bx.mpr (mp (mI _) ht'), _, mem_bx.mpr (mp (mI _) (mc _)), t, mem_bx.mpr ht', rfl, rfl, rfl, fun z hz => ?_, (k _).mpr ⟨0, rfl⟩⟩
      obtain ⟨j, rfl⟩ := (k z).mp hz
      obtain rfl : j = 0 := Fin.ext (by have := j.2; change j.1 = 0; omega)
      rfl
    · rintro ⟨x, hx, j, hj, q, -, e, -, t, -, rfl, rfl, rfl, h1, h2⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp hx
      obtain ⟨i, rfl⟩ := Io hj
      refine ⟨_, _, _, rfl, fun _ => x, fun _ => i, fun a b h => absurd h (by have := a.2; have := b.2; rw [Fin.lt_def]; omega), rfl, rfl, fun z => ⟨fun h => ⟨0, h1 z h⟩, ?_⟩⟩
      rintro ⟨-, rfl⟩; exact h2
  · constructor
    · rintro ⟨q, a, t, rfl, s, i, hi, rfl, rfl, k⟩
      obtain ⟨t2, ht2, k2⟩ := gr_lev V' hl lc lI s i
      obtain rfl : t = t2 := ZFSet.ext fun z => (k z).trans (k2 z).symm
      obtain ⟨t', ht', k'⟩ := gr_lev V' hl lc lI (s ∘ Fin.castSucc) (i ∘ Fin.castSucc)
      have m1 := otup_lev V' hl lc (s ∘ Fin.castSucc)
      have m2 := itup_lev V' hl lI (i ∘ Fin.castSucc)
      have e1 : otup (pl c s) = ZFSet.pair (otup (pl c (s ∘ Fin.castSucc))) (place (s (Fin.last _)).1).toZFSet := by rw [← otup_snoc, MainCoitPart.sn_init]
      have e2 : itup i = ZFSet.pair (itup (i ∘ Fin.castSucc)) (place (i (Fin.last _))).toZFSet := by rw [← itup_snoc, MainCoitPart.sn_init]
      rw [← MainCoitPart.sn_init s, ← MainCoitPart.sn_init i, gr_snoc k'] at k
      have mt := mp (itup_lev V' hl lI i) ht2
      refine ⟨_, mem_bx.mpr m1, _, mem_bx.mpr m2, t', mem_bx.mpr ht', _, mem_bx.mpr (mp m2 ht'), _, mem_bx.mpr (mp m1 (mp m2 ht')), _, mem_kap.mpr ⟨s (Fin.last _), rfl⟩, _, oI (i (Fin.last _)),
        _, mem_bx.mpr (otup_lev V' hl lc s), _, mem_bx.mpr (itup_lev V' hl lI i), t, mem_bx.mpr ht2, _, mem_bx.mpr mt, _, mem_bx.mpr (mp (mI (i (Fin.last _))) (mc (s (Fin.last _)))),
        rfl, rfl, (hg _ (mem_bx.mpr (mp m1 (mp m2 ht')))).mpr (tp_iff.mpr ⟨_, _, hi.comp Fin.strictMono_castSucc, rfl, rfl, k'⟩), fun z hz => ?_, e1, e2, rfl, fun z hz => (k z).mp hz,
        fun z hz => (k z).mpr (.inl hz), (k _).mpr (.inr rfl), rfl, rfl⟩
      obtain ⟨j, rfl⟩ := (k' z).mp hz
      exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr (hi (Fin.castSucc_lt_last j))), _, mem_kap.mpr ⟨_, rfl⟩, rfl⟩
    · rintro ⟨u', -, a', -, t', -, q', -, p', hp', x, hx, j, hj, r, -, a, -, t, -, q, -, e, -, rfl, rfl, h1, h2, rfl, rfl, rfl, h3, h4, h5, rfl, rfl⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp hx
      obtain ⟨i0, rfl⟩ := Io hj
      obtain ⟨s, i, hi, rfl, rfl, k⟩ := tp_iff.mp ((hg _ hp').mp h1)
      refine tp_iff.mpr ⟨MainCoitPart.sn s x, MainCoitPart.sn i i0, mono_snoc hi fun j => ?_, (otup_snoc s x).symm, (itup_snoc i i0).symm, (gr_snoc k x i0).mpr fun z => ⟨h3 z, ?_⟩⟩
      · obtain ⟨o, ho, y, -, e⟩ := h2 _ ((k _).mpr ⟨j, rfl⟩)
        rw [← (ZFSet.pair_inj.mp e).1] at ho
        exact place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp ho)
      · rintro (h | rfl)
        · exact h4 z h
        · exact h5
  · rintro τ g p h ⟨u', -, a', -, t', -, q', -, p', hp', x, hx, j, hj, r, -, a, -, t, -, q, -, e, -, -, -, h1, -⟩
    exact h p' hp' h1

/-- **The set of the tuples with their indices is in L[V'].** -/
theorem tp_set (V' : Set ZFSet.{u}) {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) (lc : place c < l) (lI : typeLT I < l) :
    rg (fun σ p => ∃ n : ℕ, σ = n ∧ Tp c I n p) (bx V' l) ω ∈ Lev V' (Order.succ l + ω + ω) :=
  rec_mem uf_qw (tp_eqn V' hl lc.le lI.le) (fun i => by
    fin_cases i
    · exact lev_mono (Order.le_succ l) ((ord_mem _ _).mpr lc)
    · exact lev_mono (Order.le_succ l) ((ord_mem _ _).mpr lI)
    · exact bx_mem V' l
    · exact bx_mem V' l) (bx_mem V' l) ω

end LogicUnity.CrossRepo.PlainMeas.Inside

#print axioms LogicUnity.CrossRepo.PlainMeas.Inside.tp_set
