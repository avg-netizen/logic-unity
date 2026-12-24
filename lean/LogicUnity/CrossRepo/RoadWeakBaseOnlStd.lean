import LogicUnity.CrossRepo.RoadWeakBaseLokStd

/-!
# WEAK BASE: on ℕ, `Lies` and `Few` of the models against `Level.Lies` and `Level.Few` of `rep S`

`Lsn.lies_*` and `Lsn.few_*` speak of data of closed tuples of names, `Level.Lies` and `Level.Few` of patterns and their copies. On ℕ, for the worlds with names (`Sys S`):

* **`cop_dat`**: if y names a copy of the pattern P and has the datum Q, then in every world with names the copies of P are the points of the closed tuples with the datum Q.
* **`lies_core`**: so "every closed tuple with the datum of y looks the same as y" says the same as "every copy of P is `Same`". `liesM_true`, `liesB_true`: for the two maps.
* **`few_core`**: for n > 0, Q ↦ "the points of the closed tuples with the datum Q" is a bijection from the data of closed n-tuples to the families of copies of patterns with n points that are not empty in all worlds with names. **`few_fin`**: so the one set is finite iff the other is. `fewM_true`, `fewB_true`.

`Level.Lies` and `Level.Few` quantify over all worlds of the level, here only the worlds with names occur; and for ξ ↦ β + ξ one ordinal β is fixed, as in the level.
-/

namespace LogicUnity.CrossRepo.WeakBase.Onl
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Omr LogicUnity.CrossRepo.WeakBase.Std LogicUnity.CrossRepo.WeakBase.Lsn LogicUnity.CrossRepo.WeakBase.Lst LogicUnity.CrossRepo.WeakBase.Lok Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (rep ClS IsoS CopyE)

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {S : Ordinal.{0} → Ordinal.{0}} (hS : StrictMono S) (W : Sys S)

/-- The points of the closed tuples with the datum Q, in each world with names. -/
def ptsOf (n : ℕ) (Q : ℕ) (j : W.I) : Set (Fin n → Iio (ω ^ W.κ j)) := {c | ∃ y, (W.Cl j y ∧ W.Dat j Q y) ∧ W.Pn j y c}
/-- The families of copies of the patterns with n points, in the worlds with names: `Level.copyFam` there. -/
def famN (n : ℕ) : Set (∀ j : W.I, Set (Fin n → Iio (ω ^ W.κ j))) := {C | ∃ p, ∃ e : (rep S).size p = n, C = fun j => {c | (rep S).Copy p (ω ^ W.κ j : Ordinal.{0}) (c ∘ Fin.cast e)}}
/-- The data of the closed tuples with n members. -/
def datN (n : ℕ) : Set ℕ := {Q | ∃ i y, (W.Cl i y ∧ W.Dat i Q y) ∧ ln y = n}

/-- `famN` is `Level.copyFam`, restricted to the worlds with names. -/
theorem famN_eq (n : ℕ) : famN W n = (fun C (j : W.I) => C (ω ^ W.κ j : Ordinal.{0})) '' (rep S).copyFam n := by
  ext C
  constructor
  · rintro ⟨p, e, rfl⟩; exact ⟨_, ⟨p, e, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, e, rfl⟩, rfl⟩; exact ⟨p, e, rfl⟩

include hS
/-- **The copies of P are the closed tuples with the datum of one copy.** -/
theorem cop_dat {i : W.I} {P : (rep S).Pat} {a : Fin ((rep S).size P) → Iio (ω ^ W.κ i)} (p0 : 0 < (rep S).size P) (ha : (rep S).Copy P (ω ^ W.κ i : Ordinal.{0}) a) {y Q : ℕ} (N : W.Pn i y a) (d : W.Dat i Q y) (j : W.I)
    (c : Fin ((rep S).size P) → Iio (ω ^ W.κ j)) : (rep S).Copy P (ω ^ W.κ j : Ordinal.{0}) c ↔ c ∈ ptsOf W ((rep S).size P) Q j := by
  have hy := cl_core hS W p0 ha N
  have r : W.V i y = range a := W.vs_range N.1.2.1 N.2
  have cy := (W.cl (W.tup hy)).mp hy
  constructor
  · intro hc
    obtain ⟨y', N'⟩ := W.pn_ex c
    have hy' := cl_core hS W p0 hc N'
    have r' : W.V j y' = range c := W.vs_range N'.1.2.1 N'.2
    have I := (MainBenchMrp.rep_iso hS (finite_range a) (.inr (r ▸ cy)) (.inr (r' ▸ (W.cl (W.tup hy')).mp hy'))).mp ⟨P, a, c, ha, hc, rfl, rfl⟩
    obtain ⟨Q', k, k'⟩ := (W.iso hy hy').mpr (by rw [show vs (W.φ i) (W.κ i) y = _ from r, show vs (W.φ j) (W.κ j) y' = _ from r']; exact I)
    exact ⟨y', ⟨hy', W.uq d k ▸ k'⟩, N'⟩
  · rintro ⟨y', ⟨hy', d'⟩, N'⟩
    have r' : W.V j y' = range c := W.vs_range N'.1.2.1 N'.2
    have I := (W.iso hy hy').mp ⟨Q, d, d'⟩
    rw [show vs (W.φ i) (W.κ i) y = _ from r, show vs (W.φ j) (W.κ j) y' = _ from r'] at I
    exact copy_of_iso hS ha (inct_pn W N' (W.tup hy')) (.inr (r' ▸ (W.cl (W.tup hy')).mp hy')) I

/-- **`Lies`: the datum determines what closed tuples look like iff the pattern determines what its copies look like.** -/
theorem lies_core {i : W.I} {P : (rep S).Pat} {a : Fin ((rep S).size P) → Iio (ω ^ W.κ i)} (p0 : 0 < (rep S).size P) (ha : (rep S).Copy P (ω ^ W.κ i : Ordinal.{0}) a) {y Q : ℕ} (N : W.Pn i y a) (d : W.Dat i Q y) :
    (∀ j y', W.Cl j y' → W.Dat j Q y' → Look W i j y y') ↔ ∀ (j : W.I) (c : Fin ((rep S).size P) → Iio (ω ^ W.κ j)), (rep S).Copy P (ω ^ W.κ j : Ordinal.{0}) c → (rep S).Same a c := by
  constructor
  · intro H j c hc
    obtain ⟨y', ⟨h1, h2⟩, N'⟩ := (cop_dat hS W p0 ha N d j c).mp hc
    exact (look_core hS W N N').mp (H j y' h1 h2)
  · intro H j y' h1 h2
    obtain ⟨P', c', hc', N'⟩ := pat_core hS W h1
    -- y′ has as many members as y
    have hy := cl_core hS W p0 ha N
    have r : W.V i y = range a := W.vs_range N.1.2.1 N.2
    have r' : W.V j y' = range c' := W.vs_range N'.1.2.1 N'.2
    have I := (W.iso hy h1).mp ⟨Q, d, h2⟩
    have e : (rep S).size P' = (rep S).size P := by
      obtain ⟨f, -⟩ := I
      have k := Nat.card_congr f.toEquiv
      rw [show vs (W.φ i) (W.κ i) y = _ from r, show vs (W.φ j) (W.κ j) y' = _ from r', Nat.card_range_of_injective (inct_pn W N (W.tup hy)).injective, Nat.card_range_of_injective (inct_pn W N' (W.tup h1)).injective] at k
      simpa using k.symm
    have N'' : W.Pn j y' (c' ∘ Fin.cast e.symm) := ⟨⟨N'.1.1, N'.1.2.1.trans e, fun p hp => N'.1.2.2 p (show p < (rep S).size P' from e.symm ▸ hp)⟩, fun k => N'.2 (Fin.cast e.symm k)⟩
    exact (look_core hS W N N'').mpr (H j _ ((cop_dat hS W p0 ha N d j _).mpr ⟨y', ⟨h1, h2⟩, N''⟩))

/-- **`Few`: data of closed n-tuples correspond to families of copies**, for n > 0. -/
theorem few_core {n : ℕ} (n0 : 0 < n) : BijOn (ptsOf W n) (datN W n) {C ∈ famN W n | ∃ j, (C j).Nonempty} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro Q ⟨i, y, ⟨hy, d⟩, rfl⟩
    obtain ⟨P, a, ha, N⟩ := pat_core hS W hy
    have e : (rep S).size P = ln y := N.1.2.1.symm
    refine ⟨⟨P, e, ?_⟩, ?_⟩
    · funext j; ext c
      have key {n : ℕ} (e : (rep S).size P = n) (c : Fin n → Iio (ω ^ W.κ j)) : c ∈ ptsOf W n Q j ↔ (rep S).Copy P (ω ^ W.κ j : Ordinal.{0}) (c ∘ Fin.cast e) := by
        subst e; exact (cop_dat hS W (N.1.2.1 ▸ n0) ha N d j c).symm
      exact key e c
    · obtain ⟨b, hb⟩ := W.pn_of (i := i) (s := y) (m := ln y) ⟨(W.tup hy).seq, rfl, fun p hp => (W.tup hy).dom p hp⟩
      exact ⟨i, b, y, ⟨hy, d⟩, hb⟩
  · rintro Q ⟨i, y, ⟨hy, d⟩, rfl⟩ Q' - e
    obtain ⟨b, hb⟩ := W.pn_of (i := i) (s := y) (m := ln y) ⟨(W.tup hy).seq, rfl, fun p hp => (W.tup hy).dom p hp⟩
    obtain ⟨y', ⟨hy', d'⟩, hb'⟩ : b ∈ ptsOf W (ln y) Q' i := e ▸ (⟨y, ⟨hy, d⟩, hb⟩ : b ∈ ptsOf W (ln y) Q i)
    have r : W.V i y = range b := W.vs_range hb.1.2.1 hb.2
    have r' : W.V i y' = range b := W.vs_range hb'.1.2.1 hb'.2
    have I := (W.iso hy hy).mp ⟨Q, d, d⟩
    obtain ⟨R, k, k'⟩ := (W.iso hy hy').mpr (by rw [show vs (W.φ i) (W.κ i) y' = _ from r'.trans r.symm]; exact I)
    exact (W.uq d k).trans (W.uq k' d')
  · rintro C ⟨⟨P, rfl, rfl⟩, i, a, ha⟩
    obtain ⟨y, N⟩ := W.pn_ex a
    have hy := cl_core hS W n0 ha N
    obtain ⟨Q, d⟩ := W.ex hy
    refine ⟨Q, ⟨i, y, ⟨hy, d⟩, N.1.2.1⟩, ?_⟩
    funext j; ext c; exact (cop_dat hS W n0 ha N d j c).symm

/-- **The data of closed n-tuples are finitely many iff the families of copies in the worlds with names are.** -/
theorem few_fin {n : ℕ} (n0 : 0 < n) : (datN W n).Finite ↔ (famN W n).Finite := by
  have B := few_core hS W n0
  refine ⟨fun h => ?_, fun h => (h.subset (sep_subset _ _)).of_injOn B.mapsTo B.injOn⟩
  refine ((B.image_eq ▸ h.image _).union (finite_singleton fun _ => (∅ : Set _))).subset fun C hC => ?_
  by_cases c : ∃ j, (C j).Nonempty
  · exact .inl ⟨hC, c⟩
  · push Not at c; exact .inr (funext c)
/-- In particular `Level.Few` gives finite sets of data. -/
theorem few_dat (F : (rep S).Few) {n : ℕ} (n0 : 0 < n) : (datN W n).Finite := (few_fin hS W n0).mpr (famN_eq W n ▸ (F n).image _)
end

/-! ### The two maps -/

section
variable {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ) {y Q : ℕ}
include l R

/-- **ω·ξ**: the last part of `Lsn.lies_mul`, over orders with a rank function, is the last part of `Level.Lies` for `rep (ω · ·)`, in the worlds ω^(ω + κ′). -/
theorem liesM_true {P : (rep fun x : Ordinal.{0} => ω * x).Pat} {a : Fin ((rep fun x : Ordinal.{0} => ω * x).size P) → Iio (ω ^ (ω + κ))} (p0 : 0 < (rep fun x : Ordinal.{0} => ω * x).size P)
    (ha : (rep fun x : Ordinal.{0} => ω * x).Copy P (ω ^ (ω + κ) : Ordinal.{0}) a) (N : Omr.Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) y a) (d : DatM (𝔐 := standard) D L Q y) :
    (∀ (D' L' : Set ℕ) (φ' : ℕ → Ordinal.{0}) (κ' : Ordinal.{0}), Lin (𝔐 := standard) D' L' → Rk D' L' φ' κ' → ∀ y' : ℕ, ClosedM (𝔐 := standard) D' L' y' → DatM (𝔐 := standard) D' L' Q y' → LookM (𝔐 := standard) D L D' L' y y') ↔
    ∀ (D' L' : Set ℕ) (φ' : ℕ → Ordinal.{0}) (κ' : Ordinal.{0}), Lin (𝔐 := standard) D' L' → Rk D' L' φ' κ' → ∀ c : Fin ((rep fun x : Ordinal.{0} => ω * x).size P) → Iio (ω ^ (ω + κ')),
      (rep fun x : Ordinal.{0} => ω * x).Copy P (ω ^ (ω + κ') : Ordinal.{0}) c → (rep fun x : Ordinal.{0} => ω * x).Same (w := (ω ^ (ω + κ) : Ordinal.{0})) (w' := (ω ^ (ω + κ') : Ordinal.{0})) a c := by
  have K := lies_core mul_strict sysM (i := ⟨((D, L), (φ, κ)), l, R⟩) p0 ha N d
  exact ⟨fun H D' L' φ' κ' l' R' => K.mp (fun ⟨((D', L'), (φ', κ')), l', R'⟩ y' => H D' L' φ' κ' l' R' y') ⟨((D', L'), (φ', κ')), l', R'⟩,
    fun H D' L' φ' κ' l' R' => K.mpr (fun ⟨((D', L'), (φ', κ')), l', R'⟩ c => H D' L' φ' κ' l' R' c) ⟨((D', L'), (φ', κ')), l', R'⟩⟩

/-- **ξ ↦ β + ξ**: the same with `Lsn.lies_add`, over all orders with a rank function and names of the same ordinal β. -/
theorem liesB_true {B : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) {P : (rep fun x => ev φ B + x).Pat} {a : Fin ((rep fun x => ev φ B + x).size P) → Iio (ω ^ κ)} (p0 : 0 < (rep fun x => ev φ B + x).size P)
    (ha : (rep fun x => ev φ B + x).Copy P (ω ^ κ : Ordinal.{0}) a) (N : Omr.Nam D L φ y a) (d : DatB (𝔐 := standard) D L B Q y) :
    (∀ (D' L' : Set ℕ) (φ' : ℕ → Ordinal.{0}) (κ' : Ordinal.{0}) (B' : ℕ), Lin (𝔐 := standard) D' L' → Rk D' L' φ' κ' → B' ∈ Pw (𝔐 := standard) D' L' → ev φ' B' = ev φ B → ∀ y' : ℕ, ClosedB (𝔐 := standard) D' L' B' y' → DatB (𝔐 := standard) D' L' B' Q y' →
      LookB (𝔐 := standard) D L B D' L' B' y y') ↔
    ∀ (D' L' : Set ℕ) (φ' : ℕ → Ordinal.{0}) (κ' : Ordinal.{0}) (B' : ℕ), Lin (𝔐 := standard) D' L' → Rk D' L' φ' κ' → B' ∈ Pw (𝔐 := standard) D' L' → ev φ' B' = ev φ B → ∀ c : Fin ((rep fun x => ev φ B + x).size P) → Iio (ω ^ κ'),
      (rep fun x => ev φ B + x).Copy P (ω ^ κ' : Ordinal.{0}) c → (rep fun x => ev φ B + x).Same (w := (ω ^ κ : Ordinal.{0})) (w' := (ω ^ κ' : Ordinal.{0})) a c := by
  have K := lies_core (add_strict _) (sysB (ev φ B)) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) p0 ha N d
  exact ⟨fun H D' L' φ' κ' B' l' R' b e => K.mp (fun ⟨((D', L'), ((φ', κ'), B')), l', R', b, e⟩ y' => H D' L' φ' κ' B' l' R' b e y') ⟨((D', L'), ((φ', κ'), B')), l', R', b, e⟩,
    fun H D' L' φ' κ' B' l' R' b e => K.mpr (fun ⟨((D', L'), ((φ', κ'), B')), l', R', b, e⟩ c => H D' L' φ' κ' B' l' R' b e c) ⟨((D', L'), ((φ', κ'), B')), l', R', b, e⟩⟩
end

/-- **ω·ξ: data of closed n-tuples and families of copies**, one to one. -/
theorem fewM_true {n : ℕ} (n0 : 0 < n) : BijOn (ptsOf sysM n) (datN sysM n) {C ∈ famN sysM n | ∃ j, (C j).Nonempty} := few_core mul_strict sysM n0
/-- **ξ ↦ β + ξ: the same**, for one ordinal β. -/
theorem fewB_true (β : Ordinal.{0}) {n : ℕ} (n0 : 0 < n) : BijOn (ptsOf (sysB β) n) (datN (sysB β) n) {C ∈ famN (sysB β) n | ∃ j, (C j).Nonempty} := few_core (add_strict _) (sysB β) n0

end LogicUnity.CrossRepo.WeakBase.Onl
