import MeasInOm

/-!
# Recovery for the calculus with sums and points

`carries_sum`: what a map g that carries copies does: on finite sums of indecomposable elements it keeps order and sums, and it takes indecomposable elements
and points to such elements. `carries_of`: maps that keep order, sums, indecomposable elements and points in both directions carry copies.

* `sum_recover`: recovery between I and J holds iff there is **no** increasing map from I to J. So part 5 fails whenever it says something, also with sums.
  The map that is wrong is x ↦ ω·x: `kom_carries`.
* `Named`: x is named along I if it is a value of the least copy of some pattern along I. `named_iff`: for good I these are the finite sums of ω^a and κ_j·ω^a,
  where κ_j is one of the first ω points.
* `named_recover`: also the weaker recovery, only at the named elements, holds iff there is no increasing map from I to J. The element 1 is named and is moved.
* `sum_named_agree`: with the additional facts "x = 1" and "y = x·ω" (the next indecomposable element) the weaker recovery holds for all good I.
-/

namespace LogicUnity.CrossRepo.MainMeasIn
open Set Ordinal Cardinal
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasExp (Fx Built Full Cop patx)
open LogicUnity.CrossRepo.MainMeasPat (Ft Cd Dat)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainCoitPart.Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v b

theorem Sums.eq_z {O : Type b} [LinearOrder O] (S : Sums O) {p : O} (h : S.add p p = p) : p = S.z := by
  by_contra ne
  have := S.lt_right p S.z p (lt_of_le_of_ne (S.zle p) (Ne.symm ne))
  rw [S.add_z, h] at this
  exact lt_irrefl _ this

/-- A map that respects everything carries copies. -/
theorem acop_map {O : Type b} {O' : Type v} [LinearOrder O] [LinearOrder O'] {S : Sums O} {S' : Sums O'} {Q G : O → Prop} {Q' G' : O' → Prop} {g : O → O'} (h1 : StrictMono g)
    (h2 : ∀ x y, g (S.add x y) = S'.add (g x) (g y)) (h3 : ∀ x, S'.Ind (g x) ↔ S.Ind x) (h4 : ∀ x, Q' (g x) ↔ Q x) (h5 : ∀ x, G x → G' (g x))
    {n : ℕ} {P : List (Fx n × Bool)} {x : Fin n → O} (h : ACop S Q G P x) : ACop S' Q' G' P (g ∘ x) := by
  refine ⟨fun f hf => Iff.trans ?_ (h.1 f hf), fun a ha => h5 _ (h.2 a ha)⟩
  rcases f with ⟨(⟨a, b⟩ | ⟨a, b, d⟩ | a | a) | a | ⟨j, a, b⟩, s⟩
  · exact h1.lt_iff_lt
  · change S'.add (g (x a)) (g (x b)) = g (x d) ↔ _
    rw [← h2]; exact h1.injective.eq_iff
  · exact h4 _
  · exact Iff.rfl
  · exact h3 _
  · exact Iff.rfl

/-- **What the typical patterns say about a map.** If g carries the copies of all patterns, then for every list l of indecomposable elements of G: the values of
g are indecomposable, have the same order and colours, and g takes the sum of l to the sum of the values. -/
theorem typ_map {O : Type b} {O' : Type v} [LinearOrder O] [LinearOrder O'] {S : Sums O} {S' : Sums O'} {Q G : O → Prop} {Q' G' : O' → Prop} {g : O → O'}
    (h : ∀ (D : SPat) (x : Fin D.1.1 → O), ACop S Q G (patx D.1) x → ACop S' Q' G' (patx D.1) (g ∘ x)) (l : List O) (hl : ∀ x ∈ l, S.Ind x ∧ G x) :
    (∀ x ∈ l, S'.Ind (g x) ∧ (Q' (g x) ↔ Q x)) ∧ (∀ x ∈ l, ∀ y ∈ l, g x < g y ↔ x < y) ∧ g (S.isum l) = S'.isum (l.map g) := by
  classical
  let k := l.length
  let y : ℕ → O := fun i => if i < k then l.getD i S.z else S.isum (l.take (i - k))
  have y1 (i : ℕ) (hi : i < k) : y i = l[i] := by
    simp only [y, if_pos hi]; exact List.getD_eq_getElem l S.z hi
  have y2 (i : ℕ) : y (k+i) = S.isum (l.take i) := by
    simp only [y, if_neg (show ¬ k + i < k by omega), Nat.add_sub_cancel_left]
  have c := (typ_cop (k := k) (o := fun i j => decide (y i < y j)) (q := fun i => decide (Q (y i))) (S := S) (Q := Q) (G := G) y).mpr
    ⟨by have := y2 0; rw [Nat.add_zero] at this; rw [this]; exact S.add_z _, fun i hi => ⟨by rw [y1 i hi]; exact hl _ (List.getElem_mem hi), decide_eq_true_iff.symm⟩,
      fun i hi => by rw [y2, Nat.add_assoc, y2, y1 i hi, List.take_add_one, S.isum_append, List.getElem?_eq_getElem hi]; exact congrArg _ (S.isum_one _).symm,
      fun i _ j _ => decide_eq_true_iff.symm⟩
  obtain ⟨c1, c2, c3, c4⟩ := (typ_cop (g ∘ y)).mp (h _ _ c)
  have s (i : ℕ) : i ≤ k → g (y (k+i)) = S'.isum ((l.take i).map g) := by
    induction i with
    | zero => exact fun _ => S'.eq_z c1
    | succ i ih =>
      intro hi
      have hi : i < k := hi
      refine (c3 i hi).symm.trans ?_
      change S'.add (g (y (k+i))) (g (y i)) = _
      rw [ih hi.le, y1 i hi, List.take_add_one, List.map_append, S'.isum_append, List.getElem?_eq_getElem hi]
      exact congrArg _ (S'.isum_one _).symm
  refine ⟨fun x hx => ?_, fun x hx x' hx' => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := c2 i hi
    simp only [Function.comp_apply, y1 i hi, decide_eq_true_iff] at this
    exact ⟨this.1.1, this.2⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
    have := c4 i hi j hj
    simpa only [Function.comp_apply, y1 i hi, y1 j hj, decide_eq_true_iff] using this
  · have := s k le_rfl
    rw [y2, List.take_length] at this
    exact this

section Level
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

theorem carries_of (I J : Ix.{u}) {g : KI hE H I.I → KI hE H J.I} (h1 : StrictMono g) (h2 : ∀ x y, g (kadd hE H x y) = kadd hE H (g x) (g y))
    (h3 : ∀ x, (kiS hE H J.I).Ind (g x) ↔ (kiS hE H I.I).Ind x) (h4 : ∀ x, (∃ j, g x = kpt hE H j) ↔ ∃ i, x = kpt hE H i) : (sumLevel hE H).Carries I J g :=
  fun _ _ h => acop_map h1 h2 h3 h4 (fun _ => id) h

/-- Embeddings carry copies. -/
theorem sum_emb (I J : Ix.{u}) {g} (h : (sumLevel hE H).Emb I J g) : (sumLevel hE H).Carries I J g := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact fun D x => (kmap_cop hE H hσ D x).mpr

theorem carries_sum (I J : Ix.{u}) {g : KI hE H I.I → KI hE H J.I} (h : (sumLevel hE H).Carries I J g) (l : List (KI hE H I.I)) (hl : ∀ x ∈ l, (kiS hE H I.I).Ind x) :
    (∀ x ∈ l, (kiS hE H J.I).Ind (g x) ∧ ((∃ j, g x = kpt hE H j) ↔ ∃ i, x = kpt hE H i)) ∧ (∀ x ∈ l, ∀ y ∈ l, g x < g y ↔ x < y) ∧
      g ((kiS hE H I.I).isum l) = (kiS hE H J.I).isum (l.map g) :=
  typ_map (S := kiS hE H I.I) (S' := kiS hE H J.I) (Q := KP hE H I.I) (Q' := KP hE H J.I) (G := All) (G' := All) h l fun x hx => ⟨hl x hx, trivial⟩

/-- A map that carries copies gives a map of the index orders, by its values at the points. -/
theorem sum_index (I J : Ix.{u}) {g : KI hE H I.I → KI hE H J.I} (h : (sumLevel hE H).Carries I J g) :
    ∃ σ : I.I → J.I, StrictMono σ ∧ ∀ i, g (kpt hE H i) = kpt hE H (σ i) := by
  have k (i j : I.I) := carries_sum hE H I J h [kpt hE H i, kpt hE H j] fun x hx => by
    rcases List.mem_pair.mp hx with rfl | rfl <;> exact pt_ind hE H _
  choose σ hs using fun i => ((k i i).1 _ List.mem_cons_self).2.mpr ⟨i, rfl⟩
  refine ⟨σ, fun a b l => ?_, hs⟩
  have := ((k a b).2.1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)).mpr (kpt_mono hE H l)
  rw [hs, hs] at this
  exact (kpt_mono hE H).lt_iff_lt.mp this

/-- **The wrong map**: x ↦ ω·x, followed by any map from the index orders, carries copies. -/
theorem kom_carries (I J : Ix.{u}) {σ : I.I → J.I} (hσ : StrictMono σ) : (sumLevel hE H).Carries I J (kmap hE H hσ ∘ kom hE H) :=
  carries_of hE H I J ((kmap_mono hE H hσ).comp (kom_mono hE H)) (fun x y => by simp only [Function.comp_apply]; rw [kom_add, kmap_add])
    (fun x => (kmap_ind hE H hσ _).trans (kom_ind hE H x)) fun x => (kmap_point hE H hσ _).trans (kom_point hE H x)

/-- The constant 1. -/
noncomputable abbrev k1 (I : Type u) [LinearOrder I] : KI hE H I := jk hE H I (pw hE H 0)

theorem knx_z (I : Type u) [LinearOrder I] : knx hE H (kz hE H I) = k1 hE H I := by
  refine knx_jk hE H I ⟨0, kap_pos hE H⟩ (pw hE H 0) (opow_pos _ omega0_pos) (ido_pow _) fun z lz _ => ?_
  change (ω : Ordinal.{u}) ^ ((0 : ℕ) : Ordinal.{u}) ≤ z
  rw [Nat.cast_zero, opow_zero]; exact Order.one_le_iff_pos.mpr lz

/-- The wrong map moves 1. -/
theorem kom_one (I : Type u) [LinearOrder I] : kom hE H (k1 hE H I) ≠ k1 hE H I := by
  rw [kom_jk]
  intro e
  have e := (jk_mono hE H I).injective e
  have e := congrArg Subtype.val e
  change ω * ω ^ ((0 : ℕ) : Ordinal.{u}) = ω ^ ((0 : ℕ) : Ordinal.{u}) at e
  rw [Nat.cast_zero, opow_zero, mul_one] at e
  exact one_lt_omega0.ne' e

theorem kom_not (I J : Ix.{u}) {σ τ : I.I → J.I} (hσ : StrictMono σ) (hτ : StrictMono τ) : kmap hE H hσ (kom hE H (k1 hE H I.I)) ≠ kmap hE H hτ (k1 hE H I.I) := by
  rw [kmap_kom]
  intro e
  exact kom_one hE H J.I e

/-- **Part 5 fails whenever it says something**, also with sums: recovery between I and J holds iff there is no increasing map from I to J. -/
theorem sum_recover (I J : Ix.{u}) : (sumLevel hE H).Recover I J ↔ ¬ ∃ σ : I.I → J.I, StrictMono σ := by
  constructor
  · rintro h ⟨σ, hσ⟩
    obtain ⟨τ, hτ, e⟩ := (h _).mp (kom_carries hE H I J hσ)
    exact kom_not hE H I J hσ hτ (congrFun e _)
  · intro no g
    exact iff_of_false (fun h => no ((sum_index hE H I J h).imp fun _ k => k.1)) fun ⟨σ, hσ, _⟩ => no ⟨σ, hσ⟩

/-! ### Named elements -/

/-- **x is named along I**: it is a value of the least copy of some pattern along I. -/
def Named (I : Ix.{u}) (x : KI hE H I.I) : Prop := ∃ (D : SPat) (d : Fin D.1.1 → KI hE H I.I) (a : Fin D.1.1), (sumLevel hE H).LeastCopy D I d ∧ d a = x

/-- **Recovery at the named elements**: each map that carries copies agrees with some map from the index orders at all named elements. -/
def NamedRecover (I J : Ix.{u}) : Prop := ∀ g, (sumLevel hE H).Carries I J g → ∃ (σ : I.I → J.I) (hσ : StrictMono σ), ∀ x, Named hE H I x → g x = kmap hE H hσ x

/-- 1 is named, along every I. -/
theorem named_one (I : Ix.{u}) : Named hE H I (k1 hE H I.I) := by
  classical
  let S := kiS hE H I.I
  obtain ⟨-, k2, k3⟩ := knx_spec hE H (kz hE H I.I)
  rw [knx_z] at k2 k3
  have np : ¬ KP hE H I.I (k1 hE H I.I) := fun ⟨i, e⟩ => (jk_point hE H I.I (pw hE H 0) i).ne e
  let y : ℕ → KI hE H I.I := fun i => if i = 1 then S.z else k1 hE H I.I
  refine ⟨typ 1 (fun _ _ => false) fun _ => false, fun a => y a.1, ⟨0, by change 0 < 2*1+1; omega⟩, ⟨?_, fun y' hy' => ?_⟩, rfl⟩
  · refine (typ_cop (S := S) (Q := KP hE H I.I) (G := All) y).mpr ⟨S.add_z _, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
    · obtain rfl : i = 0 := by omega
      exact ⟨⟨k2, trivial⟩, iff_of_false np (by simp)⟩
    · obtain rfl : i = 0 := by omega
      exact S.z_add _
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      exact iff_of_false (lt_irrefl _) (by simp)
  · -- a copy, extended to all numbers
    let t : ℕ → KI hE H I.I := fun i => if h : i < 2*1+1 then y' ⟨i, h⟩ else S.z
    have e : y' = fun a => t a.1 := funext fun a => by
      have : a.1 < 2*1+1 := a.2
      simp only [t, dif_pos this]
    rw [e] at hy' ⊢
    obtain ⟨-, c2, c3, -⟩ := (typ_cop (S := S) (Q := KP hE H I.I) (G := All) t).mp hy'
    have l0 : k1 hE H I.I ≤ t 0 := k3 _ (c2 0 one_pos).1.1.1 (c2 0 one_pos).1.1
    have l2 : t 0 ≤ t 2 := by
      have := c3 0 one_pos
      have k := S.mono_left S.z (t 1) (t 0) (S.zle _)
      rw [S.z_add] at k; exact k.trans this.le
    intro a
    have ha : a.1 < 2*1+1 := a.2
    change y a.1 ≤ t a.1
    generalize a.1 = i at ha
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [l0, S.zle _, l0.trans l2]

/-- **The weaker recovery is empty too**: at the named elements recovery holds iff there is no increasing map from I to J. -/
theorem named_recover (I J : Ix.{u}) : NamedRecover hE H I J ↔ ¬ ∃ σ : I.I → J.I, StrictMono σ := by
  constructor
  · rintro h ⟨σ, hσ⟩
    obtain ⟨τ, hτ, e⟩ := h _ (kom_carries hE H I J hσ)
    exact kom_not hE H I J hσ hτ (e _ (named_one hE H I))
  · exact fun no g h => absurd ((sum_index hE H I J h).imp fun _ k => k.1) no

/-- The named elements along a good order are finite sums of values of names. -/
theorem named_sum (I : Ix.{u}) (g : MainBench.Good I.I) {x : KI hE H I.I} (h : Named hE H I x) :
    ∃ l : List (ℕ × ℕ), (∀ s ∈ l, s ≠ (0, 0) ∧ Has I.I s.1) ∧ x = (kiS hE H I.I).isum (l.map (ki_sys hE H I.I).el) := by
  obtain ⟨D, d, a, hd, rfl⟩ := h
  obtain ⟨N, n1, -, n3⟩ := sum_value hE H (I₀ := I) ⟨d, hd.1⟩
  obtain ⟨k, k'⟩ := n3 I (.inl g) ⟨d, hd.1⟩
  refine ⟨N a, fun s hs => ⟨n1 a s hs, k' a s hs⟩, ?_⟩
  have l1 : LCop (kiS hE H I.I) (KP hE H I.I) All (patx D.1) d := hd
  exact congrFun (l1.unique k) a

/-! ### All finite sums of values of names are named -/

/-- The summands of a typical pattern, as a function on ℕ. -/
noncomputable def ty {O : Type b} [LinearOrder O] (S : Sums O) (L : List O) (i : ℕ) : O := if i < L.length then L.getD i S.z else S.isum (L.take (i - L.length))

theorem ty_lt {O : Type b} [LinearOrder O] (S : Sums O) (L : List O) (i : ℕ) (hi : i < L.length) : ty S L i = L[i] := by
  simp only [ty, if_pos hi]; exact List.getD_eq_getElem L S.z hi
theorem ty_ge {O : Type b} [LinearOrder O] (S : Sums O) (L : List O) (i : ℕ) : ty S L (L.length + i) = S.isum (L.take i) := by
  simp only [ty, if_neg (show ¬ L.length + i < L.length by omega), Nat.add_sub_cancel_left]

open Classical in
/-- **Sums of a beginning of L are values of a least copy**, if each copy of the typical pattern of L is above L at the summands. -/
theorem least_typ {O : Type b} [LinearOrder O] {S : Sums O} {Q : O → Prop} (L : List O) (hL : ∀ x ∈ L, S.Ind x)
    (h : ∀ t : ℕ → O, (∀ i < L.length, S.Ind (t i) ∧ (Q (t i) ↔ Q (ty S L i))) → (∀ i < L.length, ∀ j < L.length, t i < t j ↔ ty S L i < ty S L j) → ∀ i < L.length, ty S L i ≤ t i) :
    LCop S Q All (patx (typ L.length (fun i j => decide (ty S L i < ty S L j)) fun i => decide (Q (ty S L i))).1) (fun a : Fin (2*L.length+1) => ty S L a) := by
  constructor
  · refine (typ_cop (ty S L)).mpr ⟨by have := ty_ge S L 0; rw [Nat.add_zero] at this; rw [this]; exact S.add_z _, fun i hi => ⟨⟨?_, trivial⟩, decide_eq_true_iff.symm⟩,
      fun i hi => ?_, fun i _ j _ => decide_eq_true_iff.symm⟩
    · rw [ty_lt S L i hi]; exact hL _ (List.getElem_mem hi)
    · rw [ty_ge, Nat.add_assoc, ty_ge, ty_lt S L i hi, List.take_add_one, S.isum_append, List.getElem?_eq_getElem hi]; exact congrArg _ (S.isum_one _).symm
  · intro y' hy'
    let t : ℕ → O := fun i => if h : i < 2*L.length+1 then y' ⟨i, h⟩ else S.z
    have e : y' = fun a : Fin (2*L.length+1) => t a.1 := funext fun a => by
      have : a.1 < 2*L.length+1 := a.2
      simp only [t, dif_pos this]
    rw [e] at hy' ⊢
    obtain ⟨c1, c2, c3, c4⟩ := (typ_cop t).mp hy'
    simp only [decide_eq_true_iff] at c2 c4
    have k := h t (fun i hi => ⟨(c2 i hi).1.1, (c2 i hi).2⟩) c4
    have k2 (i : ℕ) : i ≤ L.length → ty S L (L.length + i) ≤ t (L.length + i) := by
      induction i with
      | zero => intro _; rw [ty_ge]; exact S.zle _
      | succ i ih =>
        intro hi
        have hi : i < L.length := hi
        have e1 : ty S L (L.length + (i+1)) = S.add (ty S L (L.length + i)) (ty S L i) := by
          rw [ty_ge, ty_ge, ty_lt S L i hi, List.take_add_one, S.isum_append, List.getElem?_eq_getElem hi]; exact congrArg _ (S.isum_one _)
        rw [e1, ← Nat.add_assoc, ← c3 i hi]
        exact (S.mono_left _ _ _ (ih hi.le)).trans (S.right_le _ (k i hi))
    intro a
    have ha : a.1 < 2*L.length+1 := a.2
    change ty S L a.1 ≤ t a.1
    by_cases l : a.1 < L.length
    · exact k _ l
    · obtain ⟨i, hi⟩ : ∃ i, a.1 = L.length + i := ⟨a.1 - L.length, by omega⟩
      rw [hi]; exact k2 i (by omega)

theorem nth_le_of {I : Type u} [LinearOrder I] {j : ℕ} {i i' x : I} (h : Nth j i) (h' : Nth (j+1) i') (l : i < x) : i' ≤ x := by
  by_contra k
  have k := not_le.mp k
  have n : Nth (Iio x).ncard x := ⟨h'.1.subset (Iio_subset_Iio k.le), rfl⟩
  have := h.lt n l
  have := n.lt h' k
  omega
theorem nth_zero_le {I : Type u} [LinearOrder I] {i x : I} (h : Nth 0 i) : i ≤ x := by
  by_contra k
  have := (Set.ncard_eq_zero h.1).mp h.2
  exact (Set.eq_empty_iff_forall_notMem.mp this) x (not_le.mp k)

theorem el_low (I : Type u) [LinearOrder I] (a : ℕ) : (ki_sys hE H I).el (0, a+2) = knx hE H ((ki_sys hE H I).el (0, a+1)) := by
  rw [el_pow, el_pow]
  refine (knx_jk hE H I _ _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast a.lt_succ_self)) (ido_pow _) fun z lz iz => ?_).symm
  obtain ⟨γ, rfl⟩ := (ido_iff z).mp iz
  have lz : (a : Ordinal.{u}) < γ := (opow_lt_opow_iff_right one_lt_omega0).mp lz
  refine opow_le_opow_right omega0_pos ?_
  rw [Nat.cast_succ]; exact Order.add_one_le_of_lt lz

/-- **The named elements along a good order I** are exactly the finite sums of values of names: of the ω^a and of the κ_j·ω^a, where κ_j is the j-th point. -/
theorem named_iff (I : Ix.{u}) (g : MainBench.Good I.I) (x : KI hE H I.I) :
    Named hE H I x ↔ ∃ l : List (ℕ × ℕ), (∀ s ∈ l, s ≠ (0, 0) ∧ Has I.I s.1) ∧ x = (kiS hE H I.I).isum (l.map (ki_sys hE H I.I).el) := by
  classical
  refine ⟨named_sum hE H I g, ?_⟩
  rintro ⟨l, hl, rfl⟩
  let S := kiS hE H I.I
  let e := (ki_sys hE H I.I).el
  -- all names below the names of l
  let bx (s : ℕ × ℕ) : List (ℕ × ℕ) := ((List.range (s.1+1)) ×ˢ (List.range (s.2+1))).filter fun t => decide (t ≠ (0, 0))
  have mbx (s t : ℕ × ℕ) : t ∈ bx s ↔ (t.1 ≤ s.1 ∧ t.2 ≤ s.2) ∧ t ≠ (0, 0) := by
    refine List.mem_filter.trans (and_congr ?_ decide_eq_true_iff)
    obtain ⟨t1, t2⟩ := t
    exact List.mem_product.trans (and_congr (List.mem_range.trans Nat.lt_succ_iff) (List.mem_range.trans Nat.lt_succ_iff))
  let M := l ++ l.flatMap bx
  have mM (t : ℕ × ℕ) : t ∈ M ↔ ∃ s ∈ l, (t.1 ≤ s.1 ∧ t.2 ≤ s.2) ∧ t ≠ (0, 0) := by
    simp only [M, List.mem_append, List.mem_flatMap, mbx]
    exact ⟨fun h => h.elim (fun h => ⟨t, h, ⟨le_rfl, le_rfl⟩, (hl t h).1⟩) id, .inr⟩
  let L := M.map e
  have lL : L.length = M.length := List.length_map ..
  have LL (i : ℕ) (hi : i < M.length) : ty S L i = e M[i] := by
    rw [ty_lt S L i (lL ▸ hi)]; exact List.getElem_map ..
  have key : ∀ t : ℕ → KI hE H I.I, (∀ i < L.length, S.Ind (t i) ∧ (KP hE H I.I (t i) ↔ KP hE H I.I (ty S L i))) →
      (∀ i < L.length, ∀ j < L.length, t i < t j ↔ ty S L i < ty S L j) → ∀ i < L.length, ty S L i ≤ t i := by
    intro t h1 h2
    simp only [lL] at h1 h2 ⊢
    have step (s s' : ℕ × ℕ) (hs' : s' ∈ M) (lt : e s' < e s) (ih : ∀ i (hi : i < M.length), M[i] = s' → e s' ≤ t i) (i) (hi : i < M.length) (hs : M[i] = s) : e s' < t i := by
      obtain ⟨i', hi', k⟩ := List.getElem_of_mem hs'
      refine (ih i' hi' k).trans_lt ((h2 i' hi' i hi).mpr ?_)
      rw [LL _ hi', LL _ hi, k, hs]; exact lt
    have all : ∀ (j a : ℕ) i (hi : i < M.length), M[i] = (j, a) → e (j, a) ≤ t i := by
      intro j
      induction j with
      | zero =>
        intro a
        induction a with
        | zero =>
          intro i hi hs
          obtain ⟨_, -, -, ne⟩ := (mM _).mp (hs ▸ List.getElem_mem hi)
          exact absurd rfl ne
        | succ a ih =>
          intro i hi hs
          cases a with
          | zero =>
            change (ki_sys hE H I.I).el (0, 1) ≤ _
            rw [el_pow]
            refine (knx_z hE H I.I).symm.le.trans ?_
            exact (knx_spec hE H _).2.2 _ (h1 i hi).1.1 (h1 i hi).1
          | succ a =>
            have E : e (0, a+2) = knx hE H (e (0, a+1)) := el_low hE H I.I a
            obtain ⟨s, hs1, hs2, -⟩ := (mM _).mp (hs ▸ List.getElem_mem hi)
            have m' : (0, a+1) ∈ M := (mM _).mpr ⟨s, hs1, ⟨hs2.1, (Nat.le_succ _).trans hs2.2⟩, by simp⟩
            rw [E]
            exact (knx_spec hE H _).2.2 _ (step (0, a+2) _ m' (E ▸ (knx_spec hE H _).1) ih i hi hs) (h1 i hi).1
      | succ j ihj =>
        intro a
        induction a with
        | zero =>
          intro i hi hs
          obtain ⟨s, hs1, hs2, -⟩ := (mM _).mp (hs ▸ List.getElem_mem hi)
          have hj : Has I.I (j+1) := (hl s hs1).2.mono hs2.1
          obtain ⟨n, hn⟩ := g j hj
          have E : e (j+1, 0) = kpt hE H n := el_point hE H I.I hn
          obtain ⟨x, hx⟩ : KP hE H I.I (t i) := (h1 i hi).2.mpr (by rw [LL i hi, hs, E]; exact ⟨n, rfl⟩)
          rw [E, hx]
          refine (kpt_mono hE H).le_iff_le.mpr ?_
          cases j with
          | zero => exact nth_zero_le hn
          | succ j =>
            obtain ⟨n', hn'⟩ := g j (hj.mono (Nat.le_succ _))
            have E' : e (j+1, 0) = kpt hE H n' := el_point hE H I.I hn'
            have m' : (j+1, 0) ∈ M := (mM _).mpr ⟨s, hs1, ⟨(Nat.le_succ _).trans hs2.1, hs2.2⟩, by simp⟩
            have := step (j+2, 0) _ m' (by rw [E, E']; exact kpt_mono hE H ((hn'.lt_iff hn).mp (Nat.lt_succ_self j))) (ihj 0) i hi hs
            rw [E', hx] at this
            exact nth_le_of hn' hn ((kpt_mono hE H).lt_iff_lt.mp this)
        | succ a ih =>
          intro i hi hs
          obtain ⟨s, hs1, hs2, -⟩ := (mM _).mp (hs ▸ List.getElem_mem hi)
          obtain ⟨n, hn⟩ := g j ((hl s hs1).2.mono hs2.1)
          have E : e (j+1, a+1) = knx hE H (e (j+1, a)) := by
            change (ki_sys hE H I.I).el _ = knx hE H ((ki_sys hE H I.I).el _)
            rw [el_next hE H I.I hn, el_next hE H I.I hn, Function.iterate_succ_apply']
          have m' : (j+1, a) ∈ M := (mM _).mpr ⟨s, hs1, ⟨hs2.1, (Nat.le_succ _).trans hs2.2⟩, by simp⟩
          rw [E]
          exact (knx_spec hE H _).2.2 _ (step (j+1, a+1) _ m' (E ▸ (knx_spec hE H _).1) ih i hi hs) (h1 i hi).1
    intro i hi
    rw [LL i hi]
    exact all _ _ i hi rfl
  have lc := least_typ (S := S) (Q := KP hE H I.I) L (fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx; exact (ki_sys hE H I.I).el_ind s) key
  have ll : l.length ≤ L.length := by rw [lL]; simp [M]
  refine ⟨_, _, ⟨L.length + l.length, by change _ < 2*L.length+1; omega⟩, lc, ?_⟩
  change ty S L (L.length + l.length) = _
  rw [ty_ge]
  refine congrArg _ ?_
  simp only [L, M, List.map_append]
  rw [List.take_append_of_le_length (by simp)]
  exact List.take_of_length_le (by simp)

/-- **The two additional facts**: g keeps "x = 1" and "y is the next indecomposable element after the indecomposable x" (y = x·ω). -/
def Keeps {I J : Type u} [LinearOrder I] [LinearOrder J] (g : KI hE H I → KI hE H J) : Prop :=
  g (k1 hE H I) = k1 hE H J ∧ ∀ x, (kiS hE H I).Ind x → g (knx hE H x) = knx hE H (g x)

/-- Maps from the index orders keep the two facts. -/
theorem kmap_keeps {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) : Keeps hE H (kmap hE H hσ) :=
  ⟨rfl, fun x _ => kmap_knx hE H hσ x⟩

/-- **With the two facts the maps are determined at the named elements**, for good I: a map that carries copies and keeps "x = 1" and "y = x·ω" agrees there
with a map from the index orders. -/
theorem sum_named_agree (I J : Ix.{u}) (gd : MainBench.Good I.I) {g : KI hE H I.I → KI hE H J.I} (h : (sumLevel hE H).Carries I J g) (k : Keeps hE H g) :
    ∃ (σ : I.I → J.I) (hσ : StrictMono σ), ∀ x, Named hE H I x → g x = kmap hE H hσ x := by
  obtain ⟨σ, hσ, e⟩ := sum_index hE H I J h
  refine ⟨σ, hσ, fun x hx => ?_⟩
  have Y := ki_sys hE H I.I
  have it (x : KI hE H I.I) (ix : (kiS hE H I.I).Ind x) (hx : g x = kmap hE H hσ x) (n : ℕ) : (kiS hE H I.I).Ind ((knx hE H)^[n] x) ∧ g ((knx hE H)^[n] x) = kmap hE H hσ ((knx hE H)^[n] x) := by
    induction n with
    | zero => exact ⟨ix, hx⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(knx_spec hE H _).2.1, by rw [k.2 _ ih.1, ih.2, kmap_knx]⟩
  have low (a : ℕ) : (ki_sys hE H I.I).el (0, a+1) = (knx hE H)^[a] (k1 hE H I.I) := by
    induction a with
    | zero => exact el_pow hE H I.I 0
    | succ a ih =>
      rw [Function.iterate_succ_apply', ← ih, el_pow, el_pow]
      refine (knx_jk hE H I.I _ _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast a.lt_succ_self)) (ido_pow _) fun z lz iz => ?_).symm
      obtain ⟨γ, rfl⟩ := (ido_iff z).mp iz
      have lz : (a : Ordinal.{u}) < γ := (opow_lt_opow_iff_right one_lt_omega0).mp lz
      refine opow_le_opow_right omega0_pos ?_
      rw [Nat.cast_succ]; exact Order.add_one_le_of_lt lz
  have i1 : (kiS hE H I.I).Ind (k1 hE H I.I) := by rw [← knx_z]; exact (knx_spec hE H _).2.1
  have val (s : ℕ × ℕ) (ne : s ≠ (0, 0)) (hs : Has I.I s.1) : g ((ki_sys hE H I.I).el s) = kmap hE H hσ ((ki_sys hE H I.I).el s) := by
    obtain ⟨j, a⟩ := s
    cases j with
    | zero =>
      obtain ⟨n, rfl⟩ : ∃ n, a = n+1 := ⟨a-1, by have : a ≠ 0 := fun e => ne (by rw [e]); omega⟩
      rw [low]; exact (it _ i1 (k.1.trans (kmap_keeps hE H hσ).1.symm) n).2
    | succ j =>
      obtain ⟨i, hi⟩ := gd j hs
      rw [el_next hE H I.I hi a]
      exact (it _ (pt_ind hE H i) (e i) a).2
  obtain ⟨l, hl, rfl⟩ := named_sum hE H I gd hx
  have ind : ∀ x ∈ l.map (ki_sys hE H I.I).el, (kiS hE H I.I).Ind x := fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx; exact (ki_sys hE H I.I).el_ind s
  rw [(carries_sum hE H I J h _ ind).2.2, (carries_sum hE H I J (sum_emb hE H I J ⟨σ, hσ, rfl⟩) _ ind).2.2]
  refine congrArg _ (List.map_congr_left fun x hx => ?_)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  exact val s (hl s hs).1 (hl s hs).2
end Level
end LogicUnity.CrossRepo.MainMeasIn
#print axioms LogicUnity.CrossRepo.MainMeasIn.named_iff
#print axioms LogicUnity.CrossRepo.MainMeasIn.sum_recover
#print axioms LogicUnity.CrossRepo.MainMeasIn.named_recover
#print axioms LogicUnity.CrossRepo.MainMeasIn.sum_named_agree
