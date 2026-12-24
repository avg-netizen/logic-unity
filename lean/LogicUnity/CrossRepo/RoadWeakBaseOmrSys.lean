import LogicUnity.CrossRepo.RoadWeakBaseOmrStd
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpExt
import LogicUnity.CrossRepo.RoadWeakBaseRebTyp
import LogicUnity.CrossRepo.RoadWeakBaseResMulUp

/-!
# WEAK BASE: names against the level `rep S` on ℕ, once for both maps

`Sys S` collects what the module `RoadWeakBaseOmrStd` proves for ω·ξ and for ξ ↦ β + ξ: a family of countable worlds with names, "closed" and "datum" for tuples of names, and their meaning in `rep S`. From this alone:

* `fin_tup`: each finite closed set is the set of values of a closed tuple.
* **`keep_core`**: g on names keeps all data of closed tuples iff the function f of the ordinals that g names carries copies of patterns to copies (`Carries`, the hypothesis of `rep_recover`). `keep_fun`: a g that keeps all data names a function f.
* `Ty`: the type of a list of points, by names. **`type_core`**: two lists of points, in two worlds, have the same type iff they have a common type (P, σ) in the sense of `HasType`.
* `lea_core`: "s is the least list of its type" says that the points are the places σ of the least copy of P.
* **`parts_core`**: the properties Φ in the hypothesis of `closed_parts`, on these worlds, are the sets Θ of types; and "minimal" has the same meaning.
-/

namespace LogicUnity.CrossRepo.WeakBase.Omr
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Std Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (rep ClS IsoS CopyE HasType)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- x is a name of the world. -/
abbrev Nm (D L : Set ℕ) : Set ℕ := Pw (𝔐 := standard) D L
/-- y is an increasing tuple of names. -/
abbrev Inct (D L : Set ℕ) (y : ℕ) : Prop := Tup (𝔐 := standard) (Pw D L) (LexL L) (ln y) y

/-- **A family of countable worlds with names, for the map S.** -/
structure Sys (S : Ordinal.{0} → Ordinal.{0}) where
  I : Type 1
  D : I → Set ℕ
  L : I → Set ℕ
  φ : I → ℕ → Ordinal.{0}
  κ : I → Ordinal.{0}
  l : ∀ i, Lin (𝔐 := standard) (D i) (L i)
  R : ∀ i, Rk (D i) (L i) (φ i) (κ i)
  Cl : I → ℕ → Prop
  Dat : I → ℕ → ℕ → Prop
  tup : ∀ {i y}, Cl i y → Inct (D i) (L i) y
  cl : ∀ {i y}, Inct (D i) (L i) y → (Cl i y ↔ ClS S (vs (φ i) (κ i) y))
  ex : ∀ {i y}, Cl i y → ∃ P, Dat i P y
  uq : ∀ {i y P P'}, Dat i P y → Dat i P' y → P = P'
  tw : ∀ {i j y c P}, Cl i y → Dat i P y → Inct (D j) (L j) c → Dat j P c → Cl j c
  iso : ∀ {i j y c}, Cl i y → Cl j c → ((∃ P, Dat i P y ∧ Dat j P c) ↔ IsoS S (vs (φ i) (κ i) y) (vs (φ j) (κ j) c))

/-! ### Copies from isomorphisms -/

section
variable {S : Ordinal.{0} → Ordinal.{0}} (hS : StrictMono S) {α β : Ordinal.{0}}
include hS

/-- An increasing tuple whose set is closed and isomorphic to the set of a copy of P is a copy of P. -/
theorem copy_of_iso {P : (rep S).Pat} {c : Fin ((rep S).size P) → Iio α} {d : Fin ((rep S).size P) → Iio β} (hc : (rep S).Copy P α c) (hd : StrictMono d) (cd : range d = ∅ ∨ ClS S (range d)) (i : IsoS S (range c) (range d)) :
    (rep S).Copy P β d := by
  obtain ⟨Q, (a : Fin Q.1.1.1 → Iio α), (b : Fin Q.1.1.1 → Iio β), ha, hb, ra, rb⟩ := (MainBenchMrp.rep_iso hS (finite_range c) ((MainBenchMrp.rep_closed hS _).mpr ⟨P, c, hc, rfl⟩).2 cd).mpr i
  have ha' : CopyE S Q.1 a := ha
  have hb' : CopyE S Q.1 b := hb
  have hc' : CopyE S P.1 c := hc
  have mc : StrictMono c := hc'.1.1.1.1
  have ma := ha'.1.1.1.1; have mb := hb'.1.1.1.1
  have q (k : Fin P.1.1.1) : ∃ s : Fin Q.1.1.1, a s = c k := ra.symm.subset ⟨k, rfl⟩
  choose s hs using q
  obtain rfl : a ∘ s = c := funext hs
  have ms : StrictMono s := fun k k' h => ma.lt_iff_lt.mp (mc h)
  have e : b ∘ s = d := by
    refine ((mb.comp ms).range_inj hd).mp ?_
    refine Subset.antisymm (fun z hz => rb.subset (range_comp_subset_range _ _ hz)) fun z hz => ?_
    obtain ⟨k, rfl⟩ := rb.symm.subset hz
    obtain ⟨k', hk'⟩ := ra.subset ⟨k, rfl⟩
    exact ⟨k', congrArg b (ma.injective hk')⟩
  have := ((MainBenchMrp.rep_same hS ha hb) P s).mp hc
  rwa [← e]

omit hS in
theorem iso_empty {A : Set (Iio α)} {B : Set (Iio β)} (hA : A = ∅) (hB : B = ∅) : IsoS S A B := by
  subst hA hB
  exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} => isEmptyElim a⟩, ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩, fun a => isEmptyElim a⟩

/-- A map that carries copies to copies takes closed sets to isomorphic closed sets. -/
theorem carry_iso {f : Iio α → Iio β} (H : (rep S).Carries α β f) {n : ℕ} {a : Fin n → Iio α} (ma : StrictMono a) (ca : ClS S (range a)) (α0 : 0 < α) :
    StrictMono (f ∘ a) ∧ ClS S (range (f ∘ a)) ∧ IsoS S (range a) (range (f ∘ a)) := by
  obtain ⟨P, (c : Fin P.1.1.1 → Iio α), hc, e⟩ := (MainBenchMrp.rep_closed hS _).mp ⟨finite_range a, .inr ca⟩
  have hc : CopyE S P.1 c := hc
  have en : P.1.1.1 = n := by
    have h1 := Nat.card_range_of_injective hc.1.1.1.1.injective
    have h2 := Nat.card_range_of_injective ma.injective
    rw [show range c = range a from e] at h1; simpa using h1.symm.trans h2
  obtain ⟨⟨⟨m, d⟩, l⟩, g⟩ := P
  obtain rfl : m = n := en
  obtain rfl : c = a := (hc.1.1.1.1.range_inj ma).mp e
  have hd : CopyE S ((m, d), l) (f ∘ c) := H ⟨((m, d), l), g⟩ c hc
  have p : 0 < m := by obtain ⟨k, -⟩ := (ca.2.1 ⟨0, α0⟩ rfl : _ ∈ range c); exact Nat.zero_lt_of_lt k.2
  have cd := MainBenchMrp.copyE_closed hS g p hd
  exact ⟨hd.1.1.1.1, cd, (MainBenchMrp.rep_iso hS (finite_range c) (.inr ca) (.inr cd)).mp ⟨⟨((m, d), l), g⟩, c, f ∘ c, hc, hd, rfl, rfl⟩⟩
end

namespace Sys
variable {S : Ordinal.{0} → Ordinal.{0}} (hS : StrictMono S) (W : Sys S) {i j : W.I}

/-- The set of values of y in the world i. -/
abbrev V (i : W.I) (y : ℕ) : Set (Iio (ω ^ W.κ i)) := vs (W.φ i) (W.κ i) y

/-- Increasing finite sequences of points have names. -/
theorem nm_tup {n : ℕ} (c : Fin n → Iio (ω ^ W.κ i)) (h : StrictMono c) : ∃ y, ln y = n ∧ Inct (W.D i) (W.L i) y ∧ ∀ a : Fin n, ev (W.φ i) (en y a) = c a := by
  have N (a : Fin n) := ev_onto (W.l i) (W.R i) (c a).2
  choose x hx ex using N
  let P (k z : standard.N) : Prop := ∀ hk : (show ℕ from k) < n, z = x ⟨k, hk⟩
  obtain ⟨y, y1, y2, y3⟩ := exists_seq (𝔐 := standard) (R := P) ((Fn0.memF (𝔐 := standard) (X := relSet P) (Set.mem_univ _) (.pair (.var 0) (.var 1))).of_iff fun v => mem_relSet.symm) n
    fun k hk => ⟨x ⟨k, hk⟩, fun _ => rfl⟩
  have y2 : ln y = n := y2
  have at' (a : Fin n) : en y a = x a := y3 a.1 a.2 a.2
  refine ⟨y, y2, ⟨y1, rfl, fun p hp => ?_, fun p hp q hq => ?_⟩, fun a => by rw [at', ex]⟩
  · rw [show ent (𝔐 := standard) y p = x ⟨p, y2 ▸ hp⟩ from at' ⟨p, y2 ▸ hp⟩]; exact hx _
  · have hp : (show ℕ from p) < n := y2 ▸ hp
    have hq : (show ℕ from q) < p := hq
    have a := at' ⟨p, hp⟩; have b := at' ⟨q, hq.trans hp⟩
    refine lexL.mpr ?_
    rw [show ent (𝔐 := standard) y p = x ⟨p, hp⟩ from a, show ent (𝔐 := standard) y q = x ⟨q, hq.trans hp⟩ from b]
    refine (ev_lt (W.l i) (W.R i) (hx _) (hx _)).mpr ?_
    rw [ex, ex]; exact h (show (⟨q, hq.trans hp⟩ : Fin n) < ⟨p, hp⟩ from hq)

theorem vs_range {y n : ℕ} (e : ln y = n) {c : Fin n → Iio (ω ^ W.κ i)} (h : ∀ a : Fin n, ev (W.φ i) (en y a) = c a) : W.V i y = range c := by
  ext z
  exact ⟨fun ⟨q, hq, k⟩ => ⟨⟨q, e ▸ hq⟩, Subtype.ext ((h ⟨q, e ▸ hq⟩).symm.trans k)⟩, fun ⟨a, k⟩ => ⟨a, e.symm ▸ a.2, (h a).trans (congrArg Subtype.val k)⟩⟩

/-- An increasing enumeration of the values of y is y. -/
theorem align {y n : ℕ} (hy : Inct (W.D i) (W.L i) y) {c : Fin n → Iio (ω ^ W.κ i)} (h : StrictMono c) (r : range c = W.V i y) : n = ln y ∧ ∀ a : Fin n, (c a : Ordinal.{0}) = ev (W.φ i) (en y a) := by
  obtain ⟨e, he⟩ := enum (W.l i) (W.R i) rfl hy
  have hn : n = ln y := by
    have f : Fin n ≃ range c := Equiv.ofInjective c h.injective
    exact Fin.equiv_iff_eq.mp ⟨(f.trans (Equiv.setCongr r)).trans e.symm.toEquiv⟩
  subst hn
  refine ⟨rfl, fun a => ?_⟩
  have m : StrictMono fun a => (e a).1 := fun a b h => e.strictMono h
  have : c = fun a => (e a).1 := (h.range_inj m).mp (by
    rw [r]; ext z; exact ⟨fun hz => ⟨e.symm ⟨z, hz⟩, by simp⟩, fun ⟨a, k⟩ => k ▸ (e a).2⟩)
  rw [this]; exact he a

include hS
/-- **Each finite closed set is the set of values of a closed tuple.** -/
theorem fin_tup {A : Set (Iio (ω ^ W.κ i))} (hA : A.Finite) (cA : ClS S A) : ∃ y, W.Cl i y ∧ W.V i y = A := by
  obtain ⟨P, (c : Fin P.1.1.1 → _), hc, rfl⟩ := (MainBenchMrp.rep_closed hS A).mp ⟨hA, .inr cA⟩
  have hc' : CopyE S P.1 c := hc
  obtain ⟨y, y1, y2, y3⟩ := W.nm_tup c hc'.1.1.1.1
  have e := W.vs_range y1 y3
  exact ⟨y, (W.cl y2).mpr (by rw [show vs (W.φ i) (W.κ i) y = _ from e]; exact cA), e⟩

/-- Every name is a member of a closed tuple. -/
theorem nm_cl {x : ℕ} (hx : x ∈ Nm (W.D i) (W.L i)) : ∃ y, W.Cl i y ∧ ∃ p < ln y, en y p = x := by
  obtain ⟨A, fA, cA, h, -⟩ := MainBenchMrp.exists_hullE hS (finite_singleton (pt (W.l i) (W.R i) hx))
  obtain ⟨y, hy, rfl⟩ := W.fin_tup hS fA cA
  obtain ⟨p, hp, e⟩ := h rfl
  exact ⟨y, hy, p, hp, ev_inj (W.l i) (W.R i) ((W.tup hy).dom p hp) hx e⟩

/-- **Closed tuples with a common datum are copies of one pattern of `rep S`**, place by place. -/
theorem pat_ex {y c : ℕ} (hy : W.Cl i y) (hc : W.Cl j c) (h : ∃ P, W.Dat i P y ∧ W.Dat j P c) : ∃ (Q : (rep S).Pat) (a : Fin ((rep S).size Q) → Iio (ω ^ W.κ i)) (b : Fin ((rep S).size Q) → Iio (ω ^ W.κ j)),
    ((rep S).Copy Q _ a ∧ (rep S).Copy Q _ b) ∧ (range a = W.V i y ∧ range b = W.V j c) ∧ (rep S).size Q = ln y ∧ (∀ k, (a k : Ordinal.{0}) = ev (W.φ i) (en y k)) ∧ ∀ k, (b k : Ordinal.{0}) = ev (W.φ j) (en c k) := by
  have cy := (W.cl (W.tup hy)).mp hy; have cc := (W.cl (W.tup hc)).mp hc
  have fy : (W.V i y).Finite := by
    obtain ⟨e, -⟩ := enum (W.l i) (W.R i) rfl (W.tup hy); exact @Set.toFinite _ _ (Finite.of_equiv _ e.toEquiv)
  obtain ⟨Q, (a : Fin Q.1.1.1 → _), (b : Fin Q.1.1.1 → _), ha, hb, ra, rb⟩ := (MainBenchMrp.rep_iso hS fy (.inr cy) (.inr cc)).mpr ((W.iso hy hc).mp h)
  have ha' : CopyE S Q.1 a := ha
  have hb' : CopyE S Q.1 b := hb
  obtain ⟨n, h1⟩ := W.align (W.tup hy) ha'.1.1.1.1 ra
  obtain ⟨-, h2⟩ := W.align (W.tup hc) hb'.1.1.1.1 rb
  exact ⟨Q, a, b, ⟨ha, hb⟩, ⟨ra, rb⟩, n, h1, h2⟩

/-! ### Recovery -/

/-- g on names keeps all data of closed tuples. -/
def Keep (i j : W.I) (g : ℕ → ℕ) : Prop := ∀ y P c, W.Cl i y → W.Dat i P y → IsSeq (𝔐 := standard) c → ln c = ln y → (∀ p < ln y, en c p = g (en y p)) → Inct (W.D j) (W.L j) c ∧ W.Dat j P c
/-- g names the function f of the points. -/
def Names (i j : W.I) (g : ℕ → ℕ) (f : Iio (ω ^ W.κ i) → Iio (ω ^ W.κ j)) : Prop :=
  ∀ x (hx : x ∈ Nm (W.D i) (W.L i)), g x ∈ Nm (W.D j) (W.L j) ∧ ev (W.φ j) (g x) = f (pt (W.l i) (W.R i) hx)

omit hS in
/-- The names of the images. -/
theorem img_seq (g : ℕ → ℕ) (y : ℕ) : ∃ c, IsSeq (𝔐 := standard) c ∧ ln c = ln y ∧ ∀ p < ln y, en c p = g (en y p) := by
  let P (k z : standard.N) : Prop := z = g (en y k)
  obtain ⟨c, c1, c2, c3⟩ := exists_seq (𝔐 := standard) (R := P) ((Fn0.memF (𝔐 := standard) (X := relSet P) (Set.mem_univ _) (.pair (.var 0) (.var 1))).of_iff fun v => mem_relSet.symm) (ln y)
    fun k _ => ⟨g (en y k), rfl⟩
  exact ⟨c, c1, c2, c3⟩

/-- **A function on names that keeps all data names a function of the points.** -/
theorem keep_fun {g : ℕ → ℕ} (K : W.Keep i j g) : ∃ f, W.Names i j g f := by
  have into {x : ℕ} (hx : x ∈ Nm (W.D i) (W.L i)) : g x ∈ Nm (W.D j) (W.L j) := by
    obtain ⟨y, hy, p, hp, rfl⟩ := W.nm_cl hS hx
    obtain ⟨P, d⟩ := W.ex hy
    obtain ⟨c, c1, c2, c3⟩ := img_seq g y
    exact c3 p hp ▸ (K y P c hy d c1 c2 c3).1.dom p (show p < ln c from c2.symm ▸ hp)
  choose x hx ex using fun z : Iio (ω ^ W.κ i) => ev_onto (W.l i) (W.R i) z.2
  refine ⟨fun z => pt (W.l j) (W.R j) (into (hx z)), fun z hz => ⟨into hz, ?_⟩⟩
  exact congrArg (fun w => ev (W.φ j) (g w)) (ev_inj (W.l i) (W.R i) hz (hx _) (show ev (W.φ i) z = ev (W.φ i) (x (pt (W.l i) (W.R i) hz)) from (ex (pt (W.l i) (W.R i) hz)).symm))

/-- **"g keeps all data" is the hypothesis of `rep_recover`** for the function f that g names. -/
theorem keep_core {g : ℕ → ℕ} {f : Iio (ω ^ W.κ i) → Iio (ω ^ W.κ j)} (N : W.Names i j g f) : W.Keep i j g ↔ (rep S).Carries (ω ^ W.κ i : Ordinal.{0}) (ω ^ W.κ j : Ordinal.{0}) f := by
  constructor
  · intro K P (c : Fin P.1.1.1 → _) hc
    have hc' : CopyE S P.1 c := hc
    rcases Nat.eq_zero_or_pos P.1.1.1 with n | n
    · have E {γ : Ordinal.{0}} (d : Fin P.1.1.1 → Iio γ) : range d = ∅ := by
        haveI : IsEmpty (Fin P.1.1.1) := by rw [n]; infer_instance
        exact range_eq_empty d
      exact copy_of_iso hS hc (d := f ∘ c) (fun a _ _ => absurd (show a.1 < P.1.1.1 from a.2) (by omega)) (.inl (E _)) (iso_empty (E _) (E _))
    have cc := MainBenchMrp.copyE_closed hS P.2 n hc'
    obtain ⟨y, y1, y2, y3⟩ := W.nm_tup c hc'.1.1.1.1
    have ry := W.vs_range y1 y3
    have hy : W.Cl i y := (W.cl y2).mpr (by rw [show vs (W.φ i) (W.κ i) y = _ from ry]; exact cc)
    obtain ⟨Q, d⟩ := W.ex hy
    obtain ⟨z, z1, z2, z3⟩ := img_seq g y
    obtain ⟨T, d'⟩ := K y Q z hy d z1 z2 z3
    have hz := W.tw hy d T d'
    have e (a : Fin P.1.1.1) : ev (W.φ j) (en z a) = (f ∘ c) a := by
      have ha : a.1 < ln y := y1.symm ▸ a.2
      exact (congrArg (ev (W.φ j)) (z3 a.1 ha)).trans ((N _ (y2.dom a.1 ha)).2.trans (congrArg (fun w => (f w : Ordinal.{0})) (Subtype.ext (y3 a))))
    have rz := W.vs_range (z2.trans y1) e
    refine copy_of_iso hS hc (d := f ∘ c) (fun a b h => ?_) (.inr ?_) ?_
    · have hb : b.1 < ln z := (z2.trans y1).symm ▸ b.2
      have := (ev_lt (W.l j) (W.R j) (T.dom a.1 (lt_trans (show a.1 < b.1 from h) hb)) (T.dom b.1 hb)).mp (lexL.mp (T.inc b.1 hb a.1 h))
      rw [show ev (W.φ j) (ent (𝔐 := standard) z a.1) = _ from e a, show ev (W.φ j) (ent (𝔐 := standard) z b.1) = _ from e b] at this
      exact this
    · have := (W.cl T).mp hz; rwa [show vs (W.φ j) (W.κ j) z = _ from rz] at this
    · have := (W.iso hy hz).mp ⟨Q, d, d'⟩
      rwa [show vs (W.φ i) (W.κ i) y = _ from ry, show vs (W.φ j) (W.κ j) z = _ from rz] at this
  · intro H y P c hy d c1 c2 c3
    have T := W.tup hy
    let a (k : Fin (ln y)) : Iio (ω ^ W.κ i) := pt (W.l i) (W.R i) (T.dom k.1 k.2)
    have ra : W.V i y = range a := W.vs_range rfl fun _ => rfl
    have ma : StrictMono a := fun k k' h => (ev_lt (W.l i) (W.R i) (T.dom k.1 k.2) (T.dom k'.1 k'.2)).mp (lexL.mp (T.inc k'.1 k'.2 k.1 h))
    have cy := (W.cl T).mp hy
    have ca : ClS S (range a) := by rw [← ra]; exact cy
    obtain ⟨mf, cf, I'⟩ := carry_iso hS H ma ca (MainMeasSum.pw_pos _)
    have ec (k : Fin (ln y)) : ev (W.φ j) (en c k) = (f ∘ a) k := (congrArg (ev (W.φ j)) (c3 k k.2)).trans (N _ (T.dom k.1 k.2)).2
    have dc (p : ℕ) (hp : p < ln y) : en c p ∈ Nm (W.D j) (W.L j) := by rw [c3 p hp]; exact (N _ (T.dom p hp)).1
    have T' : Inct (W.D j) (W.L j) c := by
      refine ⟨c1, rfl, fun p hp => dc p (c2 ▸ hp), fun p hp q hq => lexL.mpr ?_⟩
      have hp : (show ℕ from p) < ln y := c2 ▸ hp
      have hq : (show ℕ from q) < p := hq
      refine (ev_lt (W.l j) (W.R j) (dc q (hq.trans hp)) (dc p hp)).mpr ?_
      rw [ec ⟨p, hp⟩, ec ⟨q, hq.trans hp⟩]; exact mf (show (⟨q, hq.trans hp⟩ : Fin (ln y)) < ⟨p, hp⟩ from hq)
    have rc : W.V j c = range (f ∘ a) := W.vs_range c2 ec
    have hc : W.Cl j c := (W.cl T').mpr (by rw [show vs (W.φ j) (W.κ j) c = _ from rc]; exact cf)
    obtain ⟨P', d1, d2⟩ := (W.iso hy hc).mpr (by rw [show vs (W.φ i) (W.κ i) y = _ from ra, show vs (W.φ j) (W.κ j) c = _ from rc]; exact I')
    exact ⟨T', W.uq d1 d ▸ d2⟩

/-! ### Types of points -/

/-- **t is the type of the list s of points**: the datum of the least closed superset y, and the places of the points in y. -/
def Ty (i : W.I) (s t : ℕ) : Prop := ∃ y, ((W.Cl i y ∧ Has (𝔐 := standard) y s) ∧ ∀ y', W.Cl i y' → Has (𝔐 := standard) y' s → ∀ p : standard.N, p < len y → ∃ q, q < len y' ∧ ent y' q = ent y p) ∧
  (t = RCA0.pair (𝔐 := standard) (WeakBase.fst (𝔐 := standard) t) (WeakBase.snd (𝔐 := standard) t) ∧ W.Dat i (WeakBase.fst (𝔐 := standard) t) y ∧ Plc (𝔐 := standard) y s (WeakBase.snd (𝔐 := standard) t))
/-- s names the points ρ. -/
def Pn (i : W.I) {m : ℕ} (s : ℕ) (ρ : Fin m → Iio (ω ^ W.κ i)) : Prop := Pts (𝔐 := standard) (W.D i) (W.L i) m s ∧ ∀ a : Fin m, ev (W.φ i) (en s a) = ρ a

variable {m : ℕ} {s s' t t' : ℕ} {ρ : Fin m → Iio (ω ^ W.κ i)} {ρ' : Fin m → Iio (ω ^ W.κ j)}

omit hS in
/-- Points have names, in every order. -/
theorem pn_ex (ρ : Fin m → Iio (ω ^ W.κ i)) : ∃ s, W.Pn i s ρ := by
  have N (a : Fin m) := ev_onto (W.l i) (W.R i) (ρ a).2
  choose x hx ex using N
  let P (k z : standard.N) : Prop := ∀ hk : (show ℕ from k) < m, z = x ⟨k, hk⟩
  obtain ⟨y, y1, y2, y3⟩ := exists_seq (𝔐 := standard) (R := P) ((Fn0.memF (𝔐 := standard) (X := relSet P) (Set.mem_univ _) (.pair (.var 0) (.var 1))).of_iff fun v => mem_relSet.symm) m
    fun k hk => ⟨x ⟨k, hk⟩, fun _ => rfl⟩
  have at' (a : Fin m) : en y a = x a := y3 a.1 a.2 a.2
  refine ⟨y, ⟨y1, y2, fun p hp => ?_⟩, fun a => by rw [at', ex]⟩
  rw [show ent (𝔐 := standard) y p = x ⟨p, hp⟩ from at' ⟨p, hp⟩]; exact hx _
omit hS in
theorem pn_of (hs : Pts (𝔐 := standard) (W.D i) (W.L i) m s) : ∃ ρ : Fin m → Iio (ω ^ W.κ i), W.Pn i s ρ := ⟨fun a => pt (W.l i) (W.R i) (hs.2.2 a.1 a.2), hs, fun _ => rfl⟩

/-- The least closed tuple around the points of s has the least closed superset as its set of values. -/
theorem hull_low {y : ℕ} (n : W.Pn i s ρ) (h : (W.Cl i y ∧ Has (𝔐 := standard) y s) ∧ ∀ y', W.Cl i y' → Has (𝔐 := standard) y' s → ∀ p : standard.N, p < len y → ∃ q, q < len y' ∧ ent y' q = ent y p) :
    range ρ ⊆ W.V i y ∧ ∀ B, ClS S B → range ρ ⊆ B → W.V i y ⊆ B := by
  have ls : ln s = m := n.1.2.1
  have cy := (W.cl (W.tup h.1.1)).mp h.1.1
  have sub : range ρ ⊆ W.V i y := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨p, hp, e⟩ := h.1.2 a.1 (show a.1 < ln s from ls.symm ▸ a.2)
    exact ⟨p, hp, (congrArg (ev (W.φ i)) e).trans (n.2 a)⟩
  refine ⟨sub, fun B cB hB => ?_⟩
  have fy : (W.V i y).Finite := by
    obtain ⟨e, -⟩ := enum (W.l i) (W.R i) rfl (W.tup h.1.1); exact @Set.toFinite _ _ (Finite.of_equiv _ e.toEquiv)
  have cA : ClS S (W.V i y ∩ B) := by
    rw [← sInter_pair]; exact MainBenchMrp.clS_inter S (by rintro A (rfl | rfl); exacts [cy, cB])
  obtain ⟨z, hz, rz⟩ := W.fin_tup hS (fy.subset inter_subset_left) cA
  have k := h.2 z hz fun a ha => by
    have ha : (show ℕ from a) < m := ls ▸ ha
    obtain ⟨q, hq, e⟩ : ρ ⟨a, ha⟩ ∈ W.V i z := rz.symm.subset ⟨sub ⟨_, rfl⟩, hB ⟨_, rfl⟩⟩
    exact ⟨q, hq, ev_inj (W.l i) (W.R i) ((W.tup hz).dom q hq) (n.1.2.2 a ha) (e.trans (n.2 ⟨a, ha⟩).symm)⟩
  rintro x ⟨p, hp, ex⟩
  obtain ⟨q, hq, e⟩ := k p hp
  exact (rz.subset ⟨q, hq, (congrArg (ev (W.φ i)) e).trans ex⟩).2

/-- **Two lists of points, in two worlds, have the same type iff they have a common type of `rep S`.** -/
theorem type_core (hm : 0 < m) (n : W.Pn i s ρ) (n' : W.Pn j s' ρ') (h : W.Ty i s t) (h' : W.Ty j s' t') :
    t = t' ↔ ∃ (P : (rep S).Pat) (σ : Fin m → Fin ((rep S).size P)), HasType S P σ (ω ^ W.κ i) ρ ∧ HasType S P σ (ω ^ W.κ j) ρ' := by
  obtain ⟨y, hu, e, d, p⟩ := h
  obtain ⟨y', hu', e', d', p'⟩ := h'
  obtain ⟨r1, r2⟩ := W.hull_low hS n hu
  obtain ⟨r1', r2'⟩ := W.hull_low hS n' hu'
  have ls : ln s = m := n.1.2.1; have ls' : ln s' = m := n'.1.2.1
  have T := W.tup hu.1.1; have T' := W.tup hu'.1.1
  constructor
  · rintro rfl
    obtain ⟨Q, a, b, ⟨ha, hb⟩, ⟨ra, rb⟩, q, h1, h2⟩ := W.pat_ex hS hu.1.1 hu'.1.1 ⟨_, d, d'⟩
    let σ (k : Fin m) : Fin ((rep S).size Q) := ⟨en (WeakBase.snd (𝔐 := standard) t) k, by
      rw [q]; exact (p.2.2 k.1 (show k.1 < ln s from ls.symm ▸ k.2)).1⟩
    refine ⟨Q, σ, ⟨a, ha, funext fun k => Subtype.ext ?_, fun B cB hB => ra.symm ▸ r2 B cB hB⟩, ⟨b, hb, funext fun k => Subtype.ext ?_, fun B cB hB => rb.symm ▸ r2' B cB hB⟩⟩
    · exact (n.2 k).symm.trans ((congrArg (ev (W.φ i)) (p.2.2 k.1 (show k.1 < ln s from ls.symm ▸ k.2)).2).symm.trans (h1 (σ k)).symm)
    · exact (n'.2 k).symm.trans ((congrArg (ev (W.φ j)) (p'.2.2 k.1 (show k.1 < ln s' from ls'.symm ▸ k.2)).2).symm.trans (h2 (σ k)).symm)
  · rintro ⟨P, σ, ⟨x, hx, ex, lx⟩, ⟨x', hx', ex', lx'⟩⟩
    have c1 : CopyE S P.1 x := hx
    have c2 : CopyE S P.1 x' := hx'
    have p0 : 0 < P.1.1.1 := Nat.zero_lt_of_lt (show (σ ⟨0, hm⟩).1 < P.1.1.1 from (σ ⟨0, hm⟩).2)
    have rx : range x = W.V i y := Subset.antisymm (lx _ ((W.cl T).mp hu.1.1) r1) (r2 _ (MainBenchMrp.copyE_closed hS P.2 p0 c1) (by rw [ex]; exact range_comp_subset_range _ _))
    have rx' : range x' = W.V j y' := Subset.antisymm (lx' _ ((W.cl T').mp hu'.1.1) r1') (r2' _ (MainBenchMrp.copyE_closed hS P.2 p0 c2) (by rw [ex']; exact range_comp_subset_range _ _))
    obtain ⟨-, a1⟩ := W.align T c1.1.1.1.1 rx
    obtain ⟨ny, -⟩ := W.align T c1.1.1.1.1 rx
    obtain ⟨ny', a2⟩ := W.align T' c2.1.1.1.1 rx'
    have cy := (W.cl T).mp hu.1.1; have cy' := (W.cl T').mp hu'.1.1
    obtain ⟨P0, g1, g2⟩ := (W.iso hu.1.1 hu'.1.1).mpr ((MainBenchMrp.rep_iso hS (show (W.V i y).Finite by rw [← rx]; exact finite_range x) (.inr cy) (.inr cy')).mp ⟨P, x, x', hx, hx', rx, rx'⟩)
    have f : WeakBase.fst (𝔐 := standard) t = WeakBase.fst (𝔐 := standard) t' := (W.uq d g1).trans (W.uq d' g2).symm
    have pl {k : ℕ} (hk : k < m) : en (WeakBase.snd (𝔐 := standard) t) k = σ ⟨k, hk⟩ := by
      obtain ⟨u, v⟩ := p.2.2 k (show k < ln s from ls.symm ▸ hk)
      have w : (σ ⟨k, hk⟩).1 < ln y := ny ▸ (σ ⟨k, hk⟩).2
      refine (T.eq_iff (pw_lin (W.l i)) u w).mp (v.trans (ev_inj (W.l i) (W.R i) (n.1.2.2 k hk) (T.dom _ w) ?_))
      exact (n.2 ⟨k, hk⟩).trans ((congrArg Subtype.val (congrFun ex ⟨k, hk⟩)).trans (a1 (σ ⟨k, hk⟩)))
    have pl' {k : ℕ} (hk : k < m) : en (WeakBase.snd (𝔐 := standard) t') k = σ ⟨k, hk⟩ := by
      obtain ⟨u, v⟩ := p'.2.2 k (show k < ln s' from ls'.symm ▸ hk)
      have w : (σ ⟨k, hk⟩).1 < ln y' := ny' ▸ (σ ⟨k, hk⟩).2
      refine (T'.eq_iff (pw_lin (W.l j)) u w).mp (v.trans (ev_inj (W.l j) (W.R j) (n'.1.2.2 k hk) (T'.dom _ w) ?_))
      exact (n'.2 ⟨k, hk⟩).trans ((congrArg Subtype.val (congrFun ex' ⟨k, hk⟩)).trans (a2 (σ ⟨k, hk⟩)))
    have g : WeakBase.snd (𝔐 := standard) t = WeakBase.snd (𝔐 := standard) t' := by
      have l1 : ln (WeakBase.snd (𝔐 := standard) t) = m := p.2.1.trans ls
      have l2 : ln (WeakBase.snd (𝔐 := standard) t') = m := p'.2.1.trans ls'
      refine seq_ext (𝔐 := standard) p.1 p'.1 (l1.trans l2.symm) fun k hk => ?_
      have hk : (show ℕ from k) < m := l1 ▸ hk
      exact (pl hk).trans (pl' hk).symm
    rw [e, e', f, g]

/-- s has a type in Θ. -/
def TyIn (i : W.I) (Θ : Set ℕ) (s : ℕ) : Prop := ∃ t, t ∈ Θ ∧ W.Ty i s t
/-- s is a minimal list of m points with a type in Θ. -/
def Mi (i : W.I) (m : ℕ) (Θ : Set ℕ) (s : ℕ) : Prop := (Pts (𝔐 := standard) (W.D i) (W.L i) m s ∧ W.TyIn i Θ s) ∧ ∀ s', Pts (𝔐 := standard) (W.D i) (W.L i) m s' → W.TyIn i Θ s' → Abv (𝔐 := standard) (W.L i) m s' s → s' = s
/-- s is the least list of m points of the type t. -/
def Le (i : W.I) (m t s : ℕ) : Prop := (Pts (𝔐 := standard) (W.D i) (W.L i) m s ∧ W.Ty i s t) ∧ ∀ s', Pts (𝔐 := standard) (W.D i) (W.L i) m s' → W.Ty i s' t → Abv (𝔐 := standard) (W.L i) m s s'

omit hS in
theorem abv_iff {ρ' : Fin m → Iio (ω ^ W.κ i)} (n : W.Pn i s ρ) (n' : W.Pn i s' ρ') : Abv (𝔐 := standard) (W.L i) m s s' ↔ ρ ≤ ρ' := by
  constructor
  · intro h a
    have := (not_congr (ev_lt (W.l i) (W.R i) (n'.1.2.2 a.1 a.2) (n.1.2.2 a.1 a.2))).mp (h a.1 a.2)
    rw [show ev (W.φ i) (ent (𝔐 := standard) s' a.1) = _ from n'.2 a, show ev (W.φ i) (ent (𝔐 := standard) s a.1) = _ from n.2 a] at this
    exact not_lt.mp this
  · intro h a ha q
    have := (ev_lt (W.l i) (W.R i) (n'.1.2.2 a ha) (n.1.2.2 a ha)).mp q
    rw [show ev (W.φ i) (ent (𝔐 := standard) s' a) = _ from n'.2 ⟨a, ha⟩, show ev (W.φ i) (ent (𝔐 := standard) s a) = _ from n.2 ⟨a, ha⟩] at this
    exact absurd this (not_lt.mpr (h ⟨a, ha⟩))
omit hS in
theorem pn_eq {ρ' : Fin m → Iio (ω ^ W.κ i)} (n : W.Pn i s ρ) (n' : W.Pn i s' ρ') : s = s' ↔ ρ = ρ' := by
  constructor
  · rintro rfl; exact funext fun a => Subtype.ext ((n.2 a).symm.trans (n'.2 a))
  · rintro rfl
    exact seq_ext (𝔐 := standard) n.1.1 n'.1.1 (n.1.2.1.trans n'.1.2.1.symm) fun k hk => by
      have hk : (show ℕ from k) < m := n.1.2.1 ▸ hk
      exact ev_inj (W.l i) (W.R i) (n.1.2.2 k hk) (n'.1.2.2 k hk) ((n.2 ⟨k, hk⟩).trans (n'.2 ⟨k, hk⟩).symm)

/-- **"Least list of its type" says: the places σ of the least copy of P**, if the list has the type (P, σ). -/
theorem lea_core (hm : 0 < m) (lea : (rep S).Least (ω ^ W.κ i : Ordinal.{0})) (n : W.Pn i s ρ) (h : W.Ty i s t) (ex : ∀ s, Pts (𝔐 := standard) (W.D i) (W.L i) m s → ∃ t, W.Ty i s t) {P : (rep S).Pat} {σ : Fin m → Fin ((rep S).size P)} (H : HasType S P σ (ω ^ W.κ i) ρ) :
    W.Le i m t s ↔ ∃ c : Fin ((rep S).size P) → Iio (ω ^ W.κ i), (rep S).LeastCopy P (ω ^ W.κ i : Ordinal.{0}) c ∧ ρ = c ∘ σ := by
  have H0 := H
  obtain ⟨x, hx, ex', -⟩ := H
  constructor
  · intro L'
    obtain ⟨c, hc⟩ := lea P ⟨x, hx⟩
    refine ⟨c, hc, ?_⟩
    have Hc : HasType S P σ (ω ^ W.κ i) (c ∘ σ) := MainBenchMrp.hasType_inv hS P hm σ P _ _ x c σ hx hc.1 (ex' ▸ H0)
    obtain ⟨s', n'⟩ := W.pn_ex (c ∘ σ)
    obtain ⟨t', h'⟩ := ex s' n'.1
    obtain rfl := (W.type_core hS hm n n' h h').mpr ⟨P, σ, H0, Hc⟩
    refine le_antisymm ((W.abv_iff n n').mp (L'.2 s' n'.1 h')) ?_
    rw [ex']; exact fun a => hc.2 x hx (σ a)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨n.1, h⟩, fun s' hs' h' => ?_⟩
    obtain ⟨ρ', n'⟩ := W.pn_of hs'
    obtain ⟨P1, σ1, ⟨x1, k1, e1, m1⟩, ⟨x2, k2, e2, m2⟩⟩ := (W.type_core hS hm n n' h h').mp rfl
    have : HasType S P σ (ω ^ W.κ i) (x2 ∘ σ1) := MainBenchMrp.hasType_inv hS P hm σ P1 _ _ x1 x2 σ1 k1 k2 (e1 ▸ H0)
    obtain ⟨z, hz, ez, -⟩ := this
    refine (W.abv_iff n n').mpr ?_
    rw [e2, ez]; exact fun a => hc.2 z hz (σ a)

omit hS in
/-- "Minimal" has the same meaning, if the property has. -/
theorem min_core {Θ : Set ℕ} {Φ : (Fin m → Iio (ω ^ W.κ i)) → Prop} (E : ∀ s ρ, W.Pn i s ρ → (Φ ρ ↔ W.TyIn i Θ s)) (n : W.Pn i s ρ) : Minimal Φ ρ ↔ W.Mi i m Θ s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨n.1, (E s ρ n).mp h1⟩, fun s' hs' h' a => ?_⟩
    obtain ⟨ρ', n'⟩ := W.pn_of hs'
    have q := (W.abv_iff n' n).mp a
    exact (W.pn_eq n' n).mpr (le_antisymm q (h2 ((E s' ρ' n').mpr h') q))
  · rintro ⟨⟨-, h1⟩, h2⟩
    refine ⟨(E s ρ n).mpr h1, fun ρ' h' q => ?_⟩
    obtain ⟨s', n'⟩ := W.pn_ex ρ'
    exact ((W.pn_eq n' n).mp (h2 s' n'.1 ((E s' ρ' n').mp h') ((W.abv_iff n' n).mpr q))).symm.le

/-- The hypothesis of `closed_parts` on a property of m points in all worlds. -/
def InvS (S : Ordinal.{0} → Ordinal.{0}) (m : ℕ) (Φ : ∀ α : Ordinal.{0}, (Fin m → Iio α) → Prop) : Prop :=
  ∀ (P : (rep S).Pat) (α β : Ordinal.{0}) (c : Fin ((rep S).size P) → Iio α) (d : Fin ((rep S).size P) → Iio β) (s : Fin m → Fin ((rep S).size P)),
    (rep S).Copy P α c → (rep S).Copy P β d → Φ α (c ∘ s) → Φ β (d ∘ s)

/-- **The properties of `closed_parts` are the sets of types**, on the worlds of the family: each Φ with the hypothesis is given by a set Θ of types, and each Θ by such a Φ; and then "minimal" is the same. -/
theorem parts_core (hm : 0 < m) (ex : ∀ i s, Pts (𝔐 := standard) (W.D i) (W.L i) m s → ∃ t, W.Ty i s t) :
    (∀ Φ, InvS S m Φ → ∃ Θ : Set ℕ, ∀ i s ρ, W.Pn i s ρ → (Φ (ω ^ W.κ i) ρ ↔ W.TyIn i Θ s) ∧ (Minimal (Φ (ω ^ W.κ i)) ρ ↔ W.Mi i m Θ s)) ∧
    ∀ Θ : Set ℕ, ∃ Φ, InvS S m Φ ∧ ∀ i s ρ, W.Pn i s ρ → (Φ (ω ^ W.κ i) ρ ↔ W.TyIn i Θ s) ∧ (Minimal (Φ (ω ^ W.κ i)) ρ ↔ W.Mi i m Θ s) := by
  constructor
  · intro Φ inv
    let Θ : Set ℕ := {t | ∃ (i : W.I) (s : ℕ) (ρ : Fin m → Iio (ω ^ W.κ i)), W.Pn i s ρ ∧ W.Ty i s t ∧ Φ _ ρ}
    have E (i : W.I) (s : ℕ) (ρ : Fin m → Iio (ω ^ W.κ i)) (n : W.Pn i s ρ) : Φ (ω ^ W.κ i) ρ ↔ W.TyIn i Θ s := by
      constructor
      · intro h; obtain ⟨t, ht⟩ := ex i s n.1; exact ⟨t, ⟨i, s, ρ, n, ht, h⟩, ht⟩
      · rintro ⟨t, ⟨j, s', ρ', n', ht', h⟩, ht⟩
        obtain ⟨P, σ, ⟨x, hx, rfl, -⟩, ⟨x', hx', rfl, -⟩⟩ := (W.type_core hS hm n' n ht' ht).mp rfl
        exact inv P _ _ x x' σ hx hx' h
    exact ⟨Θ, fun i s ρ n => ⟨E i s ρ n, W.min_core (E i) n⟩⟩
  · intro Θ
    let Φ (α : Ordinal.{0}) (ρ : Fin m → Iio α) : Prop := ∃ (P : (rep S).Pat) (σ : Fin m → Fin ((rep S).size P)), HasType S P σ α ρ ∧
      ∃ (i : W.I) (s : ℕ) (ρ' : Fin m → Iio (ω ^ W.κ i)), W.Pn i s ρ' ∧ W.TyIn i Θ s ∧ HasType S P σ _ ρ'
    have E (i : W.I) (s : ℕ) (ρ : Fin m → Iio (ω ^ W.κ i)) (n : W.Pn i s ρ) : Φ (ω ^ W.κ i) ρ ↔ W.TyIn i Θ s := by
      constructor
      · rintro ⟨P, σ, h, j, s', ρ', n', ⟨t, ht, k⟩, h'⟩
        obtain ⟨t', k'⟩ := ex i s n.1
        obtain rfl := (W.type_core hS hm n' n k k').mpr ⟨P, σ, h', h⟩
        exact ⟨t, ht, k'⟩
      · rintro ⟨t, ht, k⟩
        obtain ⟨P, σ, h, -⟩ := (W.type_core hS hm n n k k).mp rfl
        exact ⟨P, σ, h, i, s, ρ, n, ⟨t, ht, k⟩, h⟩
    refine ⟨Φ, ?_, fun i s ρ n => ⟨E i s ρ n, W.min_core (E i) n⟩⟩
    rintro Q α β c d σ hc hd ⟨P, σ', h, r⟩
    exact ⟨P, σ', MainBenchMrp.hasType_inv hS P hm σ' Q α β c d σ hc hd h, r⟩
end Sys

end LogicUnity.CrossRepo.WeakBase.Omr
