import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageMove

/-!
# The iterate along any order is a level: the sets of the functions

The section `Den` of `CoitLitSet` for any linear order I along which the iterate of the ordinals is well-ordered. `Den F y`: y is the set of the
function F, in the levels over `stN`. `stV`: the subsets of κ' in the class of `stN`; `lev_stV`: the levels over the two are the same.

`stage_iso`: **the iterate of (L_δ[V], ∈, V) along I is isomorphic to (L_δ'[V'], ∈, V')**, where δ' is the length of the iterate of δ and V' is
`stV`. The class of a constant function to an ordinal a has the place of the constant a, so κ goes to κ'.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-! ### The predicate -/

section Pred
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}
variable (hδ : LimC (typeLT A)) (m : IsMeasure c U)
variable (I : Type u) [LinearOrder I] [WellFoundedLT ((innerShort hδ m).Iter I)]

/-- `stN` depends on the part below κ' only. -/
theorem stN_part {Y Y' : Set Ordinal.{u}} (e : ∀ a < js hδ m I c, (a ∈ Y ↔ a ∈ Y')) : Y ∈ stN hδ m I ↔ Y' ∈ stN hδ m I :=
  ⟨fun ⟨q, h, k⟩ => ⟨q, h, fun p hp => (k p hp).trans (e _ (place_lt.mpr hp))⟩,
    fun ⟨q, h, k⟩ => ⟨q, h, fun p hp => (k p hp).trans (e _ (place_lt.mpr hp)).symm⟩⟩

/-- **The image of the predicate**, as a family of subsets of κ'. -/
def stV : Set ZFSet.{u} := {y | y ⊆ (js hδ m I c).toZFSet ∧ y ∈ cls (stN hδ m I)}

theorem stV_sub : ∀ x ∈ stV hδ m I, x ⊆ (js hδ m I c).toZFSet := fun _ h => h.1

theorem low_stV : low (js hδ m I c) (stV hδ m I) = stN hδ m I := by
  ext Y
  have sub : os (js hδ m I c) Y ⊆ (js hδ m I c).toZFSet := fun z hz => by
    obtain ⟨a, h, -, rfl⟩ := Rel.mem_os.mp hz; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr h
  have e : {a : Ordinal.{u} | a.toZFSet ∈ os (js hδ m I c) Y} ∈ stN hδ m I ↔ Y ∈ stN hδ m I := stN_part hδ m I fun a ha => by
    rw [mem_setOf_eq, Rel.mem_os]
    exact ⟨fun ⟨b, _, h, e⟩ => Ordinal.toZFSet_injective e ▸ h, fun h => ⟨a, ha, h, rfl⟩⟩
  constructor
  · exact fun h => e.mp h.2.1
  · exact fun h => ⟨sub, e.mpr h, fun z hz => by obtain ⟨a, -, -, k⟩ := Rel.mem_os.mp hz; exact ⟨a, k⟩⟩

theorem lev_stV (a : Ordinal.{u}) : Lev (cls (stN hδ m I)) a = Lev (stV hδ m I) a := by
  rw [← low_stV, Rel.lev_low (stV_sub hδ m I)]

end Pred

section Den
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A)) (m : IsMeasure c (low (place c) V))
variable {I : Type u} [LinearOrder I]
  [WellFoundedLT ((innerShort (hE.limC (pos_type c)) m).Iter I)]

/-- The values of q as sets. -/
noncomputable def vl (d o : A) (q : (innerShort (hE.limC (pos_type c)) m).Iter I) (s : I → Iio c) : ZFSet.{u} :=
  nam (lift c (low (place c) V)) (place d) (place o) (place ((innerShort (hE.limC (pos_type c)) m).nm q s))

/-- The set of q in the iterate. -/
noncomputable def vs (d o : A) (q : (innerShort (hE.limC (pos_type c)) m).Iter I) : ZFSet.{u} :=
  nam (stN (hE.limC (pos_type c)) m I) (js (hE.limC (pos_type c)) m I d) (js (hE.limC (pos_type c)) m I o) (place q)

/-- **y is the set of the function F.** -/
def Den (F : (I → Iio c) → ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∃ t d o, Rdy c (low (place c) V) t d o ∧ ∃ q, q < jc (hE.limC (pos_type c)) m I d ∧
    (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = F s} ∧ y = vs hE m d o q

theorem ae_lt {d : A} {q : (innerShort (hE.limC (pos_type c)) m).Iter I} (hq : q < jc (hE.limC (pos_type c)) m I d) :
    (inner (hE.limC (pos_type c)) m).ae {s | (innerShort (hE.limC (pos_type c)) m).nm q s < d} :=
  AE.mono (AE.inter (((innerShort (hE.limC (pos_type c)) m).lt_iff _ _).mp hq) (jc_nm (hE.limC (pos_type c)) m I d)) fun s hs => by
    have h1 : (innerShort (hE.limC (pos_type c)) m).nm q s < (innerShort (hE.limC (pos_type c)) m).nm (jc (hE.limC (pos_type c)) m I d) s := hs.1
    have h2 : (innerShort (hE.limC (pos_type c)) m).nm (jc (hE.limC (pos_type c)) m I d) s = d := hs.2
    rwa [h2] at h1

include hV in
/-- Elements of the iterate below d have functions. -/
theorem exists_name {t d o : A} (g : Rdy c (low (place c) V) t d o) {q : (innerShort (hE.limC (pos_type c)) m).Iter I}
    (hq : q < jc (hE.limC (pos_type c)) m I d) :
    ∃ F ∈ SName c V I, (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = F s} := by
  obtain ⟨G, hG, kG⟩ := g.graph hV hE
  obtain ⟨n, f, a, hf, e⟩ := (innerShort (hE.limC (pos_type c)) m).nm_mem q
  obtain ⟨F, hF, k⟩ := sfun_of_num hV hE hG kG hf
  refine ⟨_, ⟨n, F, a, hF, rfl⟩, AE.mono (ae_lt hE m hq) fun s hs => ?_⟩
  have hs : (innerShort (hE.limC (pos_type c)) m).nm q s < d := hs
  change vl hE m d o q s = F (s ∘ a)
  rw [vl]
  rw [e] at hs ⊢
  exact (k _ (place_lt.mpr hs)).symm

include hV in
/-- Functions with values in level d have elements of the iterate below d. -/
theorem exists_elt {t d o : A} (g : Rdy c (low (place c) V) t d o) {F : (I → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V I)
    (b : (inner (hE.limC (pos_type c)) m).ae {s | F s ∈ Lev V (place d)}) :
    ∃ q, q < jc (hE.limC (pos_type c)) m I d ∧ (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = F s} := by
  obtain ⟨G, hG, kG⟩ := g.graph hV hE
  obtain ⟨n, f, a, hf, rfl⟩ := hF
  obtain ⟨x, hx, k⟩ := num_of_sfun hV hE hG kG (typein_lt_type _ d) hf
  have mem : (fun s => x (s ∘ a)) ∈ (innerShort (hE.limC (pos_type c)) m).names I := ⟨n, x, a, hx, rfl⟩
  have key := AE.inter ((innerShort (hE.limC (pos_type c)) m).nm_el mem) b
  refine ⟨(innerShort (hE.limC (pos_type c)) m).el _ mem, ?_, ?_⟩
  · refine ((innerShort (hE.limC (pos_type c)) m).lt_iff _ _).mpr (AE.mono (AE.inter key (jc_nm (hE.limC (pos_type c)) m I d)) fun s hs => ?_)
    have h1 : (innerShort (hE.limC (pos_type c)) m).nm ((innerShort (hE.limC (pos_type c)) m).el _ mem) s = x (s ∘ a) := hs.1.1
    have h2 : (innerShort (hE.limC (pos_type c)) m).nm (jc (hE.limC (pos_type c)) m I d) s = d := hs.2
    change (innerShort (hE.limC (pos_type c)) m).nm _ s < (innerShort (hE.limC (pos_type c)) m).nm _ s
    rw [h1, h2]
    exact place_lt.mp (k _ ((g.lev hV).mp hs.1.2)).1
  · refine AE.mono key fun s hs => ?_
    have h1 : (innerShort (hE.limC (pos_type c)) m).nm ((innerShort (hE.limC (pos_type c)) m).el _ mem) s = x (s ∘ a) := hs.1
    change nam _ _ _ (place ((innerShort (hE.limC (pos_type c)) m).nm _ s)) = _
    rw [h1]
    exact (k _ ((g.lev hV).mp hs.2)).2

include hV in
/-- An element of the set of q, also as an element of the set of q', if q and q' have the same values. -/
theorem den_step {t d o t' d' o' : A} (g : Rdy c (low (place c) V) t d o) (g' : Rdy c (low (place c) V) t' d' o')
    {q q' : (innerShort (hE.limC (pos_type c)) m).Iter I} (hq : q < jc (hE.limC (pos_type c)) m I d)
    (hq' : q' < jc (hE.limC (pos_type c)) m I d')
    (e : (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = vl hE m d' o' q' s}) {z : ZFSet.{u}} (hz : z ∈ vs hE m d o q) :
    ∃ F, Den hE m (I := I) F z ∧ ∃ z' ∈ vs hE m d' o' q', Den hE m (I := I) F z' := by
  obtain ⟨x, h1, -, -, rfl⟩ := mem_nam.mp hz
  obtain ⟨p, rfl⟩ := place_onto (h1.trans (typein_lt_type _ _))
  have hp : p < jc (hE.limC (pos_type c)) m I d := place_lt.mp h1
  have k := (bin_iter (hE.limC (pos_type c)) m g 0 p q hp hq).mp hz
  obtain ⟨F, hF, eF⟩ := exists_name hV hE m g hp
  have low' := ae_lt hE m hq'
  obtain ⟨p', hp', e'⟩ := exists_elt hV hE m g' hF (AE.mono (AE.inter (AE.inter k eF) (AE.inter e low')) fun s hs => by
    have a1 : vl hE m d o p s ∈ vl hE m d o q s := hs.1.1
    have a2 : vl hE m d o p s = F s := hs.1.2
    have a3 : vl hE m d o q s = vl hE m d' o' q' s := hs.2.1
    have a4 : (innerShort (hE.limC (pos_type c)) m).nm q' s < d' := hs.2.2
    change F s ∈ Lev V (place d')
    rw [← a2]
    rw [a3] at a1
    exact lev_transitive (V := V) (place d') _ ((g'.lev hV).mpr ⟨_, place_lt.mpr a4, rfl⟩) _ a1)
  refine ⟨F, ⟨t, d, o, g, p, hp, eF, rfl⟩, vs hE m d' o' p', ?_, t', d', o', g', p', hp', e', rfl⟩
  refine (bin_iter (hE.limC (pos_type c)) m g' 0 p' q' hp' hq').mpr (AE.mono (AE.inter (AE.inter k eF) (AE.inter e e')) fun s hs => ?_)
  have a1 : vl hE m d o p s ∈ vl hE m d o q s := hs.1.1
  have a2 : vl hE m d o p s = F s := hs.1.2
  have a3 : vl hE m d o q s = vl hE m d' o' q' s := hs.2.1
  have a4 : vl hE m d' o' p' s = F s := hs.2.2
  change vl hE m d' o' p' s ∈ vl hE m d' o' q' s
  rw [a4, ← a2, ← a3]; exact a1

include hV in
/-- **The set of a function is unique.** -/
theorem den_unique {y y' : ZFSet.{u}} {F : (I → Iio c) → ZFSet.{u}} (k : Den hE m F y) (k' : Den hE m F y') : y = y' := by
  induction y using ZFSet.inductionOn generalizing y' F with
  | _ y ih =>
    obtain ⟨t, d, o, g, q, hq, e, rfl⟩ := k
    obtain ⟨t', d', o', g', q', hq', e', rfl⟩ := k'
    have ee : (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = vl hE m d' o' q' s} :=
      AE.mono (AE.inter e e') fun s hs => (show vl hE m d o q s = F s from hs.1).trans (show vl hE m d' o' q' s = F s from hs.2).symm
    ext z
    constructor
    · intro hz
      obtain ⟨F', k1, z', hz', k2⟩ := den_step hV hE m g g' hq hq' ee hz
      rw [ih z hz k1 k2]; exact hz'
    · intro hz
      obtain ⟨F', k1, z', hz', k2⟩ := den_step hV hE m g' g hq' hq
        (AE.mono ee fun s hs => (show vl hE m d o q s = vl hE m d' o' q' s from hs).symm) hz
      rw [← ih z' hz' k2 k1]; exact hz'

include hV in
/-- Two functions have elements of the iterate for the same triple. -/
theorem exists_den₂ {F F' : (I → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V I) (hF' : F' ∈ SName c V I) :
    ∃ t d o, Rdy c (low (place c) V) t d o ∧ ∃ q q', (q < jc (hE.limC (pos_type c)) m I d ∧
      (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = F s}) ∧ q' < jc (hE.limC (pos_type c)) m I d ∧
        (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q' s = F' s} := by
  obtain ⟨n, f, a, hf, rfl⟩ := hF
  obtain ⟨n', f', a', hf', rfl⟩ := hF'
  obtain ⟨b, hb⟩ := hf.bounded hV hE
  obtain ⟨b', hb'⟩ := hf'.bounded hV hE
  obtain ⟨t, d, o, l, g⟩ := exists_rdy (c := c) (U := low (place c) V) hE (max b b')
  obtain ⟨q, k⟩ := exists_elt hV hE m g ⟨n, f, a, hf, rfl⟩ (ae_of_forall _ fun s =>
    lev_mono (place_lt.mpr ((le_max_left _ _).trans_lt l)).le (hb _))
  obtain ⟨q', k'⟩ := exists_elt hV hE m g ⟨n', f', a', hf', rfl⟩ (ae_of_forall _ fun s =>
    lev_mono (place_lt.mpr ((le_max_right _ _).trans_lt l)).le (hb' _))
  exact ⟨t, d, o, g, q, q', k, k'⟩

include hV in
theorem exists_den {F : (I → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V I) : ∃ y, Den hE m F y := by
  obtain ⟨t, d, o, g, q, -, k, -⟩ := exists_den₂ hV hE m hF hF
  exact ⟨_, t, d, o, g, q, k.1, k.2, rfl⟩

include hV in
/-- **Membership and equality of the sets are membership and equality almost everywhere.** -/
theorem den_bin (k : Fin 3) {F F' : (I → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V I) (hF' : F' ∈ SName c V I)
    {y y' : ZFSet.{u}} (e : Den hE m F y) (e' : Den hE m F' y') :
    Bn k y y' ↔ (inner (hE.limC (pos_type c)) m).ae {s | Bn k (F s) (F' s)} := by
  obtain ⟨t, d, o, g, q, q', ⟨h1, h2⟩, h3, h4⟩ := exists_den₂ hV hE m hF hF'
  rw [den_unique hV hE m e ⟨t, d, o, g, q, h1, h2, rfl⟩, den_unique hV hE m e' ⟨t, d, o, g, q', h3, h4, rfl⟩]
  have b (N : Set (Set Ordinal.{u})) (D eo x y) : Bin N D eo k x y ↔ Bn k (nam N D eo x) (nam N D eo y) := by
    match k with | 0 => rfl | 1 => rfl | 2 => rfl
  refine (b _ _ _ _ _).symm.trans ((bin_iter (hE.limC (pos_type c)) m g k q q' h1 h3).trans ?_)
  have key (s) (hs : vl hE m d o q s = F s ∧ vl hE m d o q' s = F' s) :
      Bin (lift c (low (place c) V)) (place d) (place o) k (place ((innerShort (hE.limC (pos_type c)) m).nm q s))
        (place ((innerShort (hE.limC (pos_type c)) m).nm q' s)) ↔ Bn k (F s) (F' s) := by
    rw [b, ← hs.1, ← hs.2]; exact Iff.rfl
  exact ⟨fun a => AE.mono (AE.inter a (AE.inter h2 h4)) fun s hs => (key s hs.2).mp hs.1,
    fun a => AE.mono (AE.inter a (AE.inter h2 h4)) fun s hs => (key s hs.2).mpr hs.1⟩

include hV in
/-- **The predicate.** -/
theorem den_big {F : (I → Iio c) → ZFSet.{u}} {y : ZFSet.{u}} (e : Den hE m F y) :
    y ∈ cls (stN (hE.limC (pos_type c)) m I) ↔ (inner (hE.limC (pos_type c)) m).ae {s | F s ∈ cls (low (place c) V)} := by
  obtain ⟨t, d, o, g, q, h1, h2, rfl⟩ := e
  refine (big_iter (hE.limC (pos_type c)) m g q h1).trans ?_
  rw [lift_low]
  have key (s) (hs : vl hE m d o q s = F s) : nam (low (place c) V) (place d) (place o)
      (place ((innerShort (hE.limC (pos_type c)) m).nm q s)) ∈ cls (low (place c) V) ↔ F s ∈ cls (low (place c) V) := by
    rw [← hs, vl, lift_low]
  exact ⟨fun a => AE.mono (AE.inter a h2) fun s hs => (key s hs.2).mp hs.1,
    fun a => AE.mono (AE.inter a h2) fun s hs => (key s hs.2).mpr hs.1⟩

include hV in
/-- **The sets of the functions are the elements of the level of length δ' over `stN`.** -/
theorem den_onto (y : ZFSet.{u}) : (∃ F ∈ SName c V I, Den hE m F y) ↔
    y ∈ Lev (cls (stN (hE.limC (pos_type c)) m I)) (typeLT ((innerShort (hE.limC (pos_type c)) m).Iter I)) := by
  constructor
  · rintro ⟨F, -, t, d, o, g, q, h1, h2, rfl⟩
    exact lev_mono (typein_lt_type _ _).le ((star (hE.limC (pos_type c)) m (I := I) g).into (place_lt.mpr h1))
  · intro hy
    rw [Rel.lev_limit (Closed.limit (iter_limC (hE.limC (pos_type c)) m).1)] at hy
    simp only [mem_iUnion, mem_Iio, exists_prop] at hy
    obtain ⟨b, hb, hy⟩ := hy
    obtain ⟨p, rfl⟩ := place_onto hb
    obtain ⟨a, ha, -⟩ := exists_jc (hE.limC (pos_type c)) m I p
    obtain ⟨t, d, o, l, g⟩ := exists_rdy (c := c) (U := low (place c) V) hE a
    have pd := ha.trans (jc_lt (hE.limC (pos_type c)) m I l)
    obtain ⟨x, hx, rfl⟩ := (star (hE.limC (pos_type c)) m (I := I) g).onto (lev_mono (place_lt.mpr pd).le hy)
    obtain ⟨q, rfl⟩ := place_onto (hx.trans (typein_lt_type _ _))
    obtain ⟨F, hF, e⟩ := exists_name hV hE m g (place_lt.mp hx)
    exact ⟨F, hF, t, d, o, g, q, place_lt.mp hx, e, rfl⟩

include hV in
theorem den_sub {F F' : (I → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V I) (hF' : F' ∈ SName c V I)
    {y y' : ZFSet.{u}} (e : Den hE m F y) (e' : Den hE m F' y') :
    y ⊆ y' ↔ (inner (hE.limC (pos_type c)) m).ae {s | F s ⊆ F' s} := by
  obtain ⟨t, d, o, g, q, q', ⟨h1, h2⟩, h3, h4⟩ := exists_den₂ hV hE m hF hF'
  rw [den_unique hV hE m e ⟨t, d, o, g, q, h1, h2, rfl⟩, den_unique hV hE m e' ⟨t, d, o, g, q', h3, h4, rfl⟩]
  refine (sub_iter (hE.limC (pos_type c)) m g q q' h1 h3).trans ?_
  have key (s) (hs : vl hE m d o q s = F s ∧ vl hE m d o q' s = F' s) :
      nam (lift c (low (place c) V)) (place d) (place o) (place ((innerShort (hE.limC (pos_type c)) m).nm q s)) ⊆
        nam (lift c (low (place c) V)) (place d) (place o) (place ((innerShort (hE.limC (pos_type c)) m).nm q' s)) ↔ F s ⊆ F' s := by
    rw [← hs.1, ← hs.2]; exact Iff.rfl
  exact ⟨fun a => AE.mono (AE.inter a (AE.inter h2 h4)) fun s hs => (key s hs.2).mp hs.1,
    fun a => AE.mono (AE.inter a (AE.inter h2 h4)) fun s hs => (key s hs.2).mpr hs.1⟩

include hV in
/-- The function to ordinals of an element of the iterate of the ordinals. -/
theorem ord_name (q : (innerShort (hE.limC (pos_type c)) m).Iter I) :
    (fun s => (place ((innerShort (hE.limC (pos_type c)) m).nm q s)).toZFSet) ∈ SName c V I := by
  obtain ⟨n, f, a, hf, e⟩ := (innerShort (hE.limC (pos_type c)) m).nm_mem q
  exact ⟨n, _, a, sfun_ord hV hE hf, by rw [e]⟩

include hV in
/-- **The set of a function to ordinals is the place of its class.** -/
theorem den_ord (q : (innerShort (hE.limC (pos_type c)) m).Iter I) {y : ZFSet.{u}}
    (e : Den hE m (fun s => (place ((innerShort (hE.limC (pos_type c)) m).nm q s)).toZFSet) y) : y = (place q).toZFSet := by
  induction q using WellFoundedLT.induction generalizing y with
  | ind q ih =>
    ext z
    rw [Ordinal.mem_toZFSet_iff]
    constructor
    · intro hz
      have hy := (den_onto hV hE m y).mp ⟨_, ord_name hV hE m q, e⟩
      obtain ⟨G, hG, eG⟩ := (den_onto hV hE m z).mpr (lev_transitive (V := cls (stN (hE.limC (pos_type c)) m I)) _ _ hy _ hz)
      have k := (den_bin hV hE m 0 hG (ord_name hV hE m q) eG e).mp hz
      obtain ⟨n, f, a, hf, rfl⟩ := id hG
      obtain ⟨x, hx, kx⟩ := num_ord hV hE hf
      have mem : (fun s => x (s ∘ a)) ∈ (innerShort (hE.limC (pos_type c)) m).names I := ⟨n, x, a, hx, rfl⟩
      have key := AE.inter k ((innerShort (hE.limC (pos_type c)) m).nm_el mem)
      have val (s) (h1 : f (s ∘ a) ∈ (place ((innerShort (hE.limC (pos_type c)) m).nm q s)).toZFSet)
          (h2 : (innerShort (hE.limC (pos_type c)) m).nm ((innerShort (hE.limC (pos_type c)) m).el _ mem) s = x (s ∘ a)) :
          f (s ∘ a) = (place ((innerShort (hE.limC (pos_type c)) m).nm ((innerShort (hE.limC (pos_type c)) m).el _ mem) s)).toZFSet := by
        obtain ⟨b, -, hb⟩ := Ordinal.mem_toZFSet_iff.mp h1
        rw [h2]; exact kx _ (hb ▸ ZFSet.isOrdinal_toZFSet b)
      have lt : (innerShort (hE.limC (pos_type c)) m).el _ mem < q :=
        ((innerShort (hE.limC (pos_type c)) m).lt_iff _ _).mpr (AE.mono key fun s hs => by
          have h1 : f (s ∘ a) ∈ (place ((innerShort (hE.limC (pos_type c)) m).nm q s)).toZFSet := hs.1
          have := val s h1 hs.2
          rw [this] at h1
          exact place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp h1))
      obtain ⟨y', hy'⟩ := exists_den hV hE m (ord_name hV hE m ((innerShort (hE.limC (pos_type c)) m).el _ mem))
      refine ⟨_, place_lt.mpr lt, ?_⟩
      rw [← ih _ lt hy']
      exact ((den_bin hV hE m 2 hG (ord_name hV hE m _) eG hy').mpr (AE.mono key fun s hs => val s hs.1 hs.2)).symm
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨p, rfl⟩ := place_onto (hb.trans (typein_lt_type _ _))
      have l := place_lt.mp hb
      obtain ⟨y', hy'⟩ := exists_den hV hE m (ord_name hV hE m p)
      rw [← ih p l hy']
      exact (den_bin hV hE m 0 (ord_name hV hE m p) (ord_name hV hE m q) hy' e).mpr
        (AE.mono (((innerShort (hE.limC (pos_type c)) m).lt_iff _ _).mp l) fun s hs => Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hs))

include hV in
/-- **The predicate V becomes `stV`.** -/
theorem den_pred {F : (I → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V I) {y : ZFSet.{u}} (e : Den hE m F y) :
    y ∈ stV (hE.limC (pos_type c)) m I ↔ (inner (hE.limC (pos_type c)) m).ae {s | F s ∈ V} := by
  let K := jc (hE.limC (pos_type c)) m I c
  obtain ⟨k, hk⟩ := exists_den hV hE m (ord_name hV hE m K)
  have ek : k = (js (hE.limC (pos_type c)) m I c).toZFSet := den_ord hV hE m K hk
  subst ek
  change y ⊆ _ ∧ _ ↔ _
  rw [den_sub hV hE m hF (ord_name hV hE m K) e hk, den_big hV hE m e]
  have key (s) (hs : (innerShort (hE.limC (pos_type c)) m).nm K s = c) :
      F s ∈ V ↔ F s ⊆ (place ((innerShort (hE.limC (pos_type c)) m).nm K s)).toZFSet ∧ F s ∈ cls (low (place c) V) := by
    rw [hs]; exact cls_low hV
  have kn := jc_nm (hE.limC (pos_type c)) m I c
  exact ⟨fun ⟨a, b⟩ => AE.mono (AE.inter (AE.inter a b) kn) fun s hs => (key s hs.2).mpr hs.1,
    fun a => ⟨AE.mono (AE.inter a kn) fun s hs => ((key s hs.2).mp hs.1).1, AE.mono (AE.inter a kn) fun s hs => ((key s hs.2).mp hs.1).2⟩⟩

end Den

/-! ### The isomorphism -/

section Iterate
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

/-- The iterate of the ordinals below δ along I. -/
abbrev OI : Type u := (innerShort (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).Iter I

/-- The image of κ in it. -/
noncomputable abbrev cI : OI hE H I := jc (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 I c

variable [WellFoundedLT (OI hE H I)]

/-- The image of V. -/
abbrev VI : Set ZFSet.{u} := stV (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 I

/-- **The length δ' of the iterate is ample.** -/
theorem ampI : Ample (typeLT (OI hE H I)) := iter_ample hE ((normalAt_iff hE).mp H).2

/-- **The iterate is a level.** -/
theorem stage_iso : ∃ i : Str.Iso (siterS hE H I) (levS (OI hE H I) (VI hE H I)),
    ∀ F : SName c V I, Den hE ((normalAt_iff hE).mp H).2 (I := I) F.1 (i.e (SIter.cl hE H F)).1 := by
  have hV := ((normalAt_iff hE).mp H).1
  let m := ((normalAt_iff hE).mp H).2
  let hδ := hE.limC (pos_type c)
  choose y hy using fun F : SName c V I => exists_den hV hE m (I := I) F.2
  have eqv (F F' : SName c V I) : (sset hE H I).r F F' ↔ y F = y F' := (den_bin hV hE m 2 F.2 F'.2 (hy F) (hy F')).symm
  let f : SIter hE H I → Lev (VI hE H I) (typeLT (OI hE H I)) := fun p =>
    Quotient.liftOn p (fun F => ⟨y F, lev_stV hδ m I _ ▸ (den_onto hV hE m _).mp ⟨F.1, F.2, hy F⟩⟩) fun F F' k => Subtype.ext ((eqv F F').mp k)
  have bij : Function.Bijective f := by
    constructor
    · intro p q
      refine Quotient.inductionOn₂ p q fun F F' k => ?_
      exact Quotient.sound ((eqv F F').mpr (congrArg Subtype.val k))
    · rintro ⟨x, hx⟩
      obtain ⟨F, hF, k⟩ := (den_onto hV hE m (I := I) x).mpr (by rwa [lev_stV])
      exact ⟨Quotient.mk _ ⟨F, hF⟩, Subtype.ext (den_unique hV hE m (hy ⟨F, hF⟩) k)⟩
  refine ⟨⟨Equiv.ofBijective f bij, fun p q => ?_, fun p => ?_⟩, fun F => hy F⟩
  · refine Quotient.inductionOn₂ p q fun F F' => ?_
    exact (den_bin hV hE m 0 F.2 F'.2 (hy F) (hy F')).symm
  · refine Quotient.inductionOn p fun F => ?_
    exact (den_pred hV hE m F.2 (hy F)).symm

/-- **The isomorphism of the iterate with its level.** -/
noncomputable def col : Str.Iso (siterS hE H I) (levS (OI hE H I) (VI hE H I)) := (stage_iso hE H I).choose

/-- The class of a function to ordinals goes to an ordinal, the place of the class. -/
theorem col_ord (q : OI hE H I) : ((col hE H I).e (SIter.cl hE H ⟨_, ord_name ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 q⟩)).1 = (place q).toZFSet :=
  den_ord ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 q ((stage_iso hE H I).choose_spec ⟨_, ord_name ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 q⟩)

/-- The class of the constant a goes to the place of a in the iterate. -/
theorem col_cst (a : A) : ((col hE H I).e (SIter.cst hE H I ⟨(place a).toZFSet, (ord_mem _ _).mpr (typein_lt_type _ a)⟩)).1 =
    (place (jc (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 I a)).toZFSet := by
  rw [← col_ord]
  refine congrArg (fun p => ((col hE H I).e p).1) ((cl_eq hE H).mpr (AE.mono (jc_nm (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 I a) fun s hs => ?_))
  have hs : (innerShort (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).nm (jc (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 I a) s = a := hs
  change (place a).toZFSet = (place ((innerShort (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).nm (jc (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 I a) s)).toZFSet
  rw [hs]

/-- **κ goes to κ'.** -/
theorem col_kap : (col hE H I).e (SIter.kap hE H I) = kapL (cI hE H I) (VI hE H I) (ampI hE H I) := Subtype.ext (col_cst hE H I c)

end Iterate
end Stg
end LogicUnity.CrossRepo.MainCoitPart
