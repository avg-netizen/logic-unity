import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitFun
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitKap
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitClub

/-!
# The iterate of the whole structure (L_δ[V], ∈, V)

V is a normal measure on κ for the sets and functions in L_δ[V] (`NormalAt`), δ is ample.

`SName c V I`: the functions (I → κ) → L_δ[V] that depend on finitely many coordinates through a function in L_δ[V].
`SIter`: these functions up to equality almost everywhere, with membership and the predicate almost everywhere. `srel_tame`: the sets on
which membership, equality or the predicate holds are pull-backs of sets of L_δ[V], so each of them or its complement is large.

`Den F y`: y is the set of the function F in the levels over the club filter. `den_unique`, `exists_den`, `den_bin`, `den_big`,
`den_onto`. `set_iterate`: **the iterate of (L_δ[V], ∈, V) along θ is isomorphic to (L_E[C_θ], ∈, C_θ)**, where E is the length of the
iterate of the ordinals and C_θ the family of the subsets of θ that contain a club. `set_initial`: comparison of two such structures.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- For subsets of κ the two ways to write the predicate agree. -/
theorem cls_low {κ : Ordinal.{u}} {V : Set ZFSet.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) {x : ZFSet.{u}} :
    x ∈ V ↔ x ⊆ κ.toZFSet ∧ x ∈ cls (low κ V) := by
  have key (s : x ⊆ κ.toZFSet) : os κ {a : Ordinal.{u} | a.toZFSet ∈ x} = x :=
    os_part (fun w hw => (Ordinal.mem_toZFSet_iff.mp (s hw)).imp fun _ h => h.2) fun w => ⟨fun h => ⟨h, s h⟩, fun h => h.1⟩
  constructor
  · intro h
    have s := hV x h
    exact ⟨s, by change os κ _ ∈ V; rwa [key s], fun w hw => (Ordinal.mem_toZFSet_iff.mp (s hw)).imp fun _ h => h.2⟩
  · rintro ⟨s, k, -⟩
    change os κ _ ∈ V at k
    rwa [key s] at k

theorem low_clubs (θ : Cardinal.{u}) : low θ.ord (clubZ θ) = clubs θ := by
  obtain ⟨c, hc⟩ := place_onto (A := (Order.succ θ.ord).ToType) (o := θ.ord) (by rw [Ordinal.type_toType]; exact Order.lt_succ _)
  rw [← hc]; exact low_clubZ hc

theorem lev_clubs (θ : Cardinal.{u}) (a : Ordinal.{u}) : Lev (cls (clubs θ)) a = Lev (clubZ θ) a := by
  rw [← low_clubs, lev_low fun y h => h.1]

theorem clubZ_iff {θ : Cardinal.{u}} {x : ZFSet.{u}} : x ∈ clubZ θ ↔ x ⊆ θ.ord.toZFSet ∧ x ∈ cls (clubs θ) := by
  rw [cls_low (κ := θ.ord) (V := clubZ θ) fun y h => h.1, low_clubs]

section Names
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

variable (V c) in
/-- **The functions of the iterate**: functions of finitely many coordinates that are elements of L_δ[V]. -/
def SName (I : Type u) : Set ((I → Iio c) → ZFSet.{u}) :=
  {F | ∃ (n : ℕ) (f : (Fin n → Iio c) → ZFSet.{u}) (a : Fin n → I), SFun V f ∧ F = fun s => f (s ∘ a)}

variable (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A)) (m : IsMeasure c (low (place c) V))

include hV hE in
/-- For a good triple: the function from names to sets, in terms of V. -/
theorem Rdy.graph {t d o : A} (g : Rdy c (low (place c) V) t d o) : ∃ G ∈ Lev V (typeLT A), ∀ z, z ∈ G ↔
    ∃ a < place d, z = ZFSet.pair a.toZFSet (nam (lift c (low (place c) V)) (place d) (place o) a) := by
  obtain ⟨G, hG, k⟩ := nam_graph hE g.1 (typein_lt_type _ t) (place_lt.mpr g.2.1) g.2.2
  exact ⟨G, by rwa [lev_lift_low hV] at hG, k⟩

include hV in
theorem Rdy.lev {t d o : A} (g : Rdy c (low (place c) V) t d o) {y : ZFSet.{u}} : y ∈ Lev V (place d) ↔
    ∃ a < place d, nam (lift c (low (place c) V)) (place d) (place o) a = y := by
  rw [← lev_lift_low hV]
  exact ⟨fun h => g.2.2.onto h, fun ⟨a, ha, e⟩ => e ▸ g.2.2.into ha⟩

include hV hE in
/-- All values are in one level below δ. -/
theorem SFun.bounded {n : ℕ} {f : (Fin n → Iio c) → ZFSet.{u}} (h : SFun V f) : ∃ a : A, ∀ s, f s ∈ Lev V (place a) := by
  obtain ⟨y, hy, k⟩ := h
  obtain ⟨b, hb, -, -, m⟩ := lev_below (V := V) hE (k := 1) (fun _ => y) (fun _ => hy) c
  obtain ⟨a, rfl⟩ := place_onto hb
  have t := lev_transitive (V := V) (place a)
  exact ⟨a, fun s => right_mem t (t _ (m 0) _ ((k _).mpr ⟨s, rfl⟩))⟩

include hV hE m in
/-- More coordinates. -/
theorem SFun.reindex {n k : ℕ} {f : (Fin n → Iio c) → ZFSet.{u}} (h : SFun V f) (ρ : Fin n → Fin k) :
    SFun V fun s : Fin k → Iio c => f (s ∘ ρ) := by
  obtain ⟨a, ha⟩ := h.bounded hV hE
  obtain ⟨t, d, o, had, g⟩ := exists_rdy (c := c) (U := low (place c) V) hE a
  obtain ⟨G, hG, kG⟩ := g.graph hV hE
  obtain ⟨q, hq, kq⟩ := num_of_sfun hV hE hG kG (typein_lt_type _ d) h
  have kq (s) := kq s ((g.lev hV).mp (lev_mono (place_lt.mpr had).le (ha s)))
  have hq' : NumF c (low (place c) V) fun s : Fin k → Iio c => q (s ∘ ρ) :=
    (innerShort (hE.limC (pos_type c)) m).comp hq fun i => (inner (hE.limC (pos_type c)) m).coord (ρ i)
  obtain ⟨f', hf', k'⟩ := sfun_of_num hV hE hG kG hq'
  convert hf' using 1
  funext s
  rw [k' s (kq _).1, (kq _).2]

include hV hE m in
/-- Finitely many functions have a common tuple of coordinates. -/
theorem sname_common {I : Type u} {k : ℕ} (F : Fin k → (I → Iio c) → ZFSet.{u}) (h : ∀ i, F i ∈ SName c V I) :
    ∃ (n : ℕ) (a : Fin n → I) (f : Fin k → (Fin n → Iio c) → ZFSet.{u}), (∀ i, SFun V (f i)) ∧ ∀ i, F i = fun s => f i (s ∘ a) := by
  choose n f a hf e using h
  obtain ⟨N, ⟨E⟩⟩ : ∃ N, Nonempty ((Σ k, Fin (n k)) ≃ Fin N) := ⟨_, ⟨finSigmaFinEquiv⟩⟩
  refine ⟨N, fun j => a (E.symm j).1 (E.symm j).2, fun k t => f k (t ∘ fun l => E ⟨k, l⟩), fun k => (hf k).reindex hV hE m _, fun k => ?_⟩
  rw [e k]
  funext s
  refine congrArg _ (funext fun l => ?_)
  change s (a k l) = s (a (E.symm (E ⟨k, l⟩)).1 (E.symm (E ⟨k, l⟩)).2)
  rw [Equiv.symm_apply_apply]

include hV in
/-- **The sets on which a relation holds are sets of L_δ[V]**, pulled back along finitely many coordinates; so each of them or its
complement is large. -/
theorem srel_tame {I : Type u} [LinearOrder I] {k : ℕ} (F : Fin k → (I → Iio c) → ZFSet.{u}) (h : ∀ i, F i ∈ SName c V I)
    {Q : (Fin k → ZFSet.{u}) → Prop} (hQ : ∀ b, Dl V (Lev V b) k fun v => Q fun i => (v i).1) :
    (inner (hE.limC (pos_type c)) m).Tame {s | Q fun i => F i s} := by
  obtain ⟨n, a, f, hf, e⟩ := sname_common hV hE m F h
  have := sfun_rel hV hE hf hQ
  refine ⟨n, _, a, this, ?_⟩
  ext s
  simp only [e]
  exact Iff.rfl

end Names

/-! ### The sets of the functions -/

section Den
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A)) (m : IsMeasure c (low (place c) V))
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (small : (inner (hE.limC (pos_type c)) m).size < θ)
  [WellFoundedLT ((innerShort (hE.limC (pos_type c)) m).Iter (Stage θ))]

/-- The values of q as sets. -/
noncomputable def vl (d o : A) (q : (innerShort (hE.limC (pos_type c)) m).Iter (Stage θ)) (s : Stage θ → Iio c) : ZFSet.{u} :=
  nam (lift c (low (place c) V)) (place d) (place o) (place ((innerShort (hE.limC (pos_type c)) m).nm q s))

/-- The set of q in the iterate. -/
noncomputable def vs (d o : A) (q : (innerShort (hE.limC (pos_type c)) m).Iter (Stage θ)) : ZFSet.{u} :=
  nam (clubs θ) (js (hE.limC (pos_type c)) m θ d) (js (hE.limC (pos_type c)) m θ o) (place q)

/-- **y is the set of the function F.** -/
def Den (F : (Stage θ → Iio c) → ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∃ t d o, Rdy c (low (place c) V) t d o ∧ ∃ q, q < jc (hE.limC (pos_type c)) m (Stage θ) d ∧
    (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = F s} ∧ y = vs hE m d o q

theorem ae_lt {d : A} {q : (innerShort (hE.limC (pos_type c)) m).Iter (Stage θ)} (hq : q < jc (hE.limC (pos_type c)) m (Stage θ) d) :
    (inner (hE.limC (pos_type c)) m).ae {s | (innerShort (hE.limC (pos_type c)) m).nm q s < d} :=
  AE.mono (AE.inter (((innerShort (hE.limC (pos_type c)) m).lt_iff _ _).mp hq) (jc_nm (hE.limC (pos_type c)) m _ d)) fun s hs => by
    have h1 : (innerShort (hE.limC (pos_type c)) m).nm q s < (innerShort (hE.limC (pos_type c)) m).nm (jc (hE.limC (pos_type c)) m (Stage θ) d) s := hs.1
    have h2 : (innerShort (hE.limC (pos_type c)) m).nm (jc (hE.limC (pos_type c)) m (Stage θ) d) s = d := hs.2
    rwa [h2] at h1

include hV in
/-- Elements of the iterate below d have functions. -/
theorem exists_name {t d o : A} (g : Rdy c (low (place c) V) t d o) {q : (innerShort (hE.limC (pos_type c)) m).Iter (Stage θ)}
    (hq : q < jc (hE.limC (pos_type c)) m (Stage θ) d) :
    ∃ F ∈ SName c V (Stage θ), (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = F s} := by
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
theorem exists_elt {t d o : A} (g : Rdy c (low (place c) V) t d o) {F : (Stage θ → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V (Stage θ))
    (b : (inner (hE.limC (pos_type c)) m).ae {s | F s ∈ Lev V (place d)}) :
    ∃ q, q < jc (hE.limC (pos_type c)) m (Stage θ) d ∧ (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = F s} := by
  obtain ⟨G, hG, kG⟩ := g.graph hV hE
  obtain ⟨n, f, a, hf, rfl⟩ := hF
  obtain ⟨x, hx, k⟩ := num_of_sfun hV hE hG kG (typein_lt_type _ d) hf
  have mem : (fun s => x (s ∘ a)) ∈ (innerShort (hE.limC (pos_type c)) m).names (Stage θ) := ⟨n, x, a, hx, rfl⟩
  have key := AE.inter ((innerShort (hE.limC (pos_type c)) m).nm_el mem) b
  refine ⟨(innerShort (hE.limC (pos_type c)) m).el _ mem, ?_, ?_⟩
  · refine ((innerShort (hE.limC (pos_type c)) m).lt_iff _ _).mpr (AE.mono (AE.inter key (jc_nm (hE.limC (pos_type c)) m _ d)) fun s hs => ?_)
    have h1 : (innerShort (hE.limC (pos_type c)) m).nm ((innerShort (hE.limC (pos_type c)) m).el _ mem) s = x (s ∘ a) := hs.1.1
    have h2 : (innerShort (hE.limC (pos_type c)) m).nm (jc (hE.limC (pos_type c)) m (Stage θ) d) s = d := hs.2
    change (innerShort (hE.limC (pos_type c)) m).nm _ s < (innerShort (hE.limC (pos_type c)) m).nm _ s
    rw [h1, h2]
    exact place_lt.mp (k _ ((g.lev hV).mp hs.1.2)).1
  · refine AE.mono key fun s hs => ?_
    have h1 : (innerShort (hE.limC (pos_type c)) m).nm ((innerShort (hE.limC (pos_type c)) m).el _ mem) s = x (s ∘ a) := hs.1
    change nam _ _ _ (place ((innerShort (hE.limC (pos_type c)) m).nm _ s)) = _
    rw [h1]
    exact (k _ ((g.lev hV).mp hs.2)).2

include hV r h small in
/-- An element of the set of q, also as an element of the set of q', if q and q' have the same values. -/
theorem den_step {t d o t' d' o' : A} (g : Rdy c (low (place c) V) t d o) (g' : Rdy c (low (place c) V) t' d' o')
    {q q' : (innerShort (hE.limC (pos_type c)) m).Iter (Stage θ)} (hq : q < jc (hE.limC (pos_type c)) m (Stage θ) d)
    (hq' : q' < jc (hE.limC (pos_type c)) m (Stage θ) d')
    (e : (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = vl hE m d' o' q' s}) {z : ZFSet.{u}} (hz : z ∈ vs hE m d o q) :
    ∃ F, Den hE m (θ := θ) F z ∧ ∃ z' ∈ vs hE m d' o' q', Den hE m (θ := θ) F z' := by
  obtain ⟨x, h1, -, -, rfl⟩ := mem_nam.mp hz
  obtain ⟨p, rfl⟩ := place_onto (h1.trans (typein_lt_type _ _))
  have hp : p < jc (hE.limC (pos_type c)) m (Stage θ) d := place_lt.mp h1
  have k := (bin_iter (hE.limC (pos_type c)) m r h small g 0 p q hp hq).mp hz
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
  refine (bin_iter (hE.limC (pos_type c)) m r h small g' 0 p' q' hp' hq').mpr (AE.mono (AE.inter (AE.inter k eF) (AE.inter e e')) fun s hs => ?_)
  have a1 : vl hE m d o p s ∈ vl hE m d o q s := hs.1.1
  have a2 : vl hE m d o p s = F s := hs.1.2
  have a3 : vl hE m d o q s = vl hE m d' o' q' s := hs.2.1
  have a4 : vl hE m d' o' p' s = F s := hs.2.2
  change vl hE m d' o' p' s ∈ vl hE m d' o' q' s
  rw [a4, ← a2, ← a3]; exact a1

include hV r h small in
/-- **The set of a function is unique.** -/
theorem den_unique {y y' : ZFSet.{u}} {F : (Stage θ → Iio c) → ZFSet.{u}} (k : Den hE m F y) (k' : Den hE m F y') : y = y' := by
  induction y using ZFSet.inductionOn generalizing y' F with
  | _ y ih =>
    obtain ⟨t, d, o, g, q, hq, e, rfl⟩ := k
    obtain ⟨t', d', o', g', q', hq', e', rfl⟩ := k'
    have ee : (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = vl hE m d' o' q' s} :=
      AE.mono (AE.inter e e') fun s hs => (show vl hE m d o q s = F s from hs.1).trans (show vl hE m d' o' q' s = F s from hs.2).symm
    ext z
    constructor
    · intro hz
      obtain ⟨F', k1, z', hz', k2⟩ := den_step hV hE m r h small g g' hq hq' ee hz
      rw [ih z hz k1 k2]; exact hz'
    · intro hz
      obtain ⟨F', k1, z', hz', k2⟩ := den_step hV hE m r h small g' g hq' hq
        (AE.mono ee fun s hs => (show vl hE m d o q s = vl hE m d' o' q' s from hs).symm) hz
      rw [← ih z' hz' k2 k1]; exact hz'

include hV in
/-- Two functions have elements of the iterate for the same triple. -/
theorem exists_den₂ {F F' : (Stage θ → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V (Stage θ)) (hF' : F' ∈ SName c V (Stage θ)) :
    ∃ t d o, Rdy c (low (place c) V) t d o ∧ ∃ q q', (q < jc (hE.limC (pos_type c)) m (Stage θ) d ∧
      (inner (hE.limC (pos_type c)) m).ae {s | vl hE m d o q s = F s}) ∧ q' < jc (hE.limC (pos_type c)) m (Stage θ) d ∧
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
theorem exists_den {F : (Stage θ → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V (Stage θ)) : ∃ y, Den hE m F y := by
  obtain ⟨t, d, o, g, q, -, k, -⟩ := exists_den₂ hV hE m hF hF
  exact ⟨_, t, d, o, g, q, k.1, k.2, rfl⟩

/-- Membership or equality, of any two sets. -/
def Bn : Fin 3 → ZFSet.{u} → ZFSet.{u} → Prop
  | 0, x, y => x ∈ y
  | 1, x, y => y ∈ x
  | 2, x, y => x = y

include hV r h small in
/-- **Membership and equality of the sets are membership and equality almost everywhere.** -/
theorem den_bin (k : Fin 3) {F F' : (Stage θ → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V (Stage θ)) (hF' : F' ∈ SName c V (Stage θ))
    {y y' : ZFSet.{u}} (e : Den hE m F y) (e' : Den hE m F' y') :
    Bn k y y' ↔ (inner (hE.limC (pos_type c)) m).ae {s | Bn k (F s) (F' s)} := by
  obtain ⟨t, d, o, g, q, q', ⟨h1, h2⟩, h3, h4⟩ := exists_den₂ hV hE m hF hF'
  rw [den_unique hV hE m r h small e ⟨t, d, o, g, q, h1, h2, rfl⟩, den_unique hV hE m r h small e' ⟨t, d, o, g, q', h3, h4, rfl⟩]
  have b (N : Set (Set Ordinal.{u})) (D eo x y) : Bin N D eo k x y ↔ Bn k (nam N D eo x) (nam N D eo y) := by
    match k with | 0 => rfl | 1 => rfl | 2 => rfl
  refine (b _ _ _ _ _).symm.trans ((bin_iter (hE.limC (pos_type c)) m r h small g k q q' h1 h3).trans ?_)
  have key (s) (hs : vl hE m d o q s = F s ∧ vl hE m d o q' s = F' s) :
      Bin (lift c (low (place c) V)) (place d) (place o) k (place ((innerShort (hE.limC (pos_type c)) m).nm q s))
        (place ((innerShort (hE.limC (pos_type c)) m).nm q' s)) ↔ Bn k (F s) (F' s) := by
    rw [b, ← hs.1, ← hs.2]; exact Iff.rfl
  exact ⟨fun a => AE.mono (AE.inter a (AE.inter h2 h4)) fun s hs => (key s hs.2).mp hs.1,
    fun a => AE.mono (AE.inter a (AE.inter h2 h4)) fun s hs => (key s hs.2).mpr hs.1⟩

include hV r h small in
/-- **The predicate.** -/
theorem den_big {F : (Stage θ → Iio c) → ZFSet.{u}} {y : ZFSet.{u}} (e : Den hE m F y) :
    y ∈ cls (clubs θ) ↔ (inner (hE.limC (pos_type c)) m).ae {s | F s ∈ cls (low (place c) V)} := by
  obtain ⟨t, d, o, g, q, h1, h2, rfl⟩ := e
  refine (big_iter (hE.limC (pos_type c)) m r h small g q h1).trans ?_
  rw [lift_low]
  have key (s) (hs : vl hE m d o q s = F s) : nam (low (place c) V) (place d) (place o)
      (place ((innerShort (hE.limC (pos_type c)) m).nm q s)) ∈ cls (low (place c) V) ↔ F s ∈ cls (low (place c) V) := by
    rw [← hs, vl, lift_low]
  exact ⟨fun a => AE.mono (AE.inter a h2) fun s hs => (key s hs.2).mp hs.1,
    fun a => AE.mono (AE.inter a h2) fun s hs => (key s hs.2).mpr hs.1⟩

include hV r h small in
/-- **The sets of the functions are the elements of L_E[C_θ].** -/
theorem den_onto (y : ZFSet.{u}) : (∃ F ∈ SName c V (Stage θ), Den hE m F y) ↔
    y ∈ Lev (cls (clubs θ)) (typeLT ((innerShort (hE.limC (pos_type c)) m).Iter (Stage θ))) := by
  constructor
  · rintro ⟨F, -, t, d, o, g, q, h1, h2, rfl⟩
    exact lev_mono (typein_lt_type _ _).le ((g.star (hE.limC (pos_type c)) m r h small).into (place_lt.mpr h1))
  · intro hy
    rw [Rel.lev_limit (Closed.limit (iter_limC (hE.limC (pos_type c)) m r h small).1)] at hy
    simp only [mem_iUnion, mem_Iio, exists_prop] at hy
    obtain ⟨b, hb, hy⟩ := hy
    obtain ⟨p, rfl⟩ := place_onto hb
    obtain ⟨a, ha, -⟩ := exists_jc (hE.limC (pos_type c)) m _ p
    obtain ⟨t, d, o, l, g⟩ := exists_rdy (c := c) (U := low (place c) V) hE a
    have pd := ha.trans (jc_lt (hE.limC (pos_type c)) m _ l)
    obtain ⟨x, hx, rfl⟩ := (g.star (hE.limC (pos_type c)) m r h small).onto (lev_mono (place_lt.mpr pd).le hy)
    obtain ⟨q, rfl⟩ := place_onto (hx.trans (typein_lt_type _ _))
    obtain ⟨F, hF, e⟩ := exists_name hV hE m g (place_lt.mp hx)
    exact ⟨F, hF, t, d, o, g, q, place_lt.mp hx, e, rfl⟩

include hV r h small in
theorem den_sub {F F' : (Stage θ → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V (Stage θ)) (hF' : F' ∈ SName c V (Stage θ))
    {y y' : ZFSet.{u}} (e : Den hE m F y) (e' : Den hE m F' y') :
    y ⊆ y' ↔ (inner (hE.limC (pos_type c)) m).ae {s | F s ⊆ F' s} := by
  obtain ⟨t, d, o, g, q, q', ⟨h1, h2⟩, h3, h4⟩ := exists_den₂ hV hE m hF hF'
  rw [den_unique hV hE m r h small e ⟨t, d, o, g, q, h1, h2, rfl⟩, den_unique hV hE m r h small e' ⟨t, d, o, g, q', h3, h4, rfl⟩]
  refine (sub_iter (hE.limC (pos_type c)) m r h small g q q' h1 h3).trans ?_
  have key (s) (hs : vl hE m d o q s = F s ∧ vl hE m d o q' s = F' s) :
      nam (lift c (low (place c) V)) (place d) (place o) (place ((innerShort (hE.limC (pos_type c)) m).nm q s)) ⊆
        nam (lift c (low (place c) V)) (place d) (place o) (place ((innerShort (hE.limC (pos_type c)) m).nm q' s)) ↔ F s ⊆ F' s := by
    rw [← hs.1, ← hs.2]; exact Iff.rfl
  exact ⟨fun a => AE.mono (AE.inter a (AE.inter h2 h4)) fun s hs => (key s hs.2).mp hs.1,
    fun a => AE.mono (AE.inter a (AE.inter h2 h4)) fun s hs => (key s hs.2).mpr hs.1⟩

include hV in
/-- The function to ordinals of an element of the iterate of the ordinals. -/
theorem ord_name (q : (innerShort (hE.limC (pos_type c)) m).Iter (Stage θ)) :
    (fun s => (place ((innerShort (hE.limC (pos_type c)) m).nm q s)).toZFSet) ∈ SName c V (Stage θ) := by
  obtain ⟨n, f, a, hf, e⟩ := (innerShort (hE.limC (pos_type c)) m).nm_mem q
  exact ⟨n, _, a, sfun_ord hV hE hf, by rw [e]⟩

include hV r h small in
/-- **The set of a function to ordinals is the place of its class.** -/
theorem den_ord (q : (innerShort (hE.limC (pos_type c)) m).Iter (Stage θ)) {y : ZFSet.{u}}
    (e : Den hE m (fun s => (place ((innerShort (hE.limC (pos_type c)) m).nm q s)).toZFSet) y) : y = (place q).toZFSet := by
  induction q using WellFoundedLT.induction generalizing y with
  | ind q ih =>
    ext z
    rw [Ordinal.mem_toZFSet_iff]
    constructor
    · intro hz
      have hy := (den_onto hV hE m r h small y).mp ⟨_, ord_name hV hE m q, e⟩
      obtain ⟨G, hG, eG⟩ := (den_onto hV hE m r h small z).mpr (lev_transitive (V := cls (clubs θ)) _ _ hy _ hz)
      have k := (den_bin hV hE m r h small 0 hG (ord_name hV hE m q) eG e).mp hz
      obtain ⟨n, f, a, hf, rfl⟩ := id hG
      obtain ⟨x, hx, kx⟩ := num_ord hV hE hf
      have mem : (fun s => x (s ∘ a)) ∈ (innerShort (hE.limC (pos_type c)) m).names (Stage θ) := ⟨n, x, a, hx, rfl⟩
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
      exact ((den_bin hV hE m r h small 2 hG (ord_name hV hE m _) eG hy').mpr (AE.mono key fun s hs => val s hs.1 hs.2)).symm
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨p, rfl⟩ := place_onto (hb.trans (typein_lt_type _ _))
      have l := place_lt.mp hb
      obtain ⟨y', hy'⟩ := exists_den hV hE m (ord_name hV hE m p)
      rw [← ih p l hy']
      exact (den_bin hV hE m r h small 0 (ord_name hV hE m p) (ord_name hV hE m q) hy' e).mpr
        (AE.mono (((innerShort (hE.limC (pos_type c)) m).lt_iff _ _).mp l) fun s hs => Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hs))

include hV r h small in
/-- **The predicate V becomes the club filter on θ**, as a family of subsets of θ. -/
theorem den_pred {F : (Stage θ → Iio c) → ZFSet.{u}} (hF : F ∈ SName c V (Stage θ)) {y : ZFSet.{u}} (e : Den hE m F y) :
    y ∈ clubZ θ ↔ (inner (hE.limC (pos_type c)) m).ae {s | F s ∈ V} := by
  let K := jc (hE.limC (pos_type c)) m (Stage θ) c
  obtain ⟨k, hk⟩ := exists_den hV hE m (ord_name hV hE m K)
  have ek : k = θ.ord.toZFSet := by rw [den_ord hV hE m r h small K hk, jc_kappa (hE.limC (pos_type c)) m h small]
  subst ek
  rw [clubZ_iff, den_sub hV hE m r h small hF (ord_name hV hE m K) e hk, den_big hV hE m r h small e]
  have key (s) (hs : (innerShort (hE.limC (pos_type c)) m).nm K s = c) :
      F s ∈ V ↔ F s ⊆ (place ((innerShort (hE.limC (pos_type c)) m).nm K s)).toZFSet ∧ F s ∈ cls (low (place c) V) := by
    rw [hs]; exact cls_low hV
  have kn := jc_nm (hE.limC (pos_type c)) m (Stage θ) c
  exact ⟨fun ⟨a, b⟩ => AE.mono (AE.inter (AE.inter a b) kn) fun s hs => (key s hs.2).mpr hs.1,
    fun a => ⟨AE.mono (AE.inter a kn) fun s hs => ((key s hs.2).mp hs.1).1, AE.mono (AE.inter a kn) fun s hs => ((key s hs.2).mp hs.1).2⟩⟩

end Den

/-! ### The structure -/

section Iterate
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

/-- The product measure, from `NormalAt` alone. -/
def Lg (T : Set (I → Iio c)) : Prop := (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae T

/-- Equality almost everywhere. -/
def sset : Setoid (SName c V I) where
  r F F' := Lg hE H I {s | F.1 s = F'.1 s}
  iseqv := ⟨fun F => ae_of_forall _ fun s => rfl, fun k => AE.mono k fun s hs => (show _ = _ from hs).symm,
    fun k k' => AE.mono (AE.inter k k') fun s hs => (show _ = _ from hs.1).trans (show _ = _ from hs.2)⟩

/-- **The iterate of (L_δ[V], ∈, V) along I.** -/
def SIter : Type (u+1) := Quotient (sset hE H I)

/-- Membership. -/
def SIter.mem (p q : SIter hE H I) : Prop := Quotient.liftOn₂ p q (fun F F' => Lg hE H I {s | F.1 s ∈ F'.1 s}) fun F G F' G' e e' => by
  have key (s) (h1 : F.1 s = F'.1 s) (h2 : G.1 s = G'.1 s) : F.1 s ∈ G.1 s ↔ F'.1 s ∈ G'.1 s := by rw [h1, h2]
  exact propext ⟨fun a => AE.mono (AE.inter a (AE.inter e e')) fun s hs => (key s hs.2.1 hs.2.2).mp hs.1,
    fun a => AE.mono (AE.inter a (AE.inter e e')) fun s hs => (key s hs.2.1 hs.2.2).mpr hs.1⟩

/-- The predicate. -/
def SIter.big (p : SIter hE H I) : Prop := Quotient.liftOn p (fun F => Lg hE H I {s | F.1 s ∈ V}) fun F F' e => by
  have key (s) (h1 : F.1 s = F'.1 s) : F.1 s ∈ V ↔ F'.1 s ∈ V := by rw [h1]
  exact propext ⟨fun a => AE.mono (AE.inter a e) fun s hs => (key s hs.2).mp hs.1,
    fun a => AE.mono (AE.inter a e) fun s hs => (key s hs.2).mpr hs.1⟩

/-- Membership or equality or the predicate for the classes of two functions. -/
theorem smem_mk (F F' : SName c V I) : SIter.mem hE H I (Quotient.mk (sset hE H I) F) (Quotient.mk (sset hE H I) F') ↔
    Lg hE H I {s | F.1 s ∈ F'.1 s} := Iff.rfl

/-- The iterate of the ordinals is a part of the iterate of the sets. -/
theorem wf_ord (wf : WellFounded (SIter.mem hE H I)) :
    WellFoundedLT ((innerShort (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).Iter I) := by
  have hV := ((normalAt_iff hE).mp H).1
  let L := innerShort (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  let j : L.Iter I → SIter hE H I := fun q => Quotient.mk (sset hE H I) ⟨fun s => (place (L.nm q s)).toZFSet, by
    obtain ⟨n, f, a, hf, e⟩ := L.nm_mem q
    exact ⟨n, _, a, sfun_ord hV hE hf, by rw [e]⟩⟩
  refine ⟨Subrelation.wf (r := InvImage (SIter.mem hE H I) j) (fun {p q} l => ?_) (InvImage.wf _ wf)⟩
  exact AE.mono ((L.lt_iff p q).mp l) fun s hs => Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hs)

variable {hE H} in
/-- An isomorphism of (iterate, membership, predicate) with (L_E[C_θ], ∈, C_θ). -/
structure IsoLev (θ : Cardinal.{u}) (E : Ordinal.{u}) (e : SIter hE H I ≃ Lev (clubZ θ) E) : Prop where
  mem : ∀ p q, SIter.mem hE H I p q ↔ (e p).1 ∈ (e q).1
  big : ∀ p, SIter.big hE H I p ↔ (e p).1 ∈ clubZ θ

/-- **The iterate of (L_δ[V], ∈, V) along θ is a constructible level over the club filter on θ.** δ is ample, V is a normal measure on
κ for the sets and functions in L_δ[V], θ is regular, uncountable and larger than the number of functions κⁿ → κ, and the iterate is
well-founded. -/
theorem set_iterate {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hθ : #(Σ n : ℕ, (Fin n → Iio c) → Iio c) < θ)
    (wf : WellFounded (SIter.mem hE H (Stage θ))) :
    ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ ∃ e : SIter hE H (Stage θ) ≃ Lev (clubZ θ) E, IsoLev (Stage θ) θ E e := by
  have hV := ((normalAt_iff hE).mp H).1
  let m := ((normalAt_iff hE).mp H).2
  let hδ := hE.limC (pos_type c)
  have := wf_ord hE H (Stage θ) wf
  have small : (inner hδ m).size < θ := (inner_size_le hδ m).trans_lt hθ
  refine ⟨typeLT ((innerShort hδ m).Iter (Stage θ)), iter_ample hE m r h small, inner_long hδ m (Stage θ), ?_⟩
  choose y hy using fun F : SName c V (Stage θ) => exists_den hV hE m (θ := θ) F.2
  have eqv (F F' : SName c V (Stage θ)) : (sset hE H (Stage θ)).r F F' ↔ y F = y F' :=
    (den_bin hV hE m r h small 2 F.2 F'.2 (hy F) (hy F')).symm
  let f : SIter hE H (Stage θ) → Lev (clubZ θ) (typeLT ((innerShort hδ m).Iter (Stage θ))) := fun p =>
    Quotient.liftOn p (fun F => ⟨y F, lev_clubs θ _ ▸ (den_onto hV hE m r h small _).mp ⟨F.1, F.2, hy F⟩⟩) fun F F' k => Subtype.ext ((eqv F F').mp k)
  have bij : Function.Bijective f := by
    constructor
    · intro p q
      refine Quotient.inductionOn₂ p q fun F F' k => ?_
      exact Quotient.sound ((eqv F F').mpr (congrArg Subtype.val k))
    · rintro ⟨x, hx⟩
      obtain ⟨F, hF, k⟩ := (den_onto hV hE m r h small x).mpr (by rwa [lev_clubs])
      exact ⟨Quotient.mk _ ⟨F, hF⟩, Subtype.ext (den_unique hV hE m r h small (hy ⟨F, hF⟩) k)⟩
  refine ⟨Equiv.ofBijective f bij, fun p q => ?_, fun p => ?_⟩
  · refine Quotient.inductionOn₂ p q fun F F' => ?_
    exact (den_bin hV hE m r h small 0 F.2 F'.2 (hy F) (hy F')).symm
  · refine Quotient.inductionOn p fun F => ?_
    exact (den_pred hV hE m r h small F.2 (hy F)).symm

end Iterate

section Two
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))

/-- j is an isomorphism with an initial part: membership and the predicate are kept, and the values are closed under elements. -/
structure Part (I : Type u) [LinearOrder I] (j : SIter hE H I → SIter hE' H' I) : Prop where
  inj : Function.Injective j
  mem : ∀ p q, SIter.mem hE H I p q ↔ SIter.mem hE' H' I (j p) (j q)
  big : ∀ p, SIter.big hE H I p ↔ SIter.big hE' H' I (j p)
  initial : ∀ p q, SIter.mem hE' H' I q (j p) → ∃ p', j p' = q

theorem part_of_le {I : Type u} [LinearOrder I] {θ : Cardinal.{u}} {E E' : Ordinal.{u}} (l : E ≤ E') {e : SIter hE H I ≃ Lev (clubZ θ) E} (k : IsoLev I θ E e)
    {e' : SIter hE' H' I ≃ Lev (clubZ θ) E'} (k' : IsoLev I θ E' e') : ∃ j, Part hE H hE' H' I j := by
  let i (x : Lev (clubZ θ) E) : Lev (clubZ θ) E' := ⟨x.1, lev_mono l x.2⟩
  have hj (p) : e' (e'.symm (i (e p))) = i (e p) := e'.apply_symm_apply _
  refine ⟨fun p => e'.symm (i (e p)), fun p q a => ?_, fun p q => ?_, fun p => ?_, fun p q a => ?_⟩
  · have := e'.symm.injective a
    exact e.injective (Subtype.ext (congrArg (fun x : Lev (clubZ θ) E' => x.1) this))
  · rw [k.mem, k'.mem, hj, hj]
  · rw [k.big, k'.big, hj]
  · rw [k'.mem, hj] at a
    have : (e' q).1 ∈ Lev (clubZ θ) E := lev_transitive E _ (e p).2 _ a
    refine ⟨e.symm ⟨_, this⟩, e'.injective ?_⟩
    rw [hj, e.apply_symm_apply]

/-- **Comparison.** Two structures (L_δ[V], ∈, V) and (L_δ'[V'], ∈, V') with one normal measure each: the iterate of one of them along θ is
isomorphic with an initial part of the iterate of the other. -/
theorem set_initial {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hθ : #(Σ n : ℕ, (Fin n → Iio c) → Iio c) < θ)
    (hθ' : #(Σ n : ℕ, (Fin n → Iio c') → Iio c') < θ) (wf : WellFounded (SIter.mem hE H (Stage θ)))
    (wf' : WellFounded (SIter.mem hE' H' (Stage θ))) :
    (∃ j, Part hE H hE' H' (Stage θ) j) ∨ ∃ j, Part hE' H' hE H (Stage θ) j := by
  obtain ⟨E, -, -, e, k⟩ := set_iterate hE H r h hθ wf
  obtain ⟨E', -, -, e', k'⟩ := set_iterate hE' H' r h hθ' wf'
  rcases le_total E E' with l | l
  · exact .inl (part_of_le hE H hE' H' l k k')
  · exact .inr (part_of_le hE' H' hE H l k' k)

end Two
end LogicUnity.CrossRepo.MainCoitPart
