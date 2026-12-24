import LogicUnity.CrossRepo.RoadOneMeasureInsideTuple

/-!
# The order of the names of an iterate, inside L[V']

A name (i, f) of an element of the iterate of L_δ[V] along I: i_0 < ... < i_n in I and a function f of L_δ[V] from κ^(n+1) to κ. It is a pair (a, y) of codes.

* **`rel_iff`**: `Rel` is a bounded formula with the sets m = L_δ[V], v = V ∩ L_δ[V], the truth set and the set of the tuples as parameters. For names (i, f) and (j, g) it says that the indices of the second
  are among those of the first, and that the first element is below the second one in the iterate.
* **`good_iff`**: to be a name is such a formula too.
* **`rank_iff`**: the rank of a name in this relation is the place of its element among the ordinals of the iterate.
-/

namespace LogicUnity.CrossRepo.PlainMeas.Inside
open Cardinal Ordinal Set
open MainCoitPart MainCoitPart.Rel MainCoitPart.Cert
open MainCoitPart.Dir.Ale

set_option autoImplicit false

universe u

/-! ### The formulas -/

/-- (n, (u, (a, t))) is in the set G of the tuples. -/
def Wf (X G n q a t : ZFSet.{u}) : Prop := ∃ r ∈ X, ∃ p ∈ X, r = ZFSet.pair a t ∧ p = ZFSet.pair q r ∧ ZFSet.pair n p ∈ G
def Af (X G n q a : ZFSet.{u}) : Prop := ∃ t ∈ X, Wf X G n q a t
/-- p is a name. -/
def GF (O X G m k p : ZFSet.{u}) : Prop := ∃ a ∈ X, ∃ y ∈ m, p = ZFSet.pair a y ∧ ∃ n ∈ O, (∃ q ∈ X, Af X G n q a) ∧ (∀ z ∈ y, ∃ q ∈ X, ∃ x ∈ k, z = ZFSet.pair q x ∧ Af X G n q a) ∧
  ∀ q ∈ X, Af X G n q a → ∃ x ∈ k, ZFSet.pair q x ∈ y ∧ ∀ x' ∈ k, ZFSet.pair q x' ∈ y → x' = x
/-- The first element is below the second one, for the tuple q. -/
def Bf (O X G k n a z b y q : ZFSet.{u}) : Prop := ∃ t ∈ X, ∃ x ∈ k, Wf X G n q a t ∧ ZFSet.pair q x ∈ z ∧ ∃ n' ∈ O, ∃ q' ∈ X, ∃ t' ∈ X, Wf X G n' q' b t' ∧ (∀ e ∈ t', e ∈ t) ∧ ∃ x' ∈ k, ZFSet.pair q' x' ∈ y ∧ x ∈ x'
def RF (O X G m k T q p : ZFSet.{u}) : Prop := ∃ a ∈ X, ∃ z ∈ m, ∃ b ∈ X, ∃ y ∈ m, q = ZFSet.pair a z ∧ p = ZFSet.pair b y ∧ ∃ n ∈ O, ∃ Y ∈ m, ZFSet.pair n Y ∈ T ∧ ∀ r ∈ m, (r ∈ Y ↔ Bf O X G k n a z b y r)

theorem uf_gf : Uf.{u} 6 fun _ v => GF (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by unfold GF Af Wf; uf
theorem uf_rf : Uf.{u} 8 fun _ v => RF (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by unfold RF Bf Wf; uf

/-! ### Their meaning -/

section Link
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hL : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I] [WellFoundedLT I] {m v : ZFSet.{u}}
variable (hm : ∀ z, z ∈ m ↔ z ∈ Lev V (typeLT A)) (hv : ∀ z, z ∈ v ↔ z ∈ V ∧ z ∈ Lev V (typeLT A))
variable (V' : Set ZFSet.{u}) {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) (lc : place c ≤ l) (lI : typeLT I ≤ l)

variable (c I) in
/-- The set of the tuples. -/
noncomputable def Gs (V' : Set ZFSet.{u}) (l : Ordinal.{u}) : ZFSet.{u} := rg (fun σ p => ∃ n : ℕ, σ = n ∧ Tp c I n p) (bx V' l) ω
/-- The truth set. -/
noncomputable def Ts (m v k : ZFSet.{u}) : ZFSet.{u} := rg (fun σ p => ∃ n : ℕ, σ = n ∧ Tr m v k n p) m ω

theorem om_iff {n : ZFSet.{u}} : n ∈ (ω : Ordinal.{u}).toZFSet ↔ ∃ N : ℕ, n = (N : Ordinal.{u}).toZFSet := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨o, h, rfl⟩; obtain ⟨N, rfl⟩ := lt_omega0.mp h; exact ⟨N, rfl⟩
  · rintro ⟨N, rfl⟩; exact ⟨_, natCast_lt_omega0 N, rfl⟩

theorem nat_rg {S : ℕ → ZFSet.{u} → Prop} {B p : ZFSet.{u}} {N : ℕ} : ZFSet.pair (N : Ordinal.{u}).toZFSet p ∈ rg (fun σ p => ∃ n : ℕ, σ = n ∧ S n p) B ω ↔ p ∈ B ∧ S N p := by
  rw [pair_rg]
  exact ⟨fun ⟨_, h, n, e, k⟩ => ⟨h, Nat.cast_injective e ▸ k⟩, fun ⟨h, k⟩ => ⟨natCast_lt_omega0 N, h, N, rfl, k⟩⟩

include hl in
theorem wf_iff {N : ℕ} {q a t : ZFSet.{u}} (hq : q ∈ Lev V' l) (ha : a ∈ Lev V' l) (ht : t ∈ Lev V' l) :
    Wf (bx V' l) (Gs c I V' l) (N : Ordinal.{u}).toZFSet q a t ↔ W c I N q a t := by
  constructor
  · rintro ⟨r, -, p, -, rfl, rfl, h⟩; exact tp_iff.mp (nat_rg.mp h).2
  · intro h
    have m1 := pair_lev V' hl ha ht
    have m2 := pair_lev V' hl hq m1
    exact ⟨_, mem_bx.mpr m1, _, mem_bx.mpr m2, rfl, rfl, nat_rg.mpr ⟨mem_bx.mpr m2, tp_iff.mpr h⟩⟩

include hl lc lI in
theorem af_iff {N : ℕ} {q a : ZFSet.{u}} (hq : q ∈ Lev V' l) (ha : a ∈ Lev V' l) :
    Af (bx V' l) (Gs c I V' l) (N : Ordinal.{u}).toZFSet q a ↔ ∃ (s : Fin (N+1) → Iio c) (i : Fin (N+1) → I), StrictMono i ∧ q = otup (pl c s) ∧ a = itup i := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨s, i, h1, h2, h3, -⟩ := (wf_iff V' hl hq ha (mem_bx.mp ht)).mp h
    exact ⟨s, i, h1, h2, h3⟩
  · rintro ⟨s, i, h1, h2, h3⟩
    obtain ⟨t, ht, k⟩ := gr_lev V' hl lc lI s i
    exact ⟨t, mem_bx.mpr ht, (wf_iff V' hl hq ha ht).mpr ⟨s, i, h1, h2, h3, k⟩⟩

/-- y is the code of the function f. -/
def FC {n : ℕ} (y : ZFSet.{u}) (f : (Fin n → Iio c) → Iio c) : Prop := ∀ z, z ∈ y ↔ ∃ s, z = ZFSet.pair (otup (pl c s)) (place (f s).1).toZFSet

theorem FC.val {n : ℕ} {y : ZFSet.{u}} {f : (Fin n → Iio c) → Iio c} (h : FC y f) {s : Fin n → Iio c} {x : ZFSet.{u}} : ZFSet.pair (otup (pl c s)) x ∈ y ↔ x = (place (f s).1).toZFSet := by
  rw [h]
  constructor
  · rintro ⟨s', e⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
    rw [otup_inj' e1]; exact e2
  · rintro rfl; exact ⟨s, rfl⟩

variable (V I) in
/-- p is the name (i, f). -/
def Good (p : ZFSet.{u}) : Prop := ∃ (n : ℕ) (i : Fin (n+1) → I) (f : (Fin (n+1) → Iio c) → Iio c) (y : ZFSet.{u}), StrictMono i ∧ KF V f ∧ FC y f ∧ p = ZFSet.pair (itup i) y

theorem FC.lev {n : ℕ} {y : ZFSet.{u}} {f : (Fin n → Iio c) → Iio c} (h : FC y f) (k : KF V f) : y ∈ Lev V (typeLT A) := by
  obtain ⟨y', h1, h2⟩ := k
  rwa [show y = y' from ZFSet.ext fun z => (h z).trans (h2 z).symm]

include hL H hm hl lc lI in
theorem good_iff {p : ZFSet.{u}} : GF (ω : Ordinal.{u}).toZFSet (bx V' l) (Gs c I V' l) m (place c).toZFSet p ↔ Good (c := c) V I p := by
  constructor
  · rintro ⟨a, ha, y, hy, rfl, n, hn, ⟨q0, hq0, h0⟩, h1, h2⟩
    obtain ⟨N, rfl⟩ := om_iff.mp hn
    have ha := mem_bx.mp ha
    obtain ⟨-, i, hi, -, rfl⟩ := (af_iff V' hl lc lI (mem_bx.mp hq0) ha).mp h0
    have ex (s : Fin (N+1) → Iio c) : ∃ x : Iio c, ∀ z, ZFSet.pair (otup (pl c s)) z ∈ y ↔ z = (place x.1).toZFSet := by
      have ms := otup_lev V' hl lc s
      obtain ⟨x, hx, k1, k2⟩ := h2 _ (mem_bx.mpr ms) ((af_iff V' hl lc lI ms ha).mpr ⟨s, i, hi, rfl, rfl⟩)
      obtain ⟨x, rfl⟩ := mem_kap.mp hx
      refine ⟨x, fun z => ⟨fun hz => ?_, fun e => e ▸ k1⟩⟩
      obtain ⟨q, -, x', hx', e, -⟩ := h1 _ hz
      obtain ⟨-, rfl⟩ := ZFSet.pair_inj.mp e
      exact k2 _ hx' hz
    choose f hf using ex
    have fc : FC y f := fun z => by
      constructor
      · intro hz
        obtain ⟨q, hq, x, -, rfl, k⟩ := h1 z hz
        obtain ⟨s, -, -, rfl, -⟩ := (af_iff V' hl lc lI (mem_bx.mp hq) ha).mp k
        exact ⟨s, by rw [(hf s x).mp hz]⟩
      · rintro ⟨s, rfl⟩; exact (hf s _).mpr rfl
    exact ⟨N, i, f, y, hi, ⟨y, (hm y).mp hy, fc⟩, fc, rfl⟩
  · rintro ⟨N, i, f, y, hi, kf, fc, rfl⟩
    have ha := itup_lev V' hl lI i
    haveI := dfil_neBot hL H
    have ne : Nonempty (Iio c) := ⟨(Filter.nonempty_of_mem (f := dfil hL H) Filter.univ_mem).some⟩
    refine ⟨_, mem_bx.mpr ha, y, (hm y).mpr (fc.lev kf), rfl, _, om_iff.mpr ⟨N, rfl⟩, ?_, fun z hz => ?_, fun q hq k => ?_⟩
    · let s : Fin (N+1) → Iio c := fun _ => ne.some
      exact ⟨_, mem_bx.mpr (otup_lev V' hl lc s), (af_iff V' hl lc lI (otup_lev V' hl lc s) ha).mpr ⟨s, i, hi, rfl, rfl⟩⟩
    · obtain ⟨s, rfl⟩ := (fc z).mp hz
      exact ⟨_, mem_bx.mpr (otup_lev V' hl lc s), _, mem_kap.mpr ⟨_, rfl⟩, rfl, (af_iff V' hl lc lI (otup_lev V' hl lc s) ha).mpr ⟨s, i, hi, rfl, rfl⟩⟩
    · obtain ⟨s, -, -, rfl, -⟩ := (af_iff V' hl lc lI (mem_bx.mp hq) ha).mp k
      exact ⟨_, mem_kap.mpr ⟨f s, rfl⟩, fc.val.mpr rfl, fun x' _ h => fc.val.mp h⟩

/-! ### The order -/

include hm H hv in
theorem tr_empty : ∀ n : ℕ, ¬ Tr m v (place c).toZFSet n ∅
  | 0, h => H.empty ((hv _).mp h).1
  | n+1, ⟨y', hy', h, k⟩ => by
    have t := lev_transitive (V := V) (typeLT A)
    have e : y' = ∅ := (ZFSet.eq_empty _).mpr fun q hq => by
      obtain ⟨w, hw, e⟩ := (k q ((hm q).mpr (t _ ((hm _).mp hy') _ hq))).mp hq
      have wV := ((hv w).mp hw).1
      refine H.empty ?_
      rwa [show w = ∅ from (ZFSet.eq_empty _).mpr fun x hx => ZFSet.notMem_empty _ ((e x (H.sub w wV hx)).mp hx)] at wV
    exact tr_empty n (e ▸ h)

/-- The tuples where the first function is below the second one. -/
def Lt {n n' : ℕ} (i : Fin n → I) (f : (Fin n → Iio c) → Iio c) (j : Fin n' → I) (g : (Fin n' → Iio c) → Iio c) : Set (Fin n → Iio c) :=
  {s | ∃ s', (∀ b, ∃ a, i a = j b ∧ s a = s' b) ∧ f s < g s'}

include hl lc lI in
theorem bf_iff {n n' : ℕ} {i : Fin (n+1) → I} {j : Fin (n'+1) → I} (hi : StrictMono i) (hj : StrictMono j) {f : (Fin (n+1) → Iio c) → Iio c} {g : (Fin (n'+1) → Iio c) → Iio c}
    {z y : ZFSet.{u}} (hz : FC z f) (hy : FC y g) {N : ℕ} {r : ZFSet.{u}} :
    Bf (ω : Ordinal.{u}).toZFSet (bx V' l) (Gs c I V' l) (place c).toZFSet (N : Ordinal.{u}).toZFSet (itup i) z (itup j) y r ↔ N = n ∧ ∃ s ∈ Lt i f j g, r = otup (pl c s) := by
  have wm {N : ℕ} {q a t : ZFSet.{u}} (h : Wf (bx V' l) (Gs c I V' l) (N : Ordinal.{u}).toZFSet q a t) : W c I N q a t := by
    obtain ⟨r, -, p, -, rfl, rfl, h⟩ := h; exact tp_iff.mp (nat_rg.mp h).2
  constructor
  · rintro ⟨t, -, x, -, h1, h2, n1, hn1, q', -, t', -, h3, h4, x', -, h5, h6⟩
    obtain ⟨N', rfl⟩ := om_iff.mp hn1
    obtain ⟨s, i', -, rfl, e, k⟩ := wm h1
    obtain ⟨s', j', -, rfl, e', k'⟩ := wm h3
    obtain rfl := otup_len e
    obtain rfl := otup_len e'
    obtain rfl := itup_inj e
    obtain rfl := itup_inj e'
    refine ⟨rfl, s, ⟨s', fun b => ?_, ?_⟩, rfl⟩
    · obtain ⟨a, ha⟩ := (k _).mp (h4 _ ((k' _).mpr ⟨b, rfl⟩))
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp ha
      exact ⟨a, (place_inj (Ordinal.toZFSet_injective e1)).symm, (Subtype.ext (place_inj (Ordinal.toZFSet_injective e2))).symm⟩
    · rw [hz.val.mp h2, hy.val.mp h5] at h6
      exact show (f s).1 < (g s').1 from place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp h6)
  · rintro ⟨rfl, s, ⟨s', h1, h2⟩, rfl⟩
    obtain ⟨t, ht, k⟩ := gr_lev V' hl lc lI s i
    obtain ⟨t', ht', k'⟩ := gr_lev V' hl lc lI s' j
    refine ⟨t, mem_bx.mpr ht, _, mem_kap.mpr ⟨f s, rfl⟩, (wf_iff V' hl (otup_lev V' hl lc s) (itup_lev V' hl lI i) ht).mpr ⟨s, i, hi, rfl, rfl, k⟩, hz.val.mpr rfl,
      _, om_iff.mpr ⟨n', rfl⟩, _, mem_bx.mpr (otup_lev V' hl lc s'), t', mem_bx.mpr ht', (wf_iff V' hl (otup_lev V' hl lc s') (itup_lev V' hl lI j) ht').mpr ⟨s', j, hj, rfl, rfl, k'⟩, fun e he => ?_,
      _, mem_kap.mpr ⟨g s', rfl⟩, hy.val.mpr rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr h2)⟩
    obtain ⟨b, rfl⟩ := (k' _).mp he
    obtain ⟨a, e1, e2⟩ := h1 b
    exact (k _).mpr ⟨a, by rw [e1, e2]⟩

omit [WellFoundedLT A] [WellFoundedLT I] in
theorem lt_eq {n n' : ℕ} {i : Fin n → I} {j : Fin n' → I} (hi : StrictMono i) (f : (Fin n → Iio c) → Iio c) (g : (Fin n' → Iio c) → Iio c) {e : Fin n' → Fin n} (he : i ∘ e = j) :
    Lt i f j g = {s | f s < g (s ∘ e)} := by
  subst he
  ext s
  constructor
  · rintro ⟨s', h1, h2⟩
    rwa [show s' = s ∘ e from funext fun b => by obtain ⟨a, e1, e2⟩ := h1 b; rw [← e2, hi.injective e1]; rfl] at h2
  · exact fun h => ⟨_, fun b => ⟨e b, rfl, rfl⟩, h⟩

include hm hv hl lc lI in
/-- **The formula is the order of the iterate**, for two names where the indices of the second are among those of the first. -/
theorem rel_iff {n n' : ℕ} {i : Fin (n+1) → I} {j : Fin (n'+1) → I} (hi : StrictMono i) (hj : StrictMono j) {f : (Fin (n+1) → Iio c) → Iio c} {g : (Fin (n'+1) → Iio c) → Iio c}
    (kf : KF V f) (kg : KF V g) {z y : ZFSet.{u}} (hz : FC z f) (hy : FC y g) :
    RF (ω : Ordinal.{u}).toZFSet (bx V' l) (Gs c I V' l) m (place c).toZFSet (Ts m v (place c).toZFSet) (ZFSet.pair (itup i) z) (ZFSet.pair (itup j) y) ↔
      range j ⊆ range i ∧ (dm hL H).ae {s : I → Iio c | f (s ∘ i) < g (s ∘ j)} := by
  have t := lev_transitive (V := V) (typeLT A)
  have rel {e : Fin (n'+1) → Fin (n+1)} (he : i ∘ e = j) : RL V (Lt i f j g) := by
    rw [lt_eq hi f g he]; exact KF.lt hL kf (SFun.re hL kg e : KF V fun s => g (s ∘ e))
  have ae {e : Fin (n'+1) → Fin (n+1)} (he : i ∘ e = j) : {s : I → Iio c | s ∘ i ∈ Lt i f j g} = {s | f (s ∘ i) < g (s ∘ j)} := by
    rw [lt_eq hi f g he, ← he]; rfl
  have sel (h : range j ⊆ range i) : ∃ e, i ∘ e = j := by
    choose e he using fun b => h ⟨b, rfl⟩
    exact ⟨e, funext he⟩
  constructor
  · rintro ⟨a, -, z', -, b, -, y', -, e1, e2, N, hN, Y, hY, h, k⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
    obtain ⟨N, rfl⟩ := om_iff.mp hN
    have tr := (nat_rg.mp h).2
    have k' (r : ZFSet.{u}) : r ∈ Y ↔ N = n ∧ ∃ s ∈ Lt i f j g, r = otup (pl c s) := by
      rw [← bf_iff V' hl lc lI hi hj hz hy]
      refine ⟨fun h => (k r ((hm r).mpr (t _ ((hm _).mp hY) _ h))).mp h, fun h => (k r ?_).mpr h⟩
      obtain ⟨-, s, -, rfl⟩ := (bf_iff V' hl lc lI hi hj hz hy).mp h
      exact (hm _).mpr (otup_lev V hL (typein_lt_type _ c).le s)
    obtain ⟨r, hr⟩ : ∃ r, r ∈ Y := by
      by_contra q
      rw [(ZFSet.eq_empty Y).mpr fun r hr => q ⟨r, hr⟩] at tr
      exact tr_empty H hm hv N tr
    obtain ⟨rfl, s, ⟨s', h1, -⟩, -⟩ := (k' r).mp hr
    have sub : range j ⊆ range i := by rintro _ ⟨b, rfl⟩; obtain ⟨a, e, -⟩ := h1 b; exact ⟨a, e⟩
    obtain ⟨e, he⟩ := sel sub
    refine ⟨sub, ?_⟩
    rw [← ae he]
    exact (tr_iff hL H hm hv (rel he) (fun r => (k' r).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩) hi).mp tr
  · rintro ⟨sub, h⟩
    obtain ⟨e, he⟩ := sel sub
    obtain ⟨Y, hY, k⟩ := id (rel he)
    rw [← ae he] at h
    refine ⟨_, mem_bx.mpr (itup_lev V' hl lI i), z, (hm z).mpr (hz.lev kf), _, mem_bx.mpr (itup_lev V' hl lI j), y, (hm y).mpr (hy.lev kg), rfl, rfl, _, om_iff.mpr ⟨n, rfl⟩, Y, (hm Y).mpr hY,
      nat_rg.mpr ⟨(hm Y).mpr hY, (tr_iff hL H hm hv (rel he) k hi).mpr h⟩, fun r _ => ?_⟩
    rw [bf_iff V' hl lc lI hi hj hz hy, k]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-! ### Ranks -/

/-- p has rank at least σ in the relation given by the set R of pairs, on N. -/
def Rk (N R : ZFSet.{u}) (σ : Ordinal.{u}) (p : ZFSet.{u}) : Prop := ∀ τ : Iio σ, ∃ q ∈ N, ZFSet.pair q p ∈ R ∧ Rk N R τ.1 q
termination_by σ
decreasing_by exact τ.2

def QR (_ : Set ZFSet.{u}) (a : Fin 7 → ZFSet.{u}) : Prop := ∀ τ ∈ a 5, ∃ q ∈ a 0, (∃ e ∈ a 1, e = ZFSet.pair q (a 4)) ∧ ZFSet.pair τ q ∈ a 6
theorem uf_qr : Uf.{u} 7 QR := by unfold QR; uf

theorem rk_eqn (V' : Set ZFSet.{u}) (N R : ZFSet.{u}) : Eqn QR V' ![N, R, N, N] N (Rk N R) := by
  intro σ g hg p _
  rw [Rk]
  constructor
  · intro h t ht
    obtain ⟨τ, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ht
    obtain ⟨q, hq, h1, h2⟩ := h ⟨τ, l⟩
    exact ⟨q, hq, ⟨_, h1, rfl⟩, (hg τ l q hq).mpr h2⟩
  · rintro h ⟨τ, l⟩
    obtain ⟨q, hq, ⟨_, h1, rfl⟩, h2⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    exact ⟨q, hq, h1, (hg τ l q hq).mp h2⟩

/-- **The ranks are in L[V'].** -/
theorem rk_set {V' : Set ZFSet.{u}} {N R : ZFSet.{u}} {a : Ordinal.{u}} (hN : N ∈ Lev V' a) (hR : R ∈ Lev V' a) (ρ : Ordinal.{u}) : rg (Rk N R) N ρ ∈ Lev V' (a + ρ + ω) :=
  rec_mem uf_qr (rk_eqn V' N R) (fun i => by fin_cases i <;> assumption) hN ρ

omit [WellFoundedLT I] in
/-- Each element has a name with given indices among its indices. -/
theorem name_over (P : (dm hL H).Iter I) {n' : ℕ} (j : Fin (n'+1) → I) : ∃ (n : ℕ) (i : Fin (n+1) → I) (f : (Fin (n+1) → Iio c) → Iio c) (kf : KF V f), StrictMono i ∧ range j ⊆ range i ∧
    P = (dm hL H).el _ ⟨n+1, f, i, kf, rfl⟩ := by
  classical
  obtain ⟨n0, f0, a, hf0, e⟩ := (dm hL H).nm_mem P
  let K : Finset I := Finset.univ.image a ∪ Finset.univ.image j
  have mj (b) : j b ∈ K := Finset.mem_union_right _ (Finset.mem_image_of_mem j (Finset.mem_univ b))
  obtain ⟨n, hn⟩ : ∃ n, K.card = n+1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem (mj 0))
  let i := K.orderEmbOfFin hn
  have ri {x : I} (h : x ∈ K) : ∃ r, i r = x := by
    have : x ∈ range i := by rw [Finset.range_orderEmbOfFin]; exact h
    exact this
  choose e0 he0 using fun b => ri (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ b)) : a b ∈ K)
  refine ⟨n, i, fun s => f0 (s ∘ e0), SFun.re hL hf0 e0, i.strictMono, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩; exact ri (mj b)
  · rw [← (dm hL H).el_nm P]
    refine (dm hL H).el_eq.mpr (ae_of_forall _ fun s => ?_)
    change (dm hL H).nm P s = f0 ((s ∘ i) ∘ e0)
    rw [show (dm hL H).nm P = _ from e]
    exact congrArg f0 (funext fun b => congrArg s (he0 b).symm)

include hm hv hl lc lI in
/-- **The rank of a name is the place of its element** among the ordinals of the iterate. -/
theorem rank_iff [WellFoundedLT ((dm hL H).Iter I)] {N R : ZFSet.{u}} (hN : ∀ p, p ∈ N ↔ Good (c := c) V I p)
    (hR : ∀ q ∈ N, ∀ p ∈ N, (ZFSet.pair q p ∈ R ↔ RF (ω : Ordinal.{u}).toZFSet (bx V' l) (Gs c I V' l) m (place c).toZFSet (Ts m v (place c).toZFSet) q p)) (σ : Ordinal.{u}) :
    ∀ {n : ℕ} {j : Fin (n+1) → I} (_ : StrictMono j) {g : (Fin (n+1) → Iio c) → Iio c} (kg : KF V g) {y : ZFSet.{u}} (_ : FC y g),
      (Rk N R σ (ZFSet.pair (itup j) y) ↔ σ ≤ (dm hL H).pos ((dm hL H).el _ ⟨n+1, g, j, kg, rfl⟩)) := by
  induction σ using WellFoundedLT.induction with
  | ind σ ih =>
    intro n j hj g kg y hy
    have mp : ZFSet.pair (itup j) y ∈ N := (hN _).mpr ⟨n, j, g, y, hj, kg, hy, rfl⟩
    rw [Rk]
    constructor
    · intro h
      refine le_of_forall_lt fun τ l => ?_
      obtain ⟨q, hq, h1, h2⟩ := h ⟨τ, l⟩
      obtain ⟨n', i, f, z, hi, kf, hz, rfl⟩ := (hN q).mp hq
      have := ((rel_iff hL H hm hv V' hl lc lI hi hj kf kg hz hy).mp ((hR _ hq _ mp).mp h1)).2
      exact ((ih τ l hi kf hz).mp h2).trans_lt ((dm hL H).pos_lt.mpr ((dm hL H).el_lt.mpr this))
    · rintro h ⟨τ, l⟩
      obtain ⟨P, hP⟩ := (dm hL H).pos_onto ((l.trans_le h).trans (typein_lt_type (α := (dm hL H).Iter I) (· < ·) _))
      obtain ⟨n', i, f, kf, hi, sub, rfl⟩ := name_over hL H P j
      obtain ⟨z, mz, hz⟩ := id kf
      have mq : ZFSet.pair (itup i) z ∈ N := (hN _).mpr ⟨n', i, f, z, hi, kf, hz, rfl⟩
      refine ⟨_, mq, (hR _ mq _ mp).mpr ((rel_iff hL H hm hv V' hl lc lI hi hj kf kg hz hy).mpr ⟨sub, ?_⟩), (ih τ l hi kf hz).mpr hP.ge⟩
      exact (dm hL H).el_lt.mp ((dm hL H).pos_lt.mp (hP.trans_lt (l.trans_le h)))

end Link
end LogicUnity.CrossRepo.PlainMeas.Inside

#print axioms LogicUnity.CrossRepo.PlainMeas.Inside.good_iff
#print axioms LogicUnity.CrossRepo.PlainMeas.Inside.rank_iff
