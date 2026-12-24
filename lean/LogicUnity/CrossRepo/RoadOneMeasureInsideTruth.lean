import LogicUnity.CrossRepo.RoadOneMeasureInsideRec

/-!
# The product measures of a level as one recursion along ω

m and v are the sets L_δ[V] and V ∩ L_δ[V]. `Tr m v k n y`: the relation of n + 1 variables on κ with the code y is large for the (n+1)-fold product of V; said with m, v and k = κ only, by recursion on n.

* **`tr_iff`**: for a relation R of L_δ[V] with the code y and increasing indices i this is so if and only if s∘i ∈ R for almost all s.
* **`tr_set`**: if m and v are in L_a[V'], for any V', then the set of the pairs (n, y) with `Tr m v k n y` is in L_{a+ω+ω}[V'].
-/

namespace LogicUnity.CrossRepo.PlainMeas.Inside
open Cardinal Ordinal Set
open MainCoitPart MainCoitPart.Rel MainCoitPart.Cert
open MainCoitPart.Dir.Ale

set_option autoImplicit false

universe u

/-- Truth for the product measures, by recursion on the number of variables. -/
def Tr (m v k : ZFSet.{u}) : ℕ → ZFSet.{u} → Prop
  | 0, y => y ∈ v
  | n+1, y => ∃ y' ∈ m, Tr m v k n y' ∧ ∀ q ∈ m, (q ∈ y' ↔ ∃ w ∈ v, ∀ x ∈ k, (x ∈ w ↔ ZFSet.pair q x ∈ y))

/-- The formula of the recursion. -/
def QT (_ : Set ZFSet.{u}) (a : Fin 7 → ZFSet.{u}) : Prop :=
  (∀ z ∈ a 5, False) ∧ a 4 ∈ a 1 ∨ ∃ τ ∈ a 5, (∀ z ∈ a 5, z ∈ τ ∨ z = τ) ∧ ∃ y' ∈ a 0, ZFSet.pair τ y' ∈ a 6 ∧ ∀ q ∈ a 0, (q ∈ y' ↔ ∃ w ∈ a 1, ∀ x ∈ a 2, (x ∈ w ↔ ZFSet.pair q x ∈ a 4))

theorem uf_qt : Uf.{u} 7 QT := by unfold QT; uf

theorem tr_eqn (V' : Set ZFSet.{u}) (m v k : ZFSet.{u}) : Eqn QT V' ![m, v, k, k] m fun σ p => ∃ n : ℕ, σ = n ∧ Tr m v k n p := by
  refine nat_eqn (Z := fun p => p ∈ v) (N := fun τ g p => ∃ y' ∈ m, ZFSet.pair τ y' ∈ g ∧ ∀ q ∈ m, (q ∈ y' ↔ ∃ w ∈ v, ∀ x ∈ k, (x ∈ w ↔ ZFSet.pair q x ∈ p)))
    (fun p σ g => Iff.rfl) (fun p _ => Iff.rfl) (fun n g h p _ => ?_) fun τ g p h ⟨y', h1, h2, _⟩ => h y' h1 h2
  exact exists_congr fun y' => and_congr_right fun hy => and_congr_left fun _ => (h y' hy).symm

/-- **The truth set is in L[V'].** -/
theorem tr_set {V' : Set ZFSet.{u}} {m v k : ZFSet.{u}} {a : Ordinal.{u}} (hm : m ∈ Lev V' a) (hv : v ∈ Lev V' a) (hk : k ∈ Lev V' a) :
    rg (fun σ p => ∃ n : ℕ, σ = n ∧ Tr m v k n p) m ω ∈ Lev V' (a + ω + ω) :=
  rec_mem uf_qt (tr_eqn V' m v k) (fun i => by fin_cases i <;> assumption) hm ω

section Link
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

theorem otup_snoc {n : ℕ} (s : Fin (n+1) → Iio c) (x : Iio c) : otup (pl c (MainCoitPart.sn s x)) = ZFSet.pair (otup (pl c s)) (place x.1).toZFSet := by
  change ZFSet.pair (ztup (Fin.init fun i => (pl c (MainCoitPart.sn s x) i).toZFSet)) (pl c (MainCoitPart.sn s x) (Fin.last _)).toZFSet = _
  congr 1
  · refine congrArg ztup (funext fun i => ?_)
    simp [Fin.init, pl]
  · simp [pl]

theorem otup_inj' {n : ℕ} {s t : Fin n → Iio c} (h : otup (pl c s) = otup (pl c t)) : s = t :=
  funext fun j => Subtype.ext (place_inj (congrFun (otup_inj h) j))

/-- y is the code of R. -/
def Cod {n : ℕ} (y : ZFSet.{u}) (R : Set (Fin n → Iio c)) : Prop := ∀ z, z ∈ y ↔ ∃ s ∈ R, z = otup (pl c s)

theorem Cod.mem {n : ℕ} {y : ZFSet.{u}} {R : Set (Fin n → Iio c)} (h : Cod y R) {s : Fin n → Iio c} : otup (pl c s) ∈ y ↔ s ∈ R :=
  (h _).trans ⟨fun ⟨_, h, e⟩ => otup_inj' e ▸ h, fun h => ⟨s, h, rfl⟩⟩

variable (hL : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I] {m v : ZFSet.{u}}
variable (hm : ∀ z, z ∈ m ↔ z ∈ Lev V (typeLT A)) (hv : ∀ z, z ∈ v ↔ z ∈ V ∧ z ∈ Lev V (typeLT A))
include hL hm hv

omit hm in
/-- The sections of a relation: the pairs in the code. -/
theorem sec_iff {n : ℕ} {R : Set (Fin (n+2) → Iio c)} (hR : RL V R) {y : ZFSet.{u}} (hy : Cod y R) (q : ZFSet.{u}) (H : NormalAt V (place c) (typeLT A)) :
    (∃ w ∈ v, ∀ x ∈ (place c).toZFSet, (x ∈ w ↔ ZFSet.pair q x ∈ y)) ↔ ∃ s : Fin (n+1) → Iio c, {x | MainCoitPart.sn s x ∈ R} ∈ dfil hL H ∧ q = otup (pl c s) := by
  have sec (s : Fin (n+1) → Iio c) (x : Iio c) : ZFSet.pair (otup (pl c s)) (place x.1).toZFSet ∈ y ↔ MainCoitPart.sn s x ∈ R := by rw [← otup_snoc, hy.mem]
  constructor
  · rintro ⟨w, hw, h⟩
    have wV := ((hv w).mp hw).1
    have ne : w ≠ ∅ := fun e => H.empty (e ▸ wV)
    obtain ⟨z, hz⟩ : ∃ z, z ∈ w := by
      by_contra q
      exact ne ((ZFSet.eq_empty _).mpr fun z hz => q ⟨z, hz⟩)
    have hzk := H.sub w wV hz
    obtain ⟨s', hs', e⟩ := (hy _).mp ((h z hzk).mp hz)
    rw [← MainCoitPart.sn_init s', otup_snoc] at e
    obtain ⟨e1, -⟩ := ZFSet.pair_inj.mp e
    refine ⟨_, (mem_dfil hL H (RL.sec hL hR _)).mpr ?_, e1⟩
    convert wV using 1
    ext z
    rw [mem_zs]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h _ (mem_kap.mpr ⟨x, rfl⟩)).mpr (e1 ▸ (sec _ x).mpr hx)
    · intro hz
      obtain ⟨x, rfl⟩ := mem_kap.mp (H.sub w wV hz)
      have := (h _ (mem_kap.mpr ⟨x, rfl⟩)).mp hz
      rw [e1] at this
      exact ⟨x, (sec _ x).mp this, rfl⟩
  · rintro ⟨s, h, rfl⟩
    refine ⟨zs c {x | MainCoitPart.sn s x ∈ R}, (hv _).mpr ⟨(mem_dfil hL H (RL.sec hL hR s)).mp h, RL.sec hL hR s⟩, fun z hz => ?_⟩
    obtain ⟨x, rfl⟩ := mem_kap.mp hz
    rw [sec, mem_zs]
    exact ⟨fun ⟨x', h, e⟩ => by rwa [show x = x' from Subtype.ext (place_inj (Ordinal.toZFSet_injective e))], fun h => ⟨x, h, rfl⟩⟩

include H in
/-- **Truth is truth for almost all sample points.** -/
theorem tr_iff : ∀ {n : ℕ} {R : Set (Fin (n+1) → Iio c)}, RL V R → ∀ {y : ZFSet.{u}}, Cod y R → ∀ {i : Fin (n+1) → I}, StrictMono i →
    (Tr m v (place c).toZFSet n y ↔ (dm hL H).ae {s : I → Iio c | s ∘ i ∈ R})
  | 0, R, hR, y, hy, i, hi => by
    have h1 := (dm hL H).ae_last (n := 0) (R := R) hR (a := i ∘ Fin.castSucc) (i := i (Fin.last 0)) fun k => k.elim0
    simp only [MainCoitPart.sn_comp] at h1
    rw [h1]
    have e (s : I → Iio c) : s ∘ i ∘ Fin.castSucc = Fin.elim0 := Subsingleton.elim _ _
    simp only [e]
    have e1 : zs c {x | MainCoitPart.sn Fin.elim0 x ∈ R} = y := by
      ext z
      rw [mem_zs, hy]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨s 0, ?_, rfl⟩
        change MainCoitPart.sn Fin.elim0 (s 0) ∈ R
        rwa [show MainCoitPart.sn Fin.elim0 (s 0) = s from funext fun j => by obtain rfl : j = Fin.last 0 := Fin.ext (by have := j.2; change j.1 = 0; omega); exact Fin.snoc_last (α := fun _ => Iio c) ..]
    have h2 := (mem_dfil hL H (RL.sec hL hR Fin.elim0))
    have h3 : (dm hL H).ae {_s : I → Iio c | {x | MainCoitPart.sn Fin.elim0 x ∈ R} ∈ (dm hL H).D} ↔ {x | MainCoitPart.sn Fin.elim0 x ∈ R} ∈ dfil hL H := lg_const hL H _
    rw [h3, h2, e1]
    change y ∈ v ↔ _
    rw [hv]
    exact ⟨fun h => h.1, fun h => ⟨h, by obtain ⟨y', h1, h2⟩ := hR; rwa [show y = y' from ZFSet.ext fun z => (hy z).trans (h2 z).symm]⟩⟩
  | n+1, R, hR, y, hy, i, hi => by
    have hR' : RL V {s : Fin (n+1) → Iio c | {x | MainCoitPart.sn s x ∈ R} ∈ dfil hL H} := (dm hL H).amen hR
    have h1 := (dm hL H).ae_last (R := R) hR (a := i ∘ Fin.castSucc) (i := i (Fin.last _)) fun k => hi (Fin.castSucc_lt_last k)
    simp only [MainCoitPart.sn_comp] at h1
    rw [h1]
    change (∃ y' ∈ m, Tr m v _ n y' ∧ ∀ q ∈ m, (q ∈ y' ↔ _)) ↔ _
    have t := lev_transitive (V := V) (typeLT A)
    constructor
    · rintro ⟨y', my, h, k⟩
      refine (tr_iff hR' (fun z => ?_) (hi.comp Fin.strictMono_castSucc)).mp h
      constructor
      · intro hz
        exact (sec_iff hL hv hR hy z H).mp ((k z ((hm z).mpr (t _ ((hm _).mp my) _ hz))).mp hz)
      · rintro ⟨s, hs, rfl⟩
        exact (k _ ((hm _).mpr (ztup_mem hL fun j => lev_mono (typein_lt_type _ c).le (place_lev' (s j))))).mpr ((sec_iff hL hv hR hy _ H).mpr ⟨s, hs, rfl⟩)
    · intro h
      obtain ⟨y', my, hy'⟩ := id hR'
      exact ⟨y', (hm _).mpr my, (tr_iff hR' hy' (hi.comp Fin.strictMono_castSucc)).mpr h, fun q _ => (hy' q).trans (sec_iff hL hv hR hy q H).symm⟩

end Link
end LogicUnity.CrossRepo.PlainMeas.Inside

#print axioms LogicUnity.CrossRepo.PlainMeas.Inside.tr_iff
#print axioms LogicUnity.CrossRepo.PlainMeas.Inside.tr_set
