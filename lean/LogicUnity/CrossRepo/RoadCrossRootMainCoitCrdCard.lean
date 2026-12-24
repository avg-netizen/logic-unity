import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdEnum
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdElem
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemFail

/-!
# Cardinals at which Łoś's theorem fails

M = (L_δ[V], ∈, V), δ > κ a cardinal. `LC V δ β`: the ordinal β is a cardinal in the sense of L_δ[V]: no element of L_δ[V] is an injection of β into a smaller ordinal.
The set of these β is definable over M (`ds_card`).

`card_cofK`: if for some β₀ < δ the cardinals of L_δ[V] between β₀ and δ have order type κ and no bound below δ, a nondecreasing unbounded function κ → δ is definable over M.

`Correct V δ β₀`: each cardinal of L_δ[V] between β₀ and δ is a cardinal. `aleph_cofK`: **if δ = ℵ_{α+κ} and L_δ[V] is correct about cardinals between ℵ_α and δ, there is such a
function.** `aleph_fails`: so Łoś's theorem fails along each I ≠ ∅ and M → M_I is not elementary.

`correct_all`: if each set is in some L_d[V], then L_δ[V] is correct for every cardinal δ > κ. `inner_fails`: in this case there are failing cardinals above each ordinal.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- g contains an injection of b into c. -/
def InjZ (g b c : ZFSet.{u}) : Prop := (∀ a ∈ b, ∃ y ∈ c, ZFSet.pair a y ∈ g) ∧ ∀ a ∈ b, ∀ a' ∈ b, ∀ y ∈ c, ZFSet.pair a y ∈ g → ZFSet.pair a' y ∈ g → a = a'

/-- **β is a cardinal in the sense of L_δ[V].** -/
def LC (V : Set ZFSet.{u}) (δ β : Ordinal.{u}) : Prop := ∀ g ∈ Lev V δ, ∀ γ < β, ¬ InjZ g β.toZFSet γ.toZFSet

/-- An injection in the sense of `InjZ` is one of the ordinals. -/
theorem InjZ.card {g : ZFSet.{u}} {β γ : Ordinal.{u}} (h : InjZ g β.toZFSet γ.toZFSet) : β.card ≤ γ.card := by
  obtain ⟨h1, h2⟩ := h
  have ex (x : β.ToType) : ∃ y : γ.ToType, ZFSet.pair (typein (α := β.ToType) (· < ·) x).toZFSet (typein (α := γ.ToType) (· < ·) y).toZFSet ∈ g := by
    obtain ⟨z, hz, p⟩ := h1 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((typein_lt_type (α := β.ToType) (· < ·) x).trans_eq (type_toType β)))
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨y, rfl⟩ := typein_surj (α := γ.ToType) (· < ·) (ho.trans_eq (type_toType γ).symm)
    exact ⟨y, p⟩
  choose f hf using ex
  have m {β : Ordinal.{u}} (x : β.ToType) : (typein (α := β.ToType) (· < ·) x).toZFSet ∈ β.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr ((typein_lt_type (α := β.ToType) (· < ·) x).trans_eq (type_toType β))
  have := Cardinal.mk_le_of_injective (f := f) fun x x' e =>
    typein_injective (α := β.ToType) (· < ·) (Ordinal.toZFSet_injective (h2 _ (m x) _ (m x') _ (m _) (hf x) (e ▸ hf x')))
  rwa [mk_toType, mk_toType] at this

/-- A cardinal is a cardinal of L_δ[V]. -/
theorem lc_of_card {V : Set ZFSet.{u}} {δ β : Ordinal.{u}} (h : β.card.ord = β) : LC V δ β := fun _ _ _ hγ k =>
  absurd k.card (not_le.mpr (lt_ord.mp (hγ.trans_eq h.symm)))

section Card
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

variable (A V) in
/-- The cardinals of L_δ[V] between β₀ and δ. -/
def MCard (β₀ : Ordinal.{u}) : Set Ordinal.{u} := {β | β₀ < β ∧ β < typeLT A ∧ LC V (typeLT A) β}

theorem dm_inj : DM A V 3 fun v => InjZ (v 0).1 (v 1).1 (v 2).1 := by
  have t := lev_transitive (V := V) (typeLT A)
  refine Df.and ?_ ?_
  · exact Dl.ball t 1 (Q := fun v a => ∃ y ∈ (v 2).1, ZFSet.pair a y ∈ (v 0).1)
      (Dl.bex t (2 : Fin 4) (Q := fun v y => ZFSet.pair (v 3).1 y ∈ (v 0).1) (Dl.at t (0 : Fin 5) 3 4))
  · exact Dl.ball t 1 (Q := fun v a => ∀ a' ∈ (v 1).1, ∀ y ∈ (v 2).1, ZFSet.pair a y ∈ (v 0).1 → ZFSet.pair a' y ∈ (v 0).1 → a = a')
      (Dl.ball t (1 : Fin 4) (Q := fun v a' => ∀ y ∈ (v 2).1, ZFSet.pair (v 3).1 y ∈ (v 0).1 → ZFSet.pair a' y ∈ (v 0).1 → (v 3).1 = a')
        (Dl.ball t (2 : Fin 5) (Q := fun v y => ZFSet.pair (v 3).1 y ∈ (v 0).1 → ZFSet.pair (v 4).1 y ∈ (v 0).1 → (v 3).1 = (v 4).1)
          ((Dl.at t (0 : Fin 6) 3 5).imp ((Dl.at t (0 : Fin 6) 4 5).imp (Dl.eq (3 : Fin 6) 4)))))

/-- **The set of the cardinals of L_δ[V] above β₀ is definable over M.** -/
theorem ds_card {β₀ : Ordinal.{u}} (h₀ : β₀ < typeLT A) : DS A V (MCard A V β₀) := by
  have t := lev_transitive (V := V) (typeLT A)
  have ordM {o : Ordinal.{u}} (h : o < typeLT A) : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr h
  refine ((Dl.ord t (0 : Fin 1)).and ((((Dl.mem (Fin.last 1) 0).fix (⟨_, ordM h₀⟩ : Lev V (typeLT A)))).and
    (Df.all (Q := fun (v : Fin 1 → Lev V (typeLT A)) (g : Lev V (typeLT A)) => ∀ γ ∈ (v 0).1, ¬ InjZ g.1 (v 0).1 γ)
      (Dl.ball t (0 : Fin 2) (Q := fun v γ => ¬ InjZ (v 1).1 (v 0).1 γ) ((dm_inj.rename ![(1 : Fin 3), 0, 2]).not))))).congr fun v => ?_
  constructor
  · rintro ⟨β, ⟨h1, h2, h3⟩, e⟩
    refine ⟨by rw [e]; exact ZFSet.isOrdinal_toZFSet β, ?_, fun g γ hγ k => ?_⟩
    · change β₀.toZFSet ∈ (v 0).1
      rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr h1
    · rw [e] at hγ k
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγ
      exact h3 g.1 g.2 o ho k
  · rintro ⟨h1, h2, h3⟩
    have e := h1.toZFSet_rank_eq
    have h2 : β₀.toZFSet ∈ (v 0).1 := h2
    rw [← e] at h2
    refine ⟨_, ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp h2, (ord_mem (V := V) _ _).mp (e.symm ▸ (v 0).2), fun g hg γ hγ k => ?_⟩, e.symm⟩
    exact h3 ⟨g, hg⟩ γ.toZFSet (by rw [← e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ) (by rw [← e]; exact k)

/-- **Correctness**: the cardinals of L_δ[V] between β₀ and δ are cardinals. -/
def Correct (V : Set ZFSet.{u}) (δ β₀ : Ordinal.{u}) : Prop := ∀ β, β₀ < β → β < δ → LC V δ β → β.card.ord = β

include hE in
/-- **The condition on order types.** The cardinals of L_δ[V] above β₀ < δ have order type κ and no bound below δ. -/
theorem card_cofK (acc : Acc V (typeLT A)) {β₀ : Ordinal.{u}} (h₀ : β₀ < typeLT A) {h : Iio c → Ordinal.{u}} (mh : StrictMono h) (rh : range h = MCard A V β₀)
    (ub : ∀ b < typeLT A, ∃ x, b ≤ h x) : CofK c V :=
  enum_cofK mh hE acc (ds_card h₀) (fun x => (rh ▸ mem_range_self x : h x ∈ MCard A V β₀).2.1) rh ub

include hE H in
theorem kap_lim : Order.IsSuccLimit (place c) := by
  refine ⟨fun m => ?_, fun a h => ?_⟩
  · have M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
    obtain ⟨x⟩ := Filter.nonempty_of_neBot M.D
    exact m.not_lt (place_lt.mpr x.2)
  · exact absurd (Cert.kap_succ hE H h.lt) (by rw [h.succ_eq]; exact lt_irrefl _)

include hE H in
/-- **The κ-th cardinal above ℵ_α.** If L_δ[V] is correct about cardinals between ℵ_α and δ = ℵ_{α+κ}, a nondecreasing unbounded function κ → δ is definable over it. -/
theorem aleph_cofK {α : Ordinal.{u}} (e : typeLT A = (ℵ_ (α + place c)).ord) (cor : Correct V (typeLT A) (ℵ_ α).ord) : CofK c V := by
  have L := kap_lim hE H
  have ωκ : ω ≤ place c := omega0_le_of_isSuccLimit L
  have acc : Acc V (typeLT A) := by
    rw [e]
    refine acc_card ((normalAt_iff hE).mp H).1 (aleph0_lt_aleph.mpr (L.bot_lt.trans_le le_add_self)) ?_
    exact e ▸ typein_lt_type (α := A) (· < ·) c
  have lt {i j : Ordinal.{u}} : (ℵ_ i).ord < (ℵ_ j).ord ↔ i < j := ord_lt_ord.trans aleph_lt_aleph
  have one (x : Iio c) : 1 + place x.1 < place c := by
    have := (add_lt_add_iff_left (1 : Ordinal.{u})).mpr (place_lt.mpr x.2 : place x.1 < place c)
    rwa [one_add_of_omega0_le ωκ] at this
  refine card_cofK hE acc (β₀ := (ℵ_ α).ord) (by rw [e, lt]; exact lt_add_of_pos_right _ L.bot_lt) (h := fun x => (ℵ_ (α + (1 + place x.1))).ord) (fun x y l => ?_) ?_ fun b hb => ?_
  · exact lt.mpr ((add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mpr (place_lt.mpr l)))
  · ext β
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨lt.mpr (lt_add_of_pos_right _ (zero_lt_one.trans_le le_self_add)), ?_, lc_of_card (by rw [card_ord])⟩
      rw [e]; exact lt.mpr ((add_lt_add_iff_left _).mpr (one x))
    · rintro ⟨h1, h2, h3⟩
      have hβ := cor β h1 h2 h3
      have inf : ℵ₀ ≤ β.card := ord_le_ord.mp (by rw [hβ]; exact (ord_le_ord.mpr (aleph0_le_aleph α)).trans h1.le)
      obtain ⟨i, hi⟩ := mem_range_aleph_iff.mpr inf
      rw [← hβ, ← hi] at h1 h2
      rw [e] at h2
      have h1 := lt.mp h1
      have h2 := lt.mp h2
      obtain ⟨j, rfl⟩ := exists_add_of_le h1.le
      have hj : j < place c := (add_lt_add_iff_left _).mp h2
      have j0 : 1 ≤ j := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun z => by rw [z, add_zero] at h1; exact lt_irrefl _ h1)
      obtain ⟨k, rfl⟩ := exists_add_of_le j0
      obtain ⟨x, hx⟩ := below (c := c) (le_add_self.trans_lt hj)
      exact ⟨x, by change (ℵ_ (α + (1 + place x.1))).ord = β; rw [hx, hi, hβ]⟩
  · have hb : b.card < ℵ_ (α + place c) := lt_ord.mp (hb.trans_eq e)
    obtain ⟨a, ha, k⟩ := (isNormal_aleph.lt_iff_exists_lt (isSuccLimit_add α L)).mp hb
    obtain ⟨j, hj, l⟩ := (Ordinal.lt_add_iff L.bot_lt.ne').mp ha
    obtain ⟨x, rfl⟩ := below hj
    exact ⟨x, (lt_ord.mpr (k.trans_le (aleph_le_aleph.mpr (l.trans ((add_le_add_iff_left _).mpr le_add_self))))).le⟩


include hE H in
/-- **Failure at the κ-th cardinal above ℵ_α**, if L_δ[V] is correct about cardinals between ℵ_α and δ: no Łoś theorem along any I ≠ ∅, and M → M_I is not elementary. -/
theorem aleph_fails {α : Ordinal.{u}} (e : typeLT A = (ℵ_ (α + place c)).ord) (cor : Correct V (typeLT A) (ℵ_ α).ord) (I : Type u) [LinearOrder I] [Nonempty I] :
    ¬ LosAll hE H I ∧ ¬ CstElem hE H I :=
  have k := aleph_cofK hE H e cor
  ⟨fun L => cofK_not_unif hE H k I ((los_all_iff hE H).mp L), cofK_not_elem hE H k I⟩

end Card

/-! ### Every set is in some L_d[V] -/

/-- **If every set is in some L_d[V]**, then L_δ[V] is correct about cardinals, for each cardinal δ > κ. -/
theorem correct_all {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (all : ∀ x : ZFSet.{u}, ∃ d, x ∈ Lev V d) {μ : Cardinal.{u}} (h : ℵ₀ < μ) (κμ : κ < μ.ord)
    (β₀ : Ordinal.{u}) : Correct V μ.ord β₀ := by
  intro β _ hβ k
  by_contra ne
  have l : β.card.ord < β := lt_of_le_of_ne (ord_card_le β) ne
  let γ := β.card.ord
  obtain ⟨f⟩ : Nonempty (β.ToType ≃ γ.ToType) := Cardinal.eq.mp (by rw [mk_toType, mk_toType, card_ord])
  let nb (x : β.ToType) : Ordinal.{u} := typein (α := β.ToType) (· < ·) x
  let nc (y : γ.ToType) : Ordinal.{u} := typein (α := γ.ToType) (· < ·) y
  have hb (x) : nb x < β := (typein_lt_type (α := β.ToType) (· < ·) x).trans_eq (type_toType β)
  have hc (y) : nc y < γ := (typein_lt_type (α := γ.ToType) (· < ·) y).trans_eq (type_toType γ)
  let g : ZFSet.{u} := ZFSet.range fun x : β.ToType => ZFSet.pair (nb x).toZFSet (nc (f x)).toZFSet
  have kg (z) : z ∈ g ↔ ∃ x, ZFSet.pair (nb x).toZFSet (nc (f x)).toZFSet = z := ZFSet.mem_range
  obtain ⟨E, hE⟩ := all g
  have ωμ : ω < μ.ord := by rw [← ord_aleph0]; exact ord_lt_ord.mpr h
  obtain ⟨d, h1, h2, h3⟩ := (ample_card h).lt_closed (max_lt (max_lt hβ κμ) ωμ)
  have βd : β < d := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt h1
  have m := small_part hV (β := d) ((le_max_right _ _).trans h1.le) (((le_max_right _ _).trans (le_max_left _ _)).trans h1.le) hE fun z hz => by
    obtain ⟨x, rfl⟩ := (kg z).mp hz
    exact pair_lim h3.limit ((ord_mem _ _).mpr ((hb x).trans βd)) ((ord_mem _ _).mpr (((hc _).trans l).trans βd))
  refine k g (lev_mono (ord_le_ord.mpr (Order.succ_le_of_lt (lt_ord.mp h2))) m) γ l ⟨fun a ha => ?_, fun a ha a' ha' y hy p p' => ?_⟩
  · obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨x, rfl⟩ := typein_surj (α := β.ToType) (· < ·) (ho.trans_eq (type_toType β).symm)
    exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hc (f x)), (kg _).mpr ⟨x, rfl⟩⟩
  · obtain ⟨x, e⟩ := (kg _).mp p
    obtain ⟨x', e'⟩ := (kg _).mp p'
    obtain ⟨rfl, e2⟩ := ZFSet.pair_injective e
    obtain ⟨rfl, e4⟩ := ZFSet.pair_injective e'
    have : f x = f x' := typein_injective (α := γ.ToType) (· < ·) (Ordinal.toZFSet_injective (e2.trans e4.symm))
    rw [f.injective this]

/-- **In this case there are failing cardinals above each ordinal**: for each α ≥ κ the cardinal δ = ℵ_{α+κ} is one. V is normal at all levels, for example a normal measure on all
subsets of κ. -/
theorem inner_fails {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (H : ∀ δ, NormalAt V κ δ) (κ0 : 0 < κ) (all : ∀ x : ZFSet.{u}, ∃ d, x ∈ Lev V d) {α : Ordinal.{u}} (κα : κ ≤ α) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)),
      place c = κ ∧ typeLT A = (ℵ_ (α + κ)).ord ∧ ∀ (I : Type u) [LinearOrder I] [Nonempty I], ¬ LosAll hE H I ∧ ¬ CstElem hE H I := by
  let μ := ℵ_ (α + κ)
  have tA : typeLT μ.ord.ToType = μ.ord := type_toType _
  have hμ : ℵ₀ < μ := aleph0_lt_aleph.mpr (κ0.trans_le le_add_self)
  have l : κ < μ.ord := (κα.trans_lt (lt_add_of_pos_right _ κ0)).trans_le ((le_omega_self _).trans_eq (ord_aleph _).symm)
  obtain ⟨c, hc⟩ := place_onto (A := μ.ord.ToType) (l.trans_eq tA.symm)
  have hE : Ample (typeLT μ.ord.ToType) := by rw [tA]; exact ample_card hμ
  have H' : NormalAt V (place c) (typeLT μ.ord.ToType) := by rw [hc]; exact H _
  refine ⟨μ.ord.ToType, inferInstance, inferInstance, c, hE, H', hc, tA, fun I _ _ => aleph_fails hE H' (α := α) (by rw [tA, hc]) ?_ I⟩
  rw [tA]
  exact correct_all (H 0).sub all hμ l _

end LogicUnity.CrossRepo.MainCoitPart
