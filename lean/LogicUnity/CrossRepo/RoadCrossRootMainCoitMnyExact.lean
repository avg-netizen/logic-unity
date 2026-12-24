import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyMore
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndMain

/-!
# The number is exact for families of this kind

U is a normal measure on all subsets of κ, V = `fam U`, μ = `plusL V κ`.
* `plus_same`: μ is also the ordinal `Bnd.plus V κ` of the modules `RoadCrossRootMainCoitBnd*`.
* `subsets_card`: L[V] has at most |μ| subsets of κ (all are in L_μ[V], `Bnd.small_plus`).
* `family_card`: **a family as in `disagree_plus`, over any linear order I, has at most |μ| members.** By `disagree_plus` there is one with |μ| members. So more than |μ| levels, any two in disagreement, cannot be found by this kind of witnesses y i ∈ L[V].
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

/-- A partial function in L[V] from κ onto i > 0 can be made total. -/
theorem onto_total {V : Set ZFSet.{u}} {κ i E : Ordinal.{u}} {f : ZFSet.{u}} (hf : f ∈ Lev V E) (f1 : ∀ a y y', ZFSet.pair a y ∈ f → ZFSet.pair a y' ∈ f → y = y')
    (f2 : ∀ j < i, ∃ a < κ, ZFSet.pair a.toZFSet j.toZFSet ∈ f) (i0 : 0 < i) : OntoL V κ i := by
  classical
  obtain ⟨b, L, Eb, mb⟩ := exists_above E (max i κ)
  have ib := (le_max_left _ _).trans_lt mb
  have κb := (le_max_right _ _).trans_lt mb
  have t := lev_transitive (V := V) b
  let S := Lev V b
  have mκ : κ.toZFSet ∈ S := (ord_mem _ _).mpr κb
  have mi : i.toZFSet ∈ S := (ord_mem _ _).mpr ib
  have mf := lev_mono Eb.le hf
  have m0 : (∅ : ZFSet.{u}) ∈ S := by simpa using (ord_mem (V := V) b 0).mpr L.bot_lt
  obtain ⟨h, hh, eh⟩ := Dl.cut (V := V) (a := b) (Q := fun w => ∃ a l : S, a.1 ∈ κ.toZFSet ∧ l.1 ∈ i.toZFSet ∧ w = ZFSet.pair a.1 l.1 ∧ (ZFSet.pair a.1 l.1 ∈ f ∨ l.1 = ∅ ∧ ¬ ∃ l' : S, l'.1 ∈ i.toZFSet ∧ ZFSet.pair a.1 l'.1 ∈ f))
    (Df.ex (Q := fun (v : Fin 1 → S) (a : S) => ∃ l : S, a.1 ∈ κ.toZFSet ∧ l.1 ∈ i.toZFSet ∧ (v 0).1 = ZFSet.pair a.1 l.1 ∧ (ZFSet.pair a.1 l.1 ∈ f ∨ l.1 = ∅ ∧ ¬ ∃ l' : S, l'.1 ∈ i.toZFSet ∧ ZFSet.pair a.1 l'.1 ∈ f))
      (Df.ex (Q := fun (v : Fin 2 → S) (l : S) => (v 1).1 ∈ κ.toZFSet ∧ l.1 ∈ i.toZFSet ∧ (v 0).1 = ZFSet.pair (v 1).1 l.1 ∧ (ZFSet.pair (v 1).1 l.1 ∈ f ∨ l.1 = ∅ ∧ ¬ ∃ l' : S, l'.1 ∈ i.toZFSet ∧ ZFSet.pair (v 1).1 l'.1 ∈ f))
        ((Dl.memc mκ 1).and ((Dl.memc mi 2).and ((Dl.pair t 0 1 2).and ((Dl.atc t mf 1 2).or ((Dl.eqc m0 2).and (Df.not (Df.ex (Q := fun (v : Fin 3 → S) (l' : S) => l'.1 ∈ i.toZFSet ∧ ZFSet.pair (v 1).1 l'.1 ∈ f) ((Dl.memc mi 3).and (Dl.atc t mf 1 3)))))))))))
  have key {a j : Ordinal.{u}} (ha : a < κ) (hj : j < i) : ZFSet.pair a.toZFSet j.toZFSet ∈ h ↔ ZFSet.pair a.toZFSet j.toZFSet ∈ f ∨ j = 0 ∧ ¬ ∃ l < i, ZFSet.pair a.toZFSet l.toZFSet ∈ f := by
    have ma : a.toZFSet ∈ S := (ord_mem _ _).mpr (ha.trans κb)
    have mj : j.toZFSet ∈ S := (ord_mem _ _).mpr (hj.trans ib)
    have e2 : (∃ l' : S, l'.1 ∈ i.toZFSet ∧ ZFSet.pair a.toZFSet l'.1 ∈ f) ↔ ∃ l < i, ZFSet.pair a.toZFSet l.toZFSet ∈ f := by
      constructor
      · rintro ⟨l', h1, h2⟩; obtain ⟨l, hl, e⟩ := Ordinal.mem_toZFSet_iff.mp h1; exact ⟨l, hl, e ▸ h2⟩
      · rintro ⟨l, hl, h2⟩; exact ⟨⟨_, (ord_mem _ _).mpr (hl.trans ib)⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hl, h2⟩
    have e3 : j.toZFSet = ∅ ↔ j = 0 := by rw [← Ordinal.toZFSet_zero]; exact Ordinal.toZFSet_injective.eq_iff
    rw [eh]
    constructor
    · rintro ⟨-, a', l', -, -, e, h⟩
      obtain ⟨q1, q2⟩ := pair_iff.mp e
      rw [← q1, ← q2, e2, e3] at h; exact h
    · intro h
      exact ⟨pair_lim L ma mj, ⟨_, ma⟩, ⟨_, mj⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr hj, rfl, by rw [e2, e3]; exact h⟩
  refine ⟨_, h, hh, fun w hw => ?_, fun a ha => ?_, fun j hj => ?_⟩
  · obtain ⟨-, a, l, h1, h2, h3, -⟩ := (eh w).mp hw
    obtain ⟨a', ha, e1⟩ := Ordinal.mem_toZFSet_iff.mp h1
    obtain ⟨l', hl, e2⟩ := Ordinal.mem_toZFSet_iff.mp h2
    exact ⟨a', ha, l', hl, by rw [h3, e1, e2]⟩
  · by_cases q : ∃ l < i, ZFSet.pair a.toZFSet l.toZFSet ∈ f
    · obtain ⟨l, hl, k⟩ := q
      refine ⟨l, ⟨hl, (key ha hl).mpr (.inl k)⟩, fun j ⟨hj, k'⟩ => ?_⟩
      rcases (key ha hj).mp k' with k' | ⟨-, k'⟩
      · exact Ordinal.toZFSet_injective (f1 _ _ _ k' k)
      · exact absurd ⟨l, hl, k⟩ k'
    · refine ⟨0, ⟨i0, (key ha i0).mpr (.inr ⟨rfl, q⟩)⟩, fun j ⟨hj, k⟩ => ?_⟩
      rcases (key ha hj).mp k with k | ⟨k, -⟩
      · exact absurd ⟨j, hj, k⟩ q
      · exact k
  · obtain ⟨a, ha, k⟩ := f2 j hj; exact ⟨a, ha, (key ha hj).mpr (.inl k)⟩

/-- **The two definitions of κ⁺ of L[V] agree.** -/
theorem plus_same {V : Set ZFSet.{u}} {κ : Ordinal.{u}} : plusL V κ = Bnd.plus V κ := by
  refine le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_)
  · obtain ⟨E, h, hh, -, p2, p3⟩ := exists_ptl l
    refine lt_irrefl _ (Bnd.onto_iff (V := V) (κ := κ) (e := Bnd.plus V κ) |>.mp ⟨E, h, hh, p2, ?_⟩)
    rintro _ ⟨j, hj, rfl⟩; exact p3 j hj
  · obtain ⟨E, f, hf, f1, f2⟩ := Bnd.onto_iff.mpr l
    exact not_onto_plus (onto_total hf f1 (fun j hj => f2 _ ⟨j, hj, rfl⟩) (bot_le.trans_lt kap_lt_plus))

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- **L[V] has at most |κ⁺ of L[V]| subsets of κ.** -/
theorem subsets_card : #{y : ZFSet.{u} | y ⊆ (typeLT Ω).toZFSet ∧ ∃ E, y ∈ Lev (fam U) E} ≤ Cardinal.lift.{u+1} (plusL (fam U) (typeLT Ω)).card := by
  have sub : {y : ZFSet.{u} | y ⊆ (typeLT Ω).toZFSet ∧ ∃ E, y ∈ Lev (fam U) E} ⊆ Lev (fam U) (plusL (fam U) (typeLT Ω)) := by
    rintro y ⟨h, E, hy⟩
    obtain ⟨d, hd, k⟩ := Bnd.small_plus (Bnd.fam_topd U) (Bnd.fam_closed U) hy (kap_sub U h)
    exact lev_mono (by rw [plus_same]; exact hd.le) k
  refine (Cardinal.mk_le_mk_of_subset sub).trans ((lev_card _ _).trans (max_le ?_ le_rfl))
  have : ℵ₀ ≤ (plusL (fam U) (typeLT Ω)).card := by simpa using Ordinal.card_le_card ((om_kap U).le.trans kap_lt_plus.le)
  simpa using Cardinal.lift_le.{u+1}.mpr this

/-- **The upper bound for families.** -/
theorem family_card {I : Type v} [LinearOrder I] {W : I → Set ZFSet.{u}} {d : I → Ordinal.{u}} {y : I → ZFSet.{u}} (h1 : ∀ i, Bad U (W i) (d i) (y i)) (h2 : ∀ i j, i < j → Dgr (W i) (d i) (W j) (d j) (y i)) :
    Cardinal.lift.{u+1} #I ≤ Cardinal.lift.{max v (u+1)} (plusL (fam U) (typeLT Ω)).card := by
  obtain ⟨inj, h⟩ := family_inj U h1 h2
  have := Cardinal.mk_le_of_injective (f := fun i : ULift.{u+1} I => (ULift.up ⟨y i.down, h i.down⟩ : ULift.{v} {y : ZFSet.{u} | y ⊆ (typeLT Ω).toZFSet ∧ ∃ E, y ∈ Lev (fam U) E})) fun i j e =>
    ULift.ext _ _ (inj (congrArg Subtype.val (congrArg ULift.down e)))
  rw [Cardinal.mk_uLift, Cardinal.mk_uLift] at this
  refine this.trans ((Cardinal.lift_le.{v}.mpr (subsets_card U)).trans_eq ?_)
  rw [Cardinal.lift_lift]

end Main
end Mny
end LogicUnity.CrossRepo.MainCoitPart
