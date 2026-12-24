import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldTail
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldDiag
import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapLevel
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndMain

/-!
# Two structures on κ ≤ κ': any lengths, and lengths from κ⁺ on

`subsets_compare`: ω·δ = δ and ω·δ' = δ', V is normal on κ in L_δ[V] and V' on κ' in L_δ'[V'], the iterates are well-founded. **One of the two structures has all subsets of min(κ, κ') of the other one.**

`two_plus`: κ ≤ κ', the lengths are at least κ⁺ of L[V] and κ'⁺ of L[V'] (`Bnd.plus`). **Then V' is a stage of the iteration of V**: κ' = κ_a for some a, and V_a and V' have the same levels, the same subsets
of κ' and the same large sets at all lengths. The bound (2^θ)⁺ of `level_two_kappas` is on the auxiliary orders only; nothing is assumed on the given lengths beyond κ⁺, κ'⁺ of the inner models.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Low
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Dir Dir.Cld Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Min
open Dir.Cld.Stages
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- Along the empty order nothing happens. -/
theorem col_empty (I : Type u) [LinearOrder I] [IsEmpty I] [WfI hE H I] (x : Lev V (typeLT A)) : ((col hE H I).e (cst hE H I x)).1 = x.1 := by
  let i : Iso (levZ V (typeLT A)) (dS hE.lims H I) := ⟨Equiv.ofBijective _ (Cld.cst_bijective hE H I), fun x y => (Cld.cst_sat hE H (.mem 0 1 : Fm 2) ![x, y]).symm,
    fun x => (Cld.cst_sat hE H (.big 0 : Fm 1) ![x]).symm⟩
  exact Stg.iso_id (i.trans (col hE H I)) x

variable {W : Type u} [LinearOrder W] [WellFoundedLT W] [wf : ∀ a : W, WfI hE H (Iio a)]

/-- The first critical point is κ. -/
theorem kp_min {a : W} (h : IsMin a) : kp hE H a = place c := by
  have : IsEmpty (Iio a) := ⟨fun i => h.not_lt i.2⟩
  have e := col_empty hE H (Iio a) (Cld.kp V c)
  rw [show cst hE H (Iio a) (Cld.kp V c) = kap hE H _ from rfl, col_k] at e
  exact Ordinal.toZFSet_injective e

/-- **Each stage has the subsets of κ of L_δ[V].** -/
theorem sub_stage (b : W) {y : ZFSet.{u}} (hy : y ⊆ (place c).toZFSet) : y ∈ Lev V (typeLT A) ↔ y ∈ Lev (vv hE H b) (dl hE H b) := by
  obtain ⟨a, -, mn⟩ := (wellFounded_lt (α := W)).has_min univ ⟨b, trivial⟩
  have ab : a ≤ b := not_lt.mp (mn b trivial)
  have m : IsMin a := fun x _ => not_lt.mp (mn x trivial)
  have : IsEmpty (Iio a) := ⟨fun i => m.not_lt i.2⟩
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (sub_iff hE H ab (by rw [kp_min hE H m]; exact hy))
  · have e := col_empty hE H (Iio a) ⟨y, h⟩
    rw [← show _ = y from e]; exact ((col hE H (Iio a)).e _).2
  · obtain ⟨q, hq⟩ := exists_col hE H ⟨y, h⟩
    obtain ⟨x, rfl⟩ := (Cld.cst_bijective hE H (Iio a)).2 q
    have e := (col_empty hE H (Iio a) x).symm.trans (congrArg Subtype.val hq)
    rw [← show x.1 = y from e]; exact x.2
end Min

section Two
open Dir.Cld.Stages
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Omc (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))

/-- **The subsets of κ are comparable**, for ω·δ = δ and ω·δ' = δ'. -/
theorem subsets_compare {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ) [∀ a : Stage θ, WfI hE H (Iio a)] [∀ a : Stage θ, WfI hE' H' (Iio a)] :
    (∀ y, y ⊆ (place c).toZFSet → y ⊆ (place c').toZFSet → y ∈ Lev V (typeLT A) → y ∈ Lev V' (typeLT B)) ∨
      ∀ y, y ⊆ (place c).toZFSet → y ⊆ (place c').toZFSet → y ∈ Lev V' (typeLT B) → y ∈ Lev V (typeLT A) := by
  obtain ⟨C, cl, k⟩ := agree_club hE H hE' H' r h hA hB
  obtain ⟨⟨l, hl⟩, kl, -⟩ := cl.2.2 ⟨0, (isSuccLimit_ord h.le).bot_lt⟩
  obtain ⟨a, rfl⟩ := Stg.pl_onto hl
  have lv := (k a kl).2.2.2
  rcases le_total (dl hE H a) (dl hE' H' a) with le | le
  · refine .inl fun y h1 h2 hy => (sub_stage hE' H' a h2).mpr (lev_mono le ?_)
    rw [← lv _ le_rfl le]; exact (sub_stage hE H a h1).mp hy
  · refine .inr fun y h1 h2 hy => (sub_stage hE H a h1).mpr (lev_mono le ?_)
    rw [lv _ le le_rfl]; exact (sub_stage hE' H' a h2).mp hy
end Two

/-- **κ ≤ κ', lengths from κ⁺ of L[V] and κ'⁺ of L[V'] on.** -/
theorem two_plus {κ κ' d d' : Ordinal.{u}} {V V' : Set ZFSet.{u}} (hc : Closed κ) (hc' : Closed κ') (κκ : κ ≤ κ')
    (H : NormalAt V κ d) (l : Bnd.plus V κ ≤ d) (h0 : 0 < d) (H' : NormalAt V' κ' d') (l' : Bnd.plus V' κ' ≤ d') (h0' : 0 < d')
    {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (hE : Ample (typeLT A)) (ec : place c = κ) {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} (hE' : Ample (typeLT B)) (ec' : place c' = κ')
    {θ : Cardinal.{u}} (eθ : θ = Order.succ (2 ^ #(Iio c'))) (hA : (Order.succ (2 ^ θ : Cardinal.{u})).ord ≤ typeLT A) (hB : (Order.succ (2 ^ θ : Cardinal.{u})).ord ≤ typeLT B) :
    ∃ (HA : NormalAt V (place c) (typeLT A)) (_ : ∀ a : Stage θ, WellFoundedLT (Stg.OI hE HA (Iio a))) (a : Stage θ), Stg.kp hE HA a = κ' ∧ Stg.Same κ' (Stg.vv hE HA a) V' (Stg.dl hE HA a) (typeLT B) := by
  subst ec; subst ec'
  have big (δ : Ordinal.{u}) : ∃ μ : Cardinal.{u}, μ.IsRegular ∧ δ ≤ μ.ord := ⟨Order.succ (max δ.card ℵ₀), isRegular_succ (le_max_right _ _),
    (lt_ord.mpr ((le_max_left _ _).trans_lt (Order.lt_succ _))).le⟩
  obtain ⟨μ, r, le⟩ := big (typeLT A)
  obtain ⟨μ', r', le'⟩ := big (typeLT B)
  have n (δ) := Bnd.normal_plus hc H l h0 δ
  have n' (δ) := Bnd.normal_plus hc' H' l' h0' δ
  exact ⟨n _, Stg.level_two_kappas hE (n _) r le (n _) hE' (n' _) r' le' (n' _) eθ κκ hA hB⟩

end LogicUnity.CrossRepo.MainCoitPart.Low
