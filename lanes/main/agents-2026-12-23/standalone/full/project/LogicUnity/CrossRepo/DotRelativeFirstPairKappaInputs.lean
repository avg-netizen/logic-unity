-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeFirstPairKappaInputs; 110 of 143 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeFirstPairBoundary
import LogicUnity.CrossRepo.DotRelativeFirstPairSuppliers
import LogicUnity.CrossRepo.RelativeKappaWallRecurrence

/-! # DotRelativeFirstPairKappaInputs

13 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeFirstPairKappaInputs:
`FirstEpsOver`, `addCut`, `base_div_cut`, `fixed_kappa_at_firstEps`, `witness_supply_at_firstEps`,
`hard_wall_supply_at_firstEps`, `long_local_supply_at_firstEps`.
-/

namespace LogicUnity.CrossRepo.DotRelativeFirstPairKappaInputs

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 admissible_epsilon)

open RelativeKappaWallRecurrence

open DotRelativeFirstPairBoundary

open DotRelativeFirstPairSuppliers

open RnCarlson2016Part1Sec2 (AddIndec)

open RnKappaIndex (Min1 Wall IsLh)

open DotWilkenHeight

/-- Arithmetic form of the first epsilon greater than the base. -/
structure FirstEpsOver (ρ d : O) : Prop where
  base : AddIndec ρ
  basePow : ∃ g : O,ρ=(ω:O)^g
  gt : ρ<d
  fixed : (ω:O)^d=d
  first : ∀ e<d,(ω:O)^e=e → e≤ρ

theorem addCut {ρ d : O} (F : FirstEpsOver ρ d) : IsPrincipal (·+·) d :=
  F.fixed ▸ Ordinal.isPrincipal_add_omega0_opow d

theorem cutoffLimit {ρ d : O} (F : FirstEpsOver ρ d) : Order.IsSuccLimit d :=
  F.fixed ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (F.base.pos.trans F.gt)

theorem belowRecurrence {ρ d i : O} (F : FirstEpsOver ρ d) (id : i<d) : BelowRelEps ρ i := by
  intro e ei
  have epow := Ordinal.right_le_opow e Ordinal.one_lt_omega0
  have o : (1:O)≤ρ := Order.one_le_iff_pos.2 F.base.pos
  have mul : (ω:O)^e≤ρ*(ω:O)^e := by
    simpa using (mul_le_mul_left o ((ω:O)^e))
  by_contra! bad
  have fix : (ω:O)^e=e := (mul.trans bad).antisymm epow
  have eρ := F.first e (ei.trans_lt id) fix
  have big := (admissible_epsilon fix).1
  have bigger : e<e*e := by
    simpa using ((Ordinal.isNormal_mul_right (zero_lt_one.trans big)).strictMono big)
  have e2 : e*e≤ρ*e := mul_le_mul_left eρ e
  rw [fix] at bad
  exact bigger.not_ge (e2.trans bad)

theorem product_below {ρ d β : O} (F : FirstEpsOver ρ d) (bd : β<d) :
    ρ*(ω:O)^β<d := by
  obtain ⟨g,rg⟩ := F.basePow
  have gr : g≤ρ := rg.symm ▸ Ordinal.right_le_opow g Ordinal.one_lt_omega0
  rw [rg,←Ordinal.opow_add]
  exact (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
    ((addCut F) (gr.trans_lt F.gt) bd))).trans_eq F.fixed

theorem base_div_cut {ρ d : O} (F : FirstEpsOver ρ d) : ρ∣d := by
  obtain ⟨g,rg⟩ := F.basePow
  have gρ : g≤ρ := rg.symm ▸ Ordinal.right_le_opow g Ordinal.one_lt_omega0
  refine ⟨d,?_⟩
  conv_rhs => rw [rg,←F.fixed,←Ordinal.opow_add]
  rw [(addCut F).add_eq_right (gρ.trans_lt F.gt),F.fixed]

private theorem le_product_pow {ρ β : O} (p : 0<ρ) : β≤ρ*(ω:O)^β := by
  refine (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans ?_
  simpa using (mul_le_mul_left (Order.one_le_iff_pos.2 p) ((ω:O)^β))

theorem exists_kappa_below {ρ d i : O} (F : FirstEpsOver ρ d) (id : i<d) :
    HasRelKappa ρ i := (master_below_relEps F.base i (belowRecurrence F id)).1

theorem fixed_kappa_at_firstEps {ρ d : O} (F : FirstEpsOver ρ d) :
    HasRelKappa ρ d ∧ relKappa ρ d=d := by
  have L := cutoffLimit F
  have all : ∀ i<d,HasRelKappa ρ i := fun i hi=>exists_kappa_below F hi
  have dK := hasRelKappa_limit L all
  refine ⟨dK,le_antisymm ?_ (le_relKappa dK)⟩
  rw [relKappa_limit L all]
  apply Ordinal.iSup_le
  intro i
  let b := i.val+1
  have bd : b<d := L.add_one_lt i.2
  have hb := product_below F bd
  have fixed := relKappa_mul_opow_eq F.base b (belowRecurrence F hb)
  have le := relKappa_mono (exists_kappa_below F hb)
    ((lt_add_one i.val).le.trans (le_product_pow F.base.pos))
  exact (le.trans_eq fixed).trans hb.le

theorem walls_below_firstEps {ρ d i : O} (F : FirstEpsOver ρ d) (id : i<d) :
    relLh ρ (relKappa ρ i)<d := by
  obtain ⟨K,eq⟩ := fixed_kappa_at_firstEps F
  exact (relLh_lt_relKappa_of_lt F.base.pos K id).trans_eq eq

theorem witness_supply_at_firstEps {ρ d : O} (F : FirstEpsOver ρ d) :
    WitnessesCofinal ρ d := by
  intro e ed
  obtain ⟨K,B,W,_,_⟩ := master_below_relEps F.base _ (belowRecurrence F ed)
  obtain ⟨S,cl,mem,mx,H⟩ := W
  exact ⟨_,(le_relKappa K).trans (relKappa_le_relLh F.base.pos B),
    walls_below_firstEps F ed,⟨S,mem,mx,cl,H⟩⟩

/-- Supply finite-chart restart cuts, not just cofinally many roots. -/
theorem hard_wall_supply_at_firstEps {ρ d : O} (F : FirstEpsOver ρ d) :
    DivisibleWallsCofinal ρ d := by
  intro u ud
  let b := u+1
  let i := ρ*(ω:O)^b
  have id : i<d := product_below F ((cutoffLimit F).add_one_lt ud)
  have eb := belowRecurrence F id
  obtain ⟨K,B,_,_,_⟩ := master_below_relEps F.base _ eb
  obtain ⟨K',eq,D,_,W⟩ := relKappa_cell_endpoint F.base K B
  have jd : i+ρ<d := (addCut F) id F.gt
  have Id : ρ∣i+ρ := ⟨(ω:O)^b+1,by rw [mul_add_one]⟩
  have div := (relKappa_dvd_iff F.base _ K').2 Id
  have top := (relKappa_strictMono (fixed_kappa_at_firstEps F).1 jd).trans_eq
    (fixed_kappa_at_firstEps F).2
  exact ⟨_,(lt_add_one u).trans_le ((le_product_pow F.base.pos).trans (le_self_add.trans (le_relKappa K'))),
    top,div,eq.symm ▸ W⟩

/-- Relative components realizing arbitrarily long local blocks cofinally
below the first epsilon, obtained from the exact short second recurrence. -/
theorem long_local_supply_at_firstEps {ρ d : O} (F : FirstEpsOver ρ d) :
    ∀ u<d, ∀ e<d, ∃ c,u<c ∧ ρ∣c ∧ c+e<d ∧ rel1 ρ c (c+e) := by
  intro u ud e ed
  let b := max u e+1
  let i := ρ*(ω:O)^b
  have bd : b<d := (cutoffLimit F).add_one_lt (max_lt ud ed)
  have id : i<d := product_below F bd
  obtain ⟨K,B,_,_,rec⟩ := master_below_relEps F.base _ (belowRecurrence F id)
  obtain ⟨Kb,Bb,_,_,_⟩ := master_below_relEps F.base _ (belowRecurrence F bd)
  let c := relKappa ρ i
  have eu : e≤relLh ρ (relKappa ρ b) :=
    (le_max_right u e).trans ((lt_add_one _).le.trans
      ((le_relKappa Kb).trans (relKappa_le_relLh F.base.pos Bb)))
  have Eq := rec b rfl
  have fit : c+e≤relLh ρ c := (add_le_add_iff_left c).2 eu |>.trans_eq Eq.symm
  refine ⟨c,(le_max_left u e).trans_lt ((lt_add_one _).trans_le
      ((le_product_pow F.base.pos).trans (le_relKappa K))),
      (relKappa_dvd_iff F.base _ K).2 ⟨_,rfl⟩,
      fit.trans_lt (walls_below_firstEps F id),?_⟩
  exact relative_first_between le_self_add fit (relLh_spec F.base.pos B).1

end LogicUnity.CrossRepo.DotRelativeFirstPairKappaInputs
