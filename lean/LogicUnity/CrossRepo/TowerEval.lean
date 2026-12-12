import LogicUnity.CrossRepo.TowerBase

/-! Hereditary evaluation, trailing powers, and addition under epsilon lifts. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

private theorem atomVal_mono : StrictMono (Subtype.val : EpsilonAtom → O) :=
  fun _ _ h => h

private theorem atomVal_fixed (a : EpsilonAtom) : (ω:O)^a.val=a.val := a.property

private theorem code_eq_of_val {t : EpsTerm EpsilonAtom} {x : O}
    (tv : t.Valid Subtype.val) (tx : t.val Subtype.val=x) : EpsTerm.code x=t :=
  (EpsTerm.compare_valid atomVal_mono atomVal_fixed _ _ (EpsTerm.code_valid x) tv).2.mp
    ((EpsTerm.val_code x).trans tx.symm)

theorem liftEps_trailing {H : EpsilonAtom → O} (hm : StrictMono H)
    (he : ∀ i,(ω:O)^H i=H i) {i : O} (ip : 0 < i) :
    liftEps H (trailingPower i)=trailingPower (liftEps H i) := by
  let t := EpsTerm.code i
  have tv := EpsTerm.code_valid i
  have tp : 0<t.val Subtype.val := (EpsTerm.val_code i).symm ▸ ip
  have tH := EpsTerm.transfer_valid atomVal_mono hm atomVal_fixed he t tv
  have tHp : 0<t.val H := EpsTerm.val_pos_of_ne_zero he tH
    (fun h => tp.ne' ((EpsTerm.val_zero_iff atomVal_fixed tv).mpr h))
  obtain ⟨sv, se⟩ := EpsTerm.trailingCode_spec atomVal_fixed t tv tp
  have sc := code_eq_of_val sv (se.trans (congrArg trailingPower (EpsTerm.val_code i)))
  change (EpsTerm.code (trailingPower i)).val H=trailingPower (t.val H)
  rw [sc]
  exact (EpsTerm.trailingCode_spec he t tH tHp).2

private theorem liftEps_eval_support {H : EpsilonAtom → O}
    {ι : Type*} [DecidableEq ι] {f g : ι → O} (fe : ∀ j,(ω:O)^f j=f j)
    (t : EpsTerm ι) (tv : t.Valid f)
    (agree : ∀ j ∈ t.support, g j=H ⟨f j,fe j⟩) : t.val g=liftEps H (t.val f) := by
  induction t with
  | zero =>
    have eq := code_eq_of_val (t:=.zero) trivial (rfl : (0:O)=0)
    simp only [EpsTerm.val,liftEps,eq]
  | eps j =>
    have eq := EpsTerm.code_eps ⟨f j,fe j⟩
    change g j=(EpsTerm.code (f j)).val H
    rw [eq]
    exact agree j (Finset.mem_singleton_self _)
  | node e n s eh sh =>
    let E := EpsTerm.code (e.val f)
    let S := EpsTerm.code (s.val f)
    have ev := EpsTerm.code_valid (e.val f)
    have sv := EpsTerm.code_valid (s.val f)
    have eq : EpsTerm.code ((EpsTerm.node e n s).val f)=.node E n S := by
      apply code_eq_of_val
      · refine ⟨ev,sv,tv.2.2.1,?_,?_⟩
        · simpa only [E,S,EpsTerm.val_code] using tv.2.2.2.1
        · rintro ⟨ea,n1,s0⟩
          have ef := (EpsTerm.isAtom_iff_epsilon atomVal_fixed E ev).mp ea
          have ea' := (EpsTerm.isAtom_iff_epsilon fe e tv.1).mpr
            (by simpa only [E,EpsTerm.val_code] using ef)
          have sz : s.val f=0 :=
            (EpsTerm.val_code (s.val f)).symm.trans ((EpsTerm.val_zero_iff atomVal_fixed sv).mpr s0)
          exact tv.2.2.2.2 ⟨ea',n1,(EpsTerm.val_zero_iff fe tv.2.1).mp sz⟩
      · simp only [EpsTerm.val,E,S,EpsTerm.val_code]
    rw [liftEps,eq,EpsTerm.val,EpsTerm.val,
      eh tv.1 (fun j hj => agree j (Finset.mem_union_left _ hj)),
      sh tv.2.1 (fun j hj => agree j (Finset.mem_union_right _ hj))]
    rfl

theorem liftEps_eval {H : EpsilonAtom → O} (_hm : StrictMono H)
    (_he : ∀ i,(ω:O)^H i=H i) {ι : Type*} [LinearOrder ι]
    {f g : ι → O} {r : O} {t : EpsTerm ι} (_fm : StrictMono f)
    (fe : ∀ j,(ω:O)^f j=f j) (tv : t.Valid f)
    (low : ∀ j, f j≤r → g j=H ⟨f j,fe j⟩) (sm : ∀ j ∈ t.support, f j≤r) :
    t.val g=liftEps H (t.val f) :=
  liftEps_eval_support fe t tv (fun j hj => low j (sm j hj))

theorem liftEps_add {H : EpsilonAtom → O} (hm : StrictMono H)
    (he : ∀ i,(ω:O)^H i=H i) (x y : O) :
    liftEps H (x+y)=liftEps H x+liftEps H y := by
  have valid (z : O) :=
    EpsTerm.transfer_valid atomVal_mono hm atomVal_fixed he _ (EpsTerm.code_valid z)
  exact ((EpsTerm.sum_eq_transport atomVal_mono hm atomVal_fixed he
    (EpsTerm.code x) (EpsTerm.code y) (EpsTerm.code (x+y))
    (EpsTerm.code_valid x) (EpsTerm.code_valid y) (EpsTerm.code_valid (x+y))
    (valid x) (valid y) (valid (x+y))).mp (by simp only [EpsTerm.val_code])).symm

end LogicUnity.CrossRepo
