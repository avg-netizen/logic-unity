-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeLocalCompletion; 106 of 125 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeResidueRigidity
import LogicUnity.CrossRepo.RelativeOrderReductionExpand

/-! # DotRelativeLocalCompletion

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeLocalCompletion:
`WallSupply`, `extended_rootWitness`, `RelLocalRigid`, `relative_finite_local_completion`.
-/

namespace LogicUnity.CrossRepo.DotRelativeLocalCompletion

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_refl)

open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift

open RelativeKappaWallRecurrence RelativeRowTwoLaws RelativeRowTwoSkeleton RelativeRowTwoReach

open RelativeOrderReductionChart RelativeOrderReductionExpand DotRelativeResidueRigidity

def WallSupply (ρ α : O) : Prop :=
  ∀ i<α, RelWitnessed ρ (relLh ρ (relKappa ρ i))

theorem extended_rootWitness {ρ α r : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (rK : r<relKappa ρ α) :
    ∃ S : Finset O, r∈S ∧ RootWitness ρ (relKappa ρ (ridx ρ r)) (relLh ρ (relKappa ρ (ridx ρ r))) S := by
  have ri := ridx_lt_of_lt_relKappa C.p C.hk rK
  have B := boundedReach_of_lt_hasRelKappa C.hk ri
  have R := relLh_spec C.p B
  obtain ⟨S,M⟩ := rootWitness_of_wall C.p (relKappa_min1 (ridx_has C.p r)) R (W _ ri)
  let U : Finset O := {r,fOp ρ 0 r}
  have RW : r≤relLh ρ (relKappa ρ (ridx ρ r)) := R.2 (rel1_relKappa_ridx C.p r)
  refine ⟨S∪U,Finset.mem_union_right _ (by simp [U]),⟨?_,Finset.mem_union_left _ M.root_mem,?_,?_⟩⟩
  · rw [Finset.coe_union]; exact lemma_2_2_4_union M.closed (floor_pair_closed C.p r)
  · intro t tm
    rcases Finset.mem_union.1 tm with tm|tm
    · exact M.high t tm
    · rcases (show t=r ∨ t=fOp ρ 0 r by simpa [U] using tm) with rfl|rfl
      · exact RW
      · exact (fOp_zero_le _ _).trans RW
  · intro f F
    exact M.rigid f (restrict_cover F (fun _ z=>Finset.mem_union_left _ z) M.closed)

structure RelLocalRigid (ρ ν k : O) (Z X : Finset O) : Prop where
  closed : IsRhoClosed ρ (↑Z:Set O)
  base : ν∈Z
  contain : X⊆Z
  pin_in : ∀ x∈X, pin ν k x∈Z
  fixedIndex : ∀ f : O→O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Z:Set O) f →
    (∀ x∈X,k∣f (pin ν k x)) →
    ∀ x∈X, f (pin ν k x)+relKappa ρ (ridx ρ (DotWilkenHeight.rem ν k x))≤f x

theorem wall_support_below_chart {ρ α ν b x t : O} (C : ChartHyp ρ α)
    (vx : ν≤x) (xb : x<rchart ρ α ν b)
    (T : t≤relLh ρ (relKappa ρ (ridx ρ (DotWilkenHeight.rem ν (relKappa ρ α) x)))) :
    pin ν (relKappa ρ α) x+t<rchart ρ α ν b := by
  let k := relKappa ρ α
  let s := slot ν k x
  let r := DotWilkenHeight.rem ν k x
  let β := b%α
  have kp := kappa_pos C.hk C.ap
  have rk : r<k := rem_lt kp
  have βa : β<α := Ordinal.mod_lt _ C.ap.ne'
  have kβk : relKappa ρ β<k := relKappa_strictMono C.hk βa
  have ix : ridx ρ r<α := ridx_lt_of_lt_relKappa C.p C.hk rk
  have tk : t<k := T.trans_lt (relLh_lt_relKappa_of_lt C.p C.hk ix)
  have split : ν+k*s+r=x := slot_split vx
  have cut : rchart ρ α ν b=ν+k*(b/α)+relKappa ρ β := rfl
  rw [←split,cut] at xb
  rw [cut]
  change ν+k*s+t < ν+k*(b/α)+relKappa ρ β
  apply (lex_lt kp tk kβk).2
  rcases (lex_lt kp rk kβk).1 xb with e|⟨e,rβ⟩
  · exact .inl e
  · have l := ridx_lt_of_lt_relKappa C.p (hasRelKappa_of_lt C.hk βa) rβ
    exact .inr ⟨e,T.trans_lt (relLh_lt_relKappa_of_lt C.p (hasRelKappa_of_lt C.hk βa) l)⟩

/-- Insert only witnesses that remain below the actual cut. If an input
is in the last partial cell, its row-one wall remains strictly before
the chart's minimal point at the cut. -/
theorem relative_finite_local_completion {ρ α ν b : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (vd : relKappa ρ α∣ν) {X : Finset O}
    (range : ∀ x∈X,ν≤x ∧ x<rchart ρ α ν b) (bv : ν<rchart ρ α ν b) :
    ∃ Z : Finset O, RelLocalRigid ρ ν (relKappa ρ α) Z X ∧
      ∀ z∈Z,ν≤z ∧ z<rchart ρ α ν b := by
  classical
  let k := relKappa ρ α
  let r (x : O) := DotWilkenHeight.rem ν k x
  have kp := kappa_pos C.hk C.ap
  let S (x : O) : Finset O := Classical.choose (extended_rootWitness C W (r:=r x) (rem_lt kp))
  have P (x : O) := Classical.choose_spec (extended_rootWitness C W (r:=r x) (rem_lt kp))
  let Y (x : O) : Finset O := insert (pin ν k x) ((S x).image (pin ν k x+·))
  let Z : Finset O := insert ν (X.biUnion Y)
  have SZ (x : O) (xm : x∈X) : Y x⊆Z :=
    fun _ t=>Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x,xm,t⟩)
  have zX (x : O) (xm : x∈X) : x∈Z := SZ x xm (Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨r x,(P x).1,slot_split (range x xm).1⟩))
  have zP (x : O) (xm : x∈X) : pin ν k x∈Z := SZ x xm (Finset.mem_insert_self _ _)
  have YC (x : O) : IsRhoClosed ρ (↑(Y x):Set O) :=
    shifted_witness_closed C.p (C.rk.trans (pin_dvd vd)) (P x).2.closed
  refine ⟨Z,⟨?_,Finset.mem_insert_self _ _,zX,zP,?_⟩,?_⟩
  · apply (lemma_2_2_3_f0 C.p).2
    intro z zm
    rcases Finset.mem_insert.1 zm with rfl|zm
    · rw [(fOp_zero_eq_self_iff_dvd C.p).2 (C.rk.trans vd)]
      exact Finset.mem_insert_self _ _
    · obtain ⟨x,xm,zt⟩ := Finset.mem_biUnion.1 zm
      exact SZ x xm ((lemma_2_2_3_f0 C.p).1 (YC x) z zt)
  · intro f F D x xm
    have lr := ridx_lt_of_lt_relKappa C.p C.hk (show r x<k from rem_lt kp)
    have B := boundedReach_of_lt_hasRelKappa C.hk lr
    have Wk := relLh_lt_relKappa_of_lt C.p C.hk lr
    have rc := relLh_spec C.p B
    have cc := (relKappa_le_relLh C.p B).trans_lt Wk
    have F' := restrict_cover F (fun _ z=>SZ x xm z) (YC x)
    have e := anchored_residue_rigid C.p kp C.rk C.T C.dvd1 (pin_dvd vd) cc Wk rc (P x).2 F' (D x xm)
    have ge := relKappa_ridx_le C.p (r x)
    have fx := F.2.1.1.monotoneOn (SZ x xm (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (P x).2.root_mem))) (zX x xm)
      (((add_le_add_iff_left (pin ν k x)).2 ge).trans_eq (slot_split (range x xm).1))
    exact e.trans fx
  · intro z zm
    rcases Finset.mem_insert.1 zm with rfl|zm
    · exact ⟨le_rfl,bv⟩
    · obtain ⟨x,xm,zt⟩ := Finset.mem_biUnion.1 zm
      rcases Finset.mem_insert.1 zt with rfl|zt
      · exact ⟨le_self_add, (pin_le (range x xm).1).trans_lt (range x xm).2⟩
      · obtain ⟨t,tm,rfl⟩ := Finset.mem_image.1 zt
        exact ⟨le_self_add.trans le_self_add,wall_support_below_chart C (range x xm).1
          (range x xm).2 ((P x).2.high t tm)⟩

end LogicUnity.CrossRepo.DotRelativeLocalCompletion
