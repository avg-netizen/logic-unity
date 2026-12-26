-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeRigidPalette; 100 of 119 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeLocalCompletion

/-! # DotRelativeRigidPalette

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeRigidPalette:
`Palette`, `exists_palette`, `rectangle_closed`, `relative_rigid_union_rectangle`.
-/

namespace LogicUnity.CrossRepo.DotRelativeRigidPalette

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2)

open RnCarlson2016Part1Sec2 DotWilkenHeight RelativeKappaWallRecurrence RelativeRowTwoLaws

open RelativeRowTwoReach RelativeOrderReductionChart RelativeOrderReductionExpand

open DotRelativeResidueRigidity DotRelativeLocalCompletion

structure Palette (ρ α : O) (R W : Finset O) : Prop where
  zero_mem : 0∈W
  small : ∀ w∈W,w<relKappa ρ α
  closed : IsRhoClosed ρ (↑W:Set O)
  witnesses : ∀ r∈R, ∃ S : Finset O, S⊆W ∧ r∈S ∧
    RootWitness ρ (relKappa ρ (ridx ρ r)) (relLh ρ (relKappa ρ (ridx ρ r))) S

theorem exists_palette {ρ α : O} (C : ChartHyp ρ α) (sup : WallSupply ρ α) {R : Finset O}
    (Rk : ∀ r∈R,r<relKappa ρ α) : ∃ W : Finset O, Palette ρ α R W := by
  classical
  let T (r : O) := if h : r<relKappa ρ α then Classical.choose (extended_rootWitness C sup h) else ∅
  have rSpec (r : O) (rm : r∈R) : r∈T r ∧
      RootWitness ρ (relKappa ρ (ridx ρ r)) (relLh ρ (relKappa ρ (ridx ρ r))) (T r) := by
    simp only [T,dif_pos (Rk r rm)]
    exact Classical.choose_spec (extended_rootWitness C sup (Rk r rm))
  let W : Finset O := insert 0 (R.biUnion T)
  have sub (r : O) (rm : r∈R) : T r⊆W :=
    fun _ z=>Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨r,rm,z⟩)
  refine ⟨W,⟨Finset.mem_insert_self _ _,?_,?_,?_⟩⟩
  · intro x xm
    rcases Finset.mem_insert.1 xm with rfl|xm
    · exact kappa_pos C.hk C.ap
    · obtain ⟨r,rm,z⟩ := Finset.mem_biUnion.1 xm
      exact ((rSpec r rm).2.high x z).trans_lt
        (relLh_lt_relKappa_of_lt C.p C.hk (ridx_lt_of_lt_relKappa C.p C.hk (Rk r rm)))
  · apply (lemma_2_2_3_f0 C.p).2
    intro x xm
    rcases Finset.mem_insert.1 xm with rfl|xm
    · have E : fOp ρ 0 0 = 0 := (fOp_zero_eq_self_iff_dvd C.p).2 (dvd_zero _)
      rw [E]; exact Finset.mem_insert_self _ _
    · obtain ⟨r,rm,z⟩ := Finset.mem_biUnion.1 xm
      exact sub r rm ((lemma_2_2_3_f0 C.p).1 (rSpec r rm).2.closed x z)
  · intro r rm
    exact ⟨T r,sub r rm,(rSpec r rm).1,(rSpec r rm).2⟩

theorem rectangle_closed {ρ : O} (p : 0<ρ) {F W : Finset O}
    (D : ∀ f∈F,ρ∣f) (Wc : IsRhoClosed ρ (↑W:Set O)) :
    IsRhoClosed ρ (↑(rectangle F W):Set O) := by
  apply (lemma_2_2_3_f0 p).2
  intro z zm
  obtain ⟨f,fm,x,xm,rfl⟩ := mem_rectangle.1 zm
  rw [relative_fOp_shift_grid p (D f fm)]
  exact mem_rectangle.2 ⟨f,fm,_,(lemma_2_2_3_f0 p).1 Wc x xm,rfl⟩

theorem relative_rigid_union_rectangle {ρ α ν : O} (C : ChartHyp ρ α)
    (νD : relKappa ρ α∣ν) {R W D X Y : Finset O}
    (P : Palette ρ α R W) (F : RelLocalRigid ρ ν (relKappa ρ α) D X)
    (vY : ∀ y∈Y,ν≤y)
    (YD : ∀ y∈Y,DotWilkenHeight.rem ν (relKappa ρ α) y∈R) :
    RelLocalRigid ρ ν (relKappa ρ α)
      (D∪rectangle (Y.image (pin ν (relKappa ρ α))) W) (X∪Y) := by
  classical
  let k := relKappa ρ α
  let A := rectangle (Y.image (pin ν k)) W
  have Ap (y : O) (ym : y∈Y) : pin ν k y∈A :=
    mem_rectangle.2 ⟨_,Finset.mem_image_of_mem _ ym,0,P.zero_mem,(add_zero _)⟩
  have Aclosed : IsRhoClosed ρ (↑A:Set O) :=
    rectangle_closed C.p (by
      intro x xm
      obtain ⟨y,ym,rfl⟩ := Finset.mem_image.1 xm
      exact C.rk.trans (pin_dvd νD)) P.closed
  have Aelem (y r : O) (ym : y∈Y) (rm : r∈W) : pin ν k y+r∈A :=
    mem_rectangle.2 ⟨_,Finset.mem_image_of_mem _ ym,_,rm,rfl⟩
  have putY (y : O) (ym : y∈Y) : y∈A := by
    obtain ⟨S,sub,rm,_⟩ := P.witnesses _ (YD y ym)
    exact (slot_split (vY y ym)) ▸ Aelem y _ ym (sub rm)
  refine ⟨?_,Finset.mem_union_left _ F.base,?_,?_,?_⟩
  · rw [Finset.coe_union]
    exact lemma_2_2_4_union F.closed Aclosed
  · intro y ym
    exact (Finset.mem_union.1 ym).elim
      (fun ym=>Finset.mem_union_left _ (F.contain ym)) (fun ym=>Finset.mem_union_right _ (putY y ym))
  · intro y ym
    exact (Finset.mem_union.1 ym).elim
      (fun ym=>Finset.mem_union_left _ (F.pin_in _ ym)) (fun ym=>Finset.mem_union_right _ (Ap y ym))
  · intro f G GD y ym
    rcases Finset.mem_union.1 ym with xm|ym
    · exact F.fixedIndex f (restrict_cover G (fun _ z=>Finset.mem_union_left _ z) F.closed)
        (fun _ z=>GD _ (Finset.mem_union_left _ z)) y xm
    · obtain ⟨S,sub,rm,J⟩ := P.witnesses _ (YD y ym)
      let r := DotWilkenHeight.rem ν k y
      let i := ridx ρ r
      have ia : i<α := ridx_lt_of_lt_relKappa C.p C.hk (show r<k from rem_lt (kappa_pos C.hk C.ap))
      have R := relLh_spec C.p (boundedReach_of_lt_hasRelKappa C.hk ia)
      have wk := relLh_lt_relKappa_of_lt C.p C.hk ia
      have ck := relKappa_strictMono C.hk ia
      have q := pin_dvd (v:=ν) (x:=y) νD
      have C' := shifted_witness_closed C.p (C.rk.trans q) J.closed
      have sub' : (↑(insert (pin ν k y) (S.image (pin ν k y+·))):Set O)⊆↑(D∪A) := by
        intro z zm
        apply Finset.mem_union_right
        rcases Finset.mem_insert.1 zm with rfl|zm
        · exact Ap y ym
        · obtain ⟨s,sm,rfl⟩ := Finset.mem_image.1 zm
          exact Aelem y s ym (sub sm)
      have g := anchored_residue_rigid C.p (kappa_pos C.hk C.ap) C.rk C.T C.dvd1
        q ck wk R J (restrict_cover G sub' C') (GD y (Finset.mem_union_right _ ym))
      have rr := relKappa_ridx_le C.p r
      have xx : pin ν k y + relKappa ρ i≤y :=
        ((add_le_add_iff_left _).2 rr).trans_eq (slot_split (vY y ym))
      have mm := G.2.1.1.monotoneOn (sub' (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ J.root_mem))) (Finset.mem_union_right _ (putY y ym)) xx
      exact g.trans mm

end LogicUnity.CrossRepo.DotRelativeRigidPalette
