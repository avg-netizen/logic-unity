-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeFirstProject; 191 of 212 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeProjectCover

/-! # DotRelativeFirstProject

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeFirstProject:
`strict_relative_chart_source`, `rchart_grid_dvd`, `relative_chart_grid_cofinal`, `relative_pull_projects`,
`chart_first_project`.
-/

namespace LogicUnity.CrossRepo.DotRelativeFirstProject

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_spec rel1_le rel1_refl rel2_le_rel1 proper_rel1_dvd on_grid grid_mono Pull)

open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift

open RelativeKappaWallRecurrence RelativeRowTwoLaws RelativeRowTwoSkeleton RelativeRowTwoReach

open RelativeOrderReductionChart RelativeOrderReductionExpand DotRelativeLocalCompletion

open DotRelativeProjectCover

theorem strict_relative_chart_source {ρ α ν a b : O} (C : ChartHyp ρ α)
    (νD : relKappa ρ α∣ν) (ab : a<b)
    (R : rel1 ρ (rchart ρ α ν a) (rchart ρ α ν b)) : α∣a := by
  let k := relKappa ρ α
  let l := rchart ρ α ν
  have kp := kappa_pos C.hk C.ap
  have am := mod_lt' C.ap a
  have bm := mod_lt' C.ap b
  by_contra nd
  have ar : 0<a%α := pos_iff_ne_zero.2 fun zero=>
    nd ⟨_,by simpa [zero] using (Ordinal.div_add_mod a α).symm⟩
  have ar0 : 0<relKappa ρ (a%α) := kappa_pos (hasRelKappa_of_lt C.hk am) ar
  have E : a/α<b/α ∨ (a/α=b/α ∧ a%α<b%α) :=
    (lex_lt (v:=0) (q:=a/α) (q':=b/α) C.ap am bm).1
      (by simpa only [zero_add,Ordinal.div_add_mod] using ab)
  rcases E with q|⟨q,e⟩
  · let v := ν+k*(a/α+1)
    have vD : k∣v := dvd_add νD (dvd_mul_right _ _)
    have under : l a<v := by
      change ν+k*(a/α)+relKappa ρ (a%α)<ν+k*(a/α+1)
      rw [mul_add_one,←add_assoc]
      exact (add_lt_add_iff_left _).2 (small_kappa C.hk am)
    have above : v≤l b :=
      ((grid_mono kp ν).monotone (Order.add_one_le_of_lt q)).trans le_self_add
    have D := C.dvd1 vD (relative_first_between under.le above R)
    have lA : ν+k*(a/α)<l a := lt_add_of_pos_right _ ar0
    apply no_dvd_in_cell kp (dvd_add νD (dvd_mul_right _ _)) lA _ D
    simpa only [add_assoc,←mul_add_one] using under
  · let v := ν+k*(b/α)
    have vD : k∣v := dvd_add νD (dvd_mul_right _ _)
    change rel1 ρ (ν+k*(a/α)+relKappa ρ (a%α)) (v+relKappa ρ (b%α)) at R
    rw [q] at R
    have lt := relKappa_strictMono (hasRelKappa_of_lt C.hk bm) e
    have r := (C.T.shift v vD _ _ ar0 lt.le (small_kappa C.hk bm).le).1.1 R
    exact relKappa_min1 (hasRelKappa_of_lt C.hk bm) _ lt r

theorem rchart_grid_dvd {ρ α ν x : O} (C : ChartHyp ρ α) (νD : relKappa ρ α∣ν)
    (D : α∣x) : relKappa ρ α∣rchart ρ α ν x := by
  rw [←rhoPin_eq_of_dvd C.ap D,rchart_pin C]
  exact pin_dvd νD

theorem relative_chart_grid_cofinal {ρ α ν a b L M : O} (C : ChartHyp ρ α)
    (S : BlockStart ρ (relKappa ρ α) L ν M) (a0 : 0<a) (ab : a<b)
    (bM : rchart ρ α ν b≤M) (R : rel1 ρ (rchart ρ α ν a) (rchart ρ α ν b)) :
    ∀ x<rchart ρ α ν a, ∃ q,
      x<ν+relKappa ρ α*q ∧ ν+relKappa ρ α*q<rchart ρ α ν a := by
  let k := relKappa ρ α
  let l := rchart ρ α ν
  have m : StrictMono l := rchart_strictMono C.hk C.ap
  have kp := kappa_pos C.hk C.ap
  have v0 : ν=l 0 := (rchart_zero' C.ap).symm
  have va : ν<l a := v0.trans_lt (m a0)
  have d := rchart_grid_dvd C S.dvd (strict_relative_chart_source C S.dvd ab R)
  have vg := S.second (l a) va.le ((m ab).le.trans bM) d
  intro x xa
  let X : Finset O := insert ν {x,fOp ρ 0 x}
  let Y : Finset O := {l a}
  have xB : ∀ z∈X,z<l a := by
    intro z zm
    rcases (show z=ν ∨ z=x ∨ z=fOp ρ 0 x by simpa [X] using zm) with rfl|rfl|rfl
    · exact va
    · exact xa
    · exact (fOp_zero_le _ _).trans_lt xa
  have xC : IsRhoClosed ρ (↑X:Set O) := by
    have U : (↑X:Set O)=({ν}:Set O)∪↑({x,fOp ρ 0 x}:Finset O) := by
      ext t; simp [X]; tauto
    rw [U]
    exact lemma_2_2_4_union (by simpa using single_closed C.p (C.rk.trans S.dvd)) (floor_pair_closed C.p x)
  have cl : IsRhoClosed ρ (↑(X∪Y):Set O) := by
    rw [Finset.coe_union]
    exact lemma_2_2_4_union xC (single_closed C.p (C.rk.trans d))
  have yB : ∀ y∈Y,l a≤y ∧ y<l b := by
    intro z zm
    rw [Finset.mem_singleton.1 zm]; exact ⟨le_rfl,m ab⟩
  obtain ⟨f,F,sep,fb,_⟩ := (rel1_spec.1 R).2 X Y xB yB cl
  have vv : ν∈X := by simp [X]
  have aa : l a∈Y := by simp [Y]
  have r := (F.1.2.2 ν (Finset.mem_union_left _ vv) (l a) (Finset.mem_union_right _ aa)).2 vg
  rw [F.2 ν vv] at r
  have fk := dvd2_of_noAcross kp C.T S.dvd r
  obtain ⟨q,e⟩ := on_grid kp S.dvd fk (sep ν vv _ aa).le
  exact ⟨q,(sep x (by simp [X]) _ aa).trans_eq e,e.symm.trans_lt (fb _ aa)⟩

/-- The reverse pull transport, with a transferable side condition.
In particular this handles both row-one projection and the Down part
of row-two projection. -/
theorem relative_pull_projects {ρ α ν a b L M : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (S : BlockStart ρ (relKappa ρ α) L ν M)
    (a0 : 0<a) (ab : a<b) (bM : rchart ρ α ν b≤M)
    (r : rel1 ρ (rchart ρ α ν a) (rchart ρ α ν b))
    (H : RelBelowAgreement ρ α ν b) {side nativeSide : O→O→Prop}
    (P : Pull ρ (rel1 ρ) (rel2 ρ) (rchart ρ α ν a) (rchart ρ α ν b) nativeSide)
    (transport : ∀ y z t, a≤y → y<b → 0<z → z<a →
      (α∣y → rchart ρ α ν z=t) → nativeSide (rchart ρ α ν y) t → side y z) :
    Pull α (rel1 α) (rel2 α) a b side := by
  let k := relKappa ρ α
  let l := rchart ρ α ν
  have m : StrictMono l := rchart_strictMono C.hk C.ap
  have va : ν<l a := (rchart_zero' C.ap).symm.trans_lt (m a0)
  have ad := strict_relative_chart_source C S.dvd ab r
  intro X Y xa yb cl
  let U := X∪Y
  have Ub (x : O) (xm : x∈U) : x<b :=
    (Finset.mem_union.1 xm).elim (fun xm=>(xa x xm).trans ab) (fun xm=>(yb x xm).2)
  have xaSup : l (X.sup id)<l a := m ((Finset.sup_lt_iff a0).2 xa)
  obtain ⟨q,hq₁,hq₂⟩ := relative_chart_grid_cofinal C S a0 ab bM r _ xaSup
  let w := ν+k*q
  have vw : ν≤w := le_self_add
  obtain ⟨Z,F,ZB⟩ := relative_finite_local_completion C W S.dvd (X:=U.image l)
    (fun z zm=>by
      obtain ⟨u,um,rfl⟩ := Finset.mem_image.1 zm
      exact ⟨rchart_base_le _,m (Ub u um)⟩) (va.trans (m ab))
  let lo := insert w (Z.filter (·<l a))
  let hi := Z.filter (l a≤·)
  have loB : ∀ z∈lo,z<l a := by
    intro z zm
    rcases Finset.mem_insert.1 zm with rfl|zm
    · exact hq₂
    · exact (Finset.mem_filter.1 zm).2
  have zEq : lo∪hi=insert w Z := by
    ext z
    simp only [lo,hi,Finset.mem_union,Finset.mem_insert,Finset.mem_filter]
    constructor
    · rintro ((e|⟨m,_⟩)|⟨m,_⟩)
      · exact .inl e
      · exact .inr m
      · exact .inr m
    · rintro (e|zm)
      · exact .inl (.inl e)
      · rcases lt_or_ge z (l a) with lt|ge
        · exact .inl (.inr ⟨zm,lt⟩)
        · exact .inr ⟨zm,ge⟩
  have subZ : Z⊆lo∪hi := fun _ z=>zEq.symm ▸ Finset.mem_insert_of_mem z
  have C' : IsRhoClosed ρ (↑(lo∪hi):Set O) := by
    rw [zEq]
    simpa [Set.union_comm] using lemma_2_2_4_union (single_closed C.p
      (C.rk.trans (dvd_add S.dvd (dvd_mul_right _ _)) : ρ∣w)) F.closed
  obtain ⟨f,FC,sep,fb,fs⟩ := P lo hi loB
    (fun z zm=>⟨(Finset.mem_filter.1 zm).2,(ZB _ (Finset.mem_filter.1 zm).1).2⟩) C'
  have fg := restrict_cover FC.1 (fun _ z=>subZ z) F.closed
  have fv := FC.2 ν (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨F.base,va⟩))
  have under (z : O) (zm : z∈Z) : f z<l a := by
    rcases Finset.mem_union.1 (subZ zm) with zL|zH
    · rw [FC.2 z zL]; exact loB _ zL
    · exact fb _ zH
  obtain ⟨G,gB⟩ := project_relative_cover C S cl Ub H F
    (fun z zm=>⟨(ZB z zm).1,(ZB z zm).2.le.trans bM⟩) fg fv
    (fun z zm=>(under z zm).trans (m ab))
  let g := relativeProject ρ α ν f
  have put (z : O) (zm : z∈U) : l z∈Z := F.contain (Finset.mem_image_of_mem _ zm)
  have fix (z : O) (zm : z∈X) : g z=z := by
    have pinLe : rhoPin α z≤z := le_self_add.trans_eq (rhoPin_split α z)
    have pin := put _ (rhoPin_mem C.ap cl (Finset.mem_union_left _ zm))
    exact relative_project_fixed C (FC.2 _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨pin,m (pinLe.trans_lt (xa z zm))⟩)))
  have pinY (y : O) (ym : y∈Y) : a≤rhoPin α y := by
    obtain ⟨q,e⟩ := ad
    exact e ▸ (mul_le_mul_iff_right₀ C.ap).2 ((Ordinal.mul_le_iff_le_div C.ap.ne').1
      (e ▸ (yb y ym).1))
  have hiY (y : O) (ym : y∈Y) : l y∈hi :=
    Finset.mem_filter.2 ⟨put _ (Finset.mem_union_right _ ym),m.monotone (yb y ym).1⟩
  have gy (y : O) (ym : y∈Y) : g y<a :=
    m.lt_iff_lt.1 ((gB y (Finset.mem_union_right _ ym)).trans_lt (fb _ (hiY y ym)))
  have dOut (z : O) (zm : z∈Z) (d : k∣z) : k∣f z := by
    have R := S.second z (ZB _ zm).1 ((ZB _ zm).2.le.trans bM) d
    have fp := (fg.2.2 _ F.base _ zm).2 R
    rw [fv] at fp
    exact dvd2_of_noAcross (kappa_pos C.hk C.ap) C.T S.dvd fp
  have exactRoot (z : O) (zm : l z∈hi) (d : α∣z) : l (g z)=f (l z) := by
    have lo := vw.trans (sep w (Finset.mem_insert_self _ _) _ zm).le
    have D := dOut _ (Finset.mem_filter.1 zm).1 (rchart_grid_dvd C S.dvd d)
    have P := project_chart_image C S.dvd (by rwa [rhoPin_eq_of_dvd C.ap d]) (by rwa [rhoPin_eq_of_dvd C.ap d])
    simpa [g,l,rhoPin_eq_of_dvd C.ap d,Ordinal.mod_eq_zero_of_dvd d,relKappa_zero] using P
  have liftLow (y : O) (ym : y∈Y) : w<l (g y) := by
    have py := rhoPin_mem C.ap cl (Finset.mem_union_right _ ym)
    have hh : l (rhoPin α y)∈hi := Finset.mem_filter.2 ⟨put _ py,m.monotone (pinY y ym)⟩
    have r := exactRoot _ hh (dvd_mul_right _ _)
    have pinLe : rhoPin α y≤y := le_self_add.trans_eq (rhoPin_split α y)
    have gle := G.2.1.1.monotoneOn py (Finset.mem_union_right _ ym) pinLe
    exact (sep w (Finset.mem_insert_self _ _) _ hh).trans_le (r.symm ▸ m.monotone gle)
  refine ⟨g,⟨G,fix⟩,?_,gy,?_⟩
  · intro x xm y ym
    exact m.lt_iff_lt.1 (((m.monotone (Finset.le_sup (f:=id) xm)).trans_lt hq₁).trans (liftLow y ym))
  · intro y ym
    exact transport y (g y) (f (l y)) (yb y ym).1 (yb y ym).2
      (m.lt_iff_lt.1 (((m.monotone zero_le).trans_lt hq₁).trans (liftLow y ym))) (gy y ym)
      (exactRoot y (hiY y ym)) (fs _ (hiY y ym))

theorem chart_first_project {ρ α ν a b L M : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (S : BlockStart ρ (relKappa ρ α) L ν M)
    (a0 : 0<a) (ab : a<b) (bM : rchart ρ α ν b≤M)
    (H : RelBelowAgreement ρ α ν b)
    (r : rel1 ρ (rchart ρ α ν a) (rchart ρ α ν b)) : rel1 α a b :=
  rel1_spec.2 ⟨ab.le,relative_pull_projects C W S a0 ab bM r H (rel1_spec.1 r).2
    (fun _ _ _ _ _ _ _ _ _=>trivial)⟩

end LogicUnity.CrossRepo.DotRelativeFirstProject
