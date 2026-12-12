import LogicUnity.CrossRepo.AnchoredDoubleOmegaBoundary
import LogicUnity.CrossRepo.OmegaMultipleScaledOffsets

/-! Protect a coefficient of the anchor's own preceding omega-power.
Its coefficient witnesses are still below the successor-power
anchor itself, rather than below a lower finite omega band. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal Classical

set_option maxHeartbeats 3000000

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def ownMultipleTailTop (k j : ℕ) (c : O) (V : O→O) (a : O) : O :=
  multipleSuccessorPower a k j+omegaMultiplePower a k*c+V a

private theorem own_multiple_tail_small {a c v : O} (ea : (ω:O)^a=a)
    {k j : ℕ} (jp : 0<j) (ca : c<a) (small : v<omegaMultiplePower a k) :
    omegaMultiplePower a k*c+v<multipleSuccessorPower a k j := by
  have c1 : c+1<a := by
    rw [←Order.succ_eq_add_one]
    exact (epsilon_is_limit ea).isSuccPrelimit.succ_lt ca
  have pos : 0<omegaMultiplePower a k := opow_pos _ (epsilon_pos ea)
  have cmp : multipleSuccessorPower a k 1≤multipleSuccessorPower a k j := by
    unfold multipleSuccessorPower
    apply (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
    rw [Nat.cast_one]
    exact add_le_add_right (by exact_mod_cast jp : (1:O)≤(j:O)) _
  calc
    _ < omegaMultiplePower a k*c+omegaMultiplePower a k :=
      (isNormal_add_right _).strictMono small
    _ = omegaMultiplePower a k*(c+1) := by rw [mul_add,mul_one]
    _ < omegaMultiplePower a k*a := (isNormal_mul_right pos).strictMono c1
    _ = multipleSuccessorPower a k 1 := by
      simpa only [Nat.zero_add,multipleSuccessorPower_zero] using (multipleSuccessorPower_step (a:=a) k 0).symm
    _ ≤ _ := cmp

private theorem own_multiple_term {N D : ℕ} {floor : O} {V : O→O}
    (P : ProtectedHigherOmegaTail R N D floor V) {k j : ℕ} (kp : 2≤k) (jp : 0<j)
    {c : O} (cp : 0<c) :
    ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧ ∀ {a r : O},
      (ω:O)^a=a → max floor c<a → r<a →
      (T r).Valid a ∧ (T r).val a=ownMultipleTailTop k j c V a+r := by
  obtain ⟨U,_,hu⟩ := omegaMultiple_coefficient_term (k:=k) (by omega) floor (fun b r=>V b+r)
    (fun eb fb rb=>(P.small eb fb rb).trans (higherPower_lt_omegaMultiple eb kp N)) P.term c cp
  let T r := BandTerm.node (multipleSuccessorExpTerm k j) 1 (U r)
  refine ⟨T,fun _=>trivial,?_⟩
  intro a r ea fa ra
  have fa' := (le_max_left floor c).trans_lt fa
  have ca := (le_max_right floor c).trans_lt fa
  obtain ⟨head,headEq⟩ := multiple_successor_exp_term ea (by omega : 0<k) j
  obtain ⟨tail,tailEq⟩ := hu ea ca fa' ra
  have ex : (ω:O)^((multipleSuccessorExpTerm k j).val a)=multipleSuccessorPower a k j := by
    rw [headEq,multipleSuccessorPower_as_pure ea]
  have val : (T r).val a=ownMultipleTailTop k j c V a+r := by
    change ω^((multipleSuccessorExpTerm k j).val a)*((1:ℕ):O)+(U r).val a=_
    rw [ex,Nat.cast_one,mul_one,tailEq,ownMultipleTailTop,add_assoc,add_assoc]
  have low : a≤(multipleSuccessorExpTerm k j).val a :=
    headEq.symm ▸ multipleSuccessorExponent_lower ea (by omega : 0<k) j
  refine ⟨⟨head,tail,low,by decide,?_,?_⟩,val⟩
  · rw [tailEq,ex]
    exact own_multiple_tail_small ea jp ca
      ((P.small ea fa' ra).trans (higherPower_lt_omegaMultiple ea kp N))
  · rw [val]
    exact (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).trans_le
      (le_self_add.trans (le_self_add.trans le_self_add))

private theorem ownEarlierMarkers_mono {a : O} {i n : ℕ} (hi : i≤n) :
    higherOmegaCopyMarkers a i⊆higherOmegaCopyMarkers a n := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with x|x
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp x
    exact higherOmegaPower_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp x
    exact higherOmegaPowerEnd_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)

theorem own_multiple_tail_succ_iff (hR : presents (·≤1) true R)
    {k j : ℕ} (kp : 2≤k) (jp : 0<j)
    {N D : ℕ} {floor : O} {V : O→O} (P : ProtectedHigherOmegaTail R N D floor V)
    {a c r : O} (ea : (ω:O)^a=a) (fa0 : max floor c<a) (cp : 0<c) (ra : r<a) :
    R 1 a (ownMultipleTailTop k j c V a+(r+1)) ↔
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ max floor c<d ∧ r<d ∧ (ω:O)^d=d ∧
      R 1 d (ownMultipleTailTop k j c V d+r) := by
  classical
  let floor' := max floor c
  have fa := (le_max_left floor c).trans_lt fa0
  have ca := (le_max_right floor c).trans_lt fa0
  constructor
  · intro reach p pa
    obtain ⟨S,uS,cap,force⟩ := P.trace ea fa
    obtain ⟨K,uK,kcap,kforce⟩ := finite_omegaMultiple_coefficient_trace hR ea cp ca (k:=k) (by omega)
    let b := multipleSuccessorPower a k j
    let v := multipleSuccessorPowerEnd a k j
    let y := b+omegaMultiplePower a k*c
    let W := y+V a
    let t := W+r
    let Z := ({0,1,p,a,a+1,b,v,floor',r,y,W,t} : Finset O)
    let F := Z∪S∪K∪nestedCopyMarkers a D∪omegaMultipleMarkers a k∪higherOmegaCopyMarkers a N∪multipleSuccessorMarkers a k j
    have ab : a<b := epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j
    have old : omegaMultipleEnd a k≤b := omegaMultiple_end_le_multipleSuccessor ea (by omega) jp
    have oldBase : omegaMultiplePower a k≤b := omegaMultiple_le_multipleSuccessor ea k j
    have sqEnd : nestedPower a D+a≤b := by
      have h3 : nestedPower a (D+1)≤b :=
        (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
          ((natCast_lt_omega0 (D+1+2)).le.trans (by
            simpa only [mul_one] using mul_le_mul_right
              (show (1:O)≤(k:O) by exact_mod_cast (show 1≤k by omega)) (ω:O))) |>.trans oldBase
      exact (epsilon_nestedPower_separated ea (Nat.lt_succ_self D)).le.trans h3
    have yt : y≤t := le_self_add.trans le_self_add
    have wt : W≤t := le_self_add
    have bt : b≤t := le_self_add.trans yt
    have vt : v≤t := by
      change multipleSuccessorPowerEnd a k j≤t
      rw [multipleSuccessorPowerEnd,if_neg (Nat.ne_of_gt jp)]
      apply (add_le_add_right _ b).trans yt
      exact (omegaMultiplePower_gt_source ea (by omega : 0<k)).le.trans (by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (omegaMultiplePower a k))
    have star : ownMultipleTailTop k j c V a+(r+1)=Order.succ t := by
      simp only [ownMultipleTailTop,Order.succ_eq_add_one,t,W,y,b,add_assoc]
    have bound (x : O) (hx : x∈F) : x<ownMultipleTailTop k j c V a+(r+1) := by
      rw [star]
      apply Order.lt_succ_iff.mpr
      simp only [F,Finset.mem_union] at hx
      rcases hx with (((((h|h)|h)|h)|h)|h)|h
      · simp only [Z,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact zero_le
        · exact (one_lt_omega0.trans (omega_lt_of_epsilon ea)).le.trans (ab.le.trans bt)
        · exact pa.le.trans (ab.le.trans bt)
        · exact ab.le.trans bt
        · exact (Order.succ_eq_add_one a ▸ Order.succ_le_of_lt ab).trans bt
        · exact bt
        · exact vt
        · exact fa0.le.trans (ab.le.trans bt)
        · exact ra.le.trans (ab.le.trans bt)
        · exact yt
        · exact wt
        · rfl
      · exact (cap _ h).le.trans ((higherPower_lt_omegaMultiple ea kp N).le.trans (oldBase.trans bt))
      · exact (kcap _ h).trans ((own_multiple_tail_small ea jp ca
          ((scaleTail_le c).trans_lt (ca.trans (omegaMultiplePower_gt_source ea (by omega : 0<k))))).le.trans bt)
      · exact (nestedCopyMarkers_le ea h).trans (sqEnd.trans bt)
      · exact (omegaMultipleMarkers_le ea h).trans (old.trans bt)
      · have U : higherOmegaPowerEnd a N≤omegaMultipleEnd a k := by
          unfold higherOmegaPowerEnd omegaMultipleEnd
          apply add_le_add (higherPower_lt_omegaMultiple ea kp N).le
          split <;> simp [le_self_add]
        exact (higherOmegaCopyMarkers_le ea h).trans (U.trans (old.trans bt))
      · exact (multipleSuccessorMarkers_le ea (by omega) h).trans vt
    obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
    have f0 : (0:O)∈F := by simp [F,Z]
    have f1 : (1:O)∈F := by simp [F,Z]
    have fp : p∈F := by simp [F,Z]
    have fe : a∈F := by simp [F,Z]
    have fe1 : a+1∈F := by simp [F,Z]
    have fb : b∈F := by simp [F,Z]
    have fu : floor'∈F := by simp [F,Z]
    have fr : r∈F := by simp [F,Z]
    have fy : y∈F := by simp [F,Z]
    have fw : W∈F := by simp [F,Z]
    have ft : t∈F := by simp [F,Z]
    have inc : S⊆F := fun _ h=>by simp [F,h]
    have incK : K⊆F := fun _ h=>by simp [F,h]
    have incM : nestedCopyMarkers a D⊆F := fun _ h=>by simp [F,h]
    have incO : omegaMultipleMarkers a k⊆F := fun _ h=>by simp [F,h]
    have incH : higherOmegaCopyMarkers a N⊆F := fun _ h=>by simp [F,h]
    have incJ : multipleSuccessorMarkers a k j⊆F := fun _ h=>by simp [F,h]
    have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x<y) : f x<f y :=
      lt_of_not_ge (fun ge=>h.not_ge ((ord y hy x hx).mpr ge))
    have dp : p<f a := (fix p fp pa) ▸ lt fp fe pa
    have du : floor'<f a := (fix floor' fu fa0) ▸ lt fu fe fa0
    have dr : r<f a := (fix r fr ra) ▸ lt fr fe ra
    have C : AddCopy R 1 F f := by
      refine ⟨fun _ hx _ hy h=>lt hx hy h,?_,?_,?_⟩
      · intro x hx
        constructor
        · rintro rfl
          exact fix 0 f0 (epsilon_pos ea)
        · intro eq
          by_contra! h
          have lt0 := lt f0 hx (pos_of_ne_zero h)
          rw [fix 0 f0 (epsilon_pos ea),eq] at lt0
          exact (lt_irrefl _ lt0)
      · exact fun X hx Y hy Z hz h=>(add rfl X hx Y hy Z hz).mp h
      · exact fun j hj X hx Y hy h=>(row j hj X hx Y hy).mp h
    have orig := rowOne_between hR le_rfl ab.le (bound b fb).le reach
    have origSq := rowOne_between hR le_rfl
      ((epsilon_lt_nestedPower ea D).le.trans le_self_add) sqEnd orig
    obtain ⟨de,power⟩ := protected_nested_powers hR ea fe (zero_le.trans_lt dp) incM C origSq
    have fix1 := fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))
    have highBase := protected_multipleSuccessorPowers hR ea de fe fe1 f1 fix1 C (by omega : 0<k) j incO incJ
    have lowBase := protected_omegaMultiplePowers hR ea de fe fe1 f1 fix1 C k (by omega)
      (fun i _ ik=>⟨incO (omegaMultiple_mem_markers ik).1,incO (omegaMultiple_mem_markers ik).2⟩)
    have coef := kforce f (C.restrict incK) (fun _ h=>fix _ (incK h)) de ((le_max_right _ _).trans_lt du) lowBase
    have powH (i : ℕ) (hi : i<N) : higherOmegaPower (f a) i≤f (higherOmegaPower a i) :=
      protected_higherOmegaPowers hR ea de fe fe1 f1 fix1 C i ((ownEarlierMarkers_mono hi.le).trans incH)
    have tail := force f (C.restrict inc) (fun _ h=>fix _ (inc h)) de ((le_max_left _ _).trans_lt du)
      (fun i hi=>power i hi.le) powH
    have yE := C.add _ fb _ (incK uK) _ fy (show b+omegaMultiplePower a k*c=y from rfl)
    have wE := C.add _ fy _ (inc uS) _ fw (show y+V a=W from rfl)
    have tE := C.add _ fw _ fr _ ft (show W+r=t from rfl)
    have low : ownMultipleTailTop k j c V (f a)+r≤f t := by
      rw [←tE,←wE,←yE,fix r fr ra,ownMultipleTailTop]
      exact add_le_add (add_le_add (add_le_add highBase coef) tail) le_rfl
    have reachD := C.row 1 le_rfl _ fe _ ft
      (rowOne_between hR le_rfl (ab.le.trans bt) (bound t ft).le reach)
    exact ⟨f a,dp,hf a fe,du,dr,de,rowOne_between hR le_rfl
      ((epsilon_lt_multipleSuccessorPower de (by omega : 0<k) j).le.trans
        (le_self_add.trans (le_self_add.trans le_self_add))) low reachD⟩
  · intro cof
    obtain ⟨T,new,term⟩ := own_multiple_term P kp jp cp
    obtain ⟨tV,tE⟩ := term ea fa0 ra
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new r) (by
      intro p hp
      obtain ⟨d,dp,da,du,dr,de,reach⟩ := cof p hp
      obtain ⟨dV,dE⟩ := term de du dr
      exact ⟨d,da,dp,de,dV,dE ▸ reach⟩)
    rw [tE,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.own_multiple_tail_succ_iff
