import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitRoom
import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualPayload

namespace LogicUnity.CrossRepo.DotWilkenBridgeInclusiveRoomDemand
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows2_rows1)
open DotWilkenBridgeLeastPureTail DotWilkenBridgePureLimitTail
open DotWilkenBridgeSeededTailNormalize DotWilkenBridgeRestartResidualPayload AnswerCoreFirstChainThreshold
open Alexander313.Carlson (coreBound)
noncomputable section
set_option maxHeartbeats 2800000

def InclusivePostTail (R : Rows) (Y : Finset O) (t : O) : Prop :=
  ∃ x u v s, Tail4 R x u v s ∧ s≤t ∧ R 1 x t ∧
    ∃ f : O→O, SeedMap R Y f ∧ ∀ p∈Y,s≤f p ∧ f p≤t

private theorem strip_inclusive_tail {R : Rows} {Y : Finset O} {k x u v s t : O} {f : O→O}
    (kx : k<x) (T : Tail4 R x u v s) (st : s≤t) (xt : R 1 x t)
    (F : SeedMap R Y f) (B : ∀ p∈Y,s≤f p ∧ f p≤t)
    (Shift : ∀ α β : O,0<α → α<β → k+β≤t →
      (R 1 (k+α) (k+β) → R 1 α β) ∧ (R 2 (k+α) (k+β) → R 2 α β)) :
    InclusivePostTail R Y (t-k) := by
  have ex (p : O) (xp : x≤p) : k+(p-k)=p := Ordinal.add_sub_cancel_of_le (kx.le.trans xp)
  have lt' {p q : O} (xp : x≤p) (L : p<q) : p-k<q-k :=
    (add_lt_add_iff_left _).1 ((ex p xp).trans_lt (L.trans_eq (ex q (xp.trans L.le)).symm))
  have le' {p q : O} (xp : x≤p) (L : p≤q) : p-k≤q-k :=
    (add_le_add_iff_left _).1 ((ex p xp).trans_le (L.trans_eq (ex q (xp.trans L)).symm))
  have cmp {p q : O} (xp : x≤p) (L : p<q) (qt : q≤t) :
      (R 1 p q → R 1 (p-k) (q-k)) ∧ (R 2 p q → R 2 (p-k) (q-k)) := by
    have pos : 0<p-k := pos_iff_ne_zero.2 (fun z=>by
      have e := ex p xp
      rw [z,add_zero] at e
      exact kx.not_ge (xp.trans_eq e.symm))
    have W := Shift (p-k) (q-k) pos (lt' xp L) ((ex q (xp.trans L.le)).trans_le qt)
    rwa [ex p xp,ex q (xp.trans L.le)] at W
  obtain ⟨xu,uv,vs,Ru,Rv,Rs⟩ := T
  have xs := xu.trans (uv.trans vs)
  have xt' := xs.trans_le st
  have below (p) (P : p∈Y) : x≤f p := xs.le.trans (B p P).1
  refine ⟨x-k,u-k,v-k,s-k,⟨lt' le_rfl xu,lt' xu.le uv,lt' (xu.trans uv).le vs,
    (cmp le_rfl xu ((uv.trans vs).le.trans st)).2 Ru,
    (cmp le_rfl (xu.trans uv) (vs.le.trans st)).2 Rv,
    (cmp xu.le (uv.trans vs) st).1 Rs⟩,le' xs.le st,
    (cmp le_rfl xt' le_rfl).1 xt,fun p=>f p-k,⟨?_,?_,?_⟩,?_⟩
  · intro p P q Q L
    exact lt' (below p P) (F.1 p P q Q L)
  · intro p P q Q L H
    exact (cmp (below p P) (F.1 p P q Q L) (B q Q).2).1 (F.2.1 p P q Q L H)
  · intro p P q Q L H
    exact (cmp (below p P) (F.1 p P q Q L) (B q Q).2).2 (F.2.2 p P q Q L H)
  · intro p P
    exact ⟨le' xs.le (B p P).1,le' (below p P) (B p P).2⟩


theorem least_inclusive_tail_normalizes {R : Rows} (hR : presents (·≤2) false R)
    {Y : Finset O} {e : O} (B : e<nativeChainIndex 1) (M : IsLeast {u | InclusivePostTail R Y u} e) :
    ∃ a<nativeChainIndex 1, IsEps a ∧ a<A ∧ e≤lhVal a ∧ kappaVal R a<e ∧
      ∃ x y z s, x∈CompI R a ∧ kappaVal R a∣x ∧ Tail4 R x y z s ∧ s≤e ∧
        ∃ f : O→O, SeedMap R Y f ∧ ∀ p∈Y,s≤f p ∧ f p≤e := by
  obtain ⟨x,y,z,s,T,se,rt,f,F,S⟩ := M.1
  have xe := (T.1.trans (T.2.1.trans T.2.2.1)).trans_le se
  have hA := nativeChainIndex_lt_A 1
  have Kh := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
  have xC : x<coreBound := (xe.trans B).trans (Kh ▸ kappaVal_lt_coreBound hR hA)
  let a := kIndex x
  have aA := (kIndex_spec_of_lt_coreBound xC).1
  have X : x∈CompI R a := (kIndex_eq_iff_mem_compI hR aA).1 rfl
  have aH : a<nativeChainIndex 1 := by
    by_contra! G
    have H : kappaVal R (nativeChainIndex 1)≤kappaVal R a := by
      rcases G.lt_or_eq with l|l
      · exact (kappaVal_strictMono hR l aA).le
      · rw [l]
    exact (xe.trans B).not_ge (Kh ▸ H.trans X.1)
  have K := (kappaVal_spec hR aA).2.1
  have rx := (laws hR).between K.1 X.1 X.2
  have ed : e≤lhVal a :=
    K.2 ((laws hR).trans rx rt)
  have kx : kappaVal R a<x := X.1.lt_of_ne (fun h=>
    RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (h ▸ (kappaVal_spec hR aA).1) T.1 T.2.2.2.1)
  have ap : 0<a := by
    by_contra! z0
    have a0 : a=0 := nonpos_iff_eq_zero.1 z0
    rw [a0,lhVal_zero] at ed
    exact xe.not_ge (ed.trans (zero_le (a:=x)))
  have E : IsEps a := by
    by_contra N
    obtain ⟨g,b,H,P⟩ := exists_add_opow_last a ap
    have bL : b<a := by
      have J := (Ordinal.right_le_opow b one_lt_omega0).trans P
      refine J.lt_of_ne ?_
      intro U
      exact N (by rw [←U]; exact (P.trans_eq U.symm).antisymm (Ordinal.right_le_opow b one_lt_omega0))
    have I : lhVal a=kappaVal R a+lhVal b := by rw [H]; exact lhVal_add_opow hR (H ▸ aA)
    have U : e-kappaVal R a≤lhVal b := (add_le_add_iff_left _).1
      ((Ordinal.add_sub_cancel_of_le (kx.le.trans xe.le)).trans_le (ed.trans_eq I))
    have sh (p q : O) (p0 : 0<p) (pq : p<q) (_Q : kappaVal R a+q≤e) :=
      min1_shift_iff hR (kappaVal_spec hR aA).1 p0 pq.le
    have G := strip_inclusive_tail kx T se rt F S (fun p q P Q H=>⟨(sh p q P Q H).1.1,(sh p q P Q H).2.1⟩)
    exact ((U.trans_lt (lhVal_lt_kappaVal_of_lt hR bL aA)).trans (kx.trans xe)).not_ge (M.2 G)
  have grid : kappaVal R a∣x := by
    by_contra N
    let k := kappaVal R a
    let j := x/k
    let d := k*j
    let r := x%k
    have kp := (native_kappa_gt_one hR aA E).pos
    have rp : 0<r := pos_iff_ne_zero.2 (fun O=>N (Ordinal.dvd_iff_mod_eq_zero.2 O))
    have rk : r<k := Ordinal.mod_lt x kp.ne'
    have T0 : d+r=x := Ordinal.div_add_mod x k
    have dx : d<x := (lt_add_of_pos_right _ rp).trans_eq T0
    have eD : e<d+k := positive_residual_cannot_leave_cell hR aA E rp rk
      (T0.symm ▸ rt)
    obtain ⟨a1,ai⟩ := admissible_epsilon E
    have sh (p q : O) (p0 : 0<p) (pq : p<q) (Q : d+q≤e) :=
      smallInterval_recurrence hR a1 aA ai j p q p0 pq.le
        ((add_lt_add_iff_left d).1 (Q.trans_lt eD)).le
    have G := strip_inclusive_tail dx T se rt F S (fun p q P Q H=>⟨(sh p q P Q H).1.1,(sh p q P Q H).2.1⟩)
    have U : e-d<k := (add_lt_add_iff_left d).1
      ((Ordinal.add_sub_cancel_of_le (dx.le.trans xe.le)).trans_lt eD)
    exact (U.trans (kx.trans xe)).not_ge (M.2 G)
  exact ⟨a,aH,E,aA,ed,X.1.trans_lt xe,x,y,z,s,X,grid,T,se,f,F,S⟩


open DotWilkenBridgeNativeCycleLimitRoom
open RnCarlsonRow2Recurrence DotWilkenBridgeNativeCellFold
open RnCarlsonIncompressible RnTernaryVeblen

theorem exact_cycle_realizes_inclusive_tail_demand {R : Rows}
    (hR : presents (·≤2) false R) {a r : O} (aA : a<A) (E : IsEps a)
    (K : kappaVal R a=a) (Top : muVal R a=a^ω) (S : Room R a r) (rp : 0<r)
    (Y : Finset O) (YB : ∀ p∈Y,0<p ∧ p≤r) :
    InclusivePostTail R Y (crest R a+r) := by
  let ξ : O := (ω:O)^(a*ω)
  let v := nuVal R a ξ
  let y := v+a*(a*ω)
  let w := v+a*(a*ω+1)
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have ap := b1.pos
  have M : ξ=muVal R a := (idx_power E).trans Top.symm
  have J : ξ≤muVal R a := M.le
  have Id : idx a=ξ := rfl
  have Rm : w+r≤lhVal a := by simpa only [Room,Id,offset,w,add_assoc] using S.2
  have r1 : 1≤r := one_le_iff_pos.2 rp
  have vw : v≤w := le_self_add
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap (mul_pos ap omega0_pos))
  have eq : w=y+a := by simp [w,y,mul_add_one,add_assoc]
  have yw : y<w := eq.symm ▸ lt_add_of_pos_right _ ap
  have bnd : w+1≤lhVal a := ((add_le_add_iff_left w).2 r1).trans Rm
  have Bar {u : O} (V : v≤u) (U : u≤w+1) : u∈blockJBar R a ξ := by
    unfold blockJBar
    rw [if_neg M.not_lt]
    exact ⟨V,U.trans bnd⟩
  have r2 (j : O) (Q : v+a*j≤w+1) : R 2 v (v+a*j) := by
    apply (rowTwo_nuVal_iff_mem_bar_dvd hR b1 aA bi J).2
    exact ⟨Bar le_self_add Q,dvd_add (nuVal_mem_nuSet hR b1 aA bi J).2.1 (K.symm ▸ dvd_mul_right _ _)⟩
  have dy : R 2 v y := r2 (a*ω) (yw.trans (lt_add_one w)).le
  have dw : R 2 v w := r2 (a*ω+1) le_self_add
  have lead : R 1 y (w+1) := by
    obtain ⟨_,T,_⟩ := relative_first_cycle_limit_exact_lh (α:=a) E
    rw [relative_first_cycle_limit_ordinal E] at T
    have T' : rel1 a (a*(a*ω)) (a*(a*ω+1)+1) := by
      have F := T.1
      change rel1 a (a*(a*ω)) (a*(a*ω)+a+1) at F
      simpa only [mul_add_one] using F
    have C0 : liftChart R a v (a*(a*ω))=y := by
      rw [←add_zero (a*(a*ω)),lift_mul_add ap,kappaVal_zero hR,add_zero,K]
    have C1 : liftChart R a v (a*(a*ω+1)+1)=w+1 := by
      rw [lift_mul_add b1,K]
      have oneA : (0:O)+1<A := by simpa using b1.trans aA
      have K1 : kappaVal R 1=1 := by simpa only [zero_add,lhVal_zero] using kappaVal_succ hR oneA
      rw [K1]
    have B : liftChart R a v (a*(a*ω+1)+1)∈blockJBar R a ξ := by
      rw [C1]
      exact Bar (vw.trans le_self_add) le_rfl
    have F := (chart_order_reduction_bar hR aA E J (mul_pos ap (mul_pos ap omega0_pos))
      B (in_bar_below_core hR aA E J B)).1.1 T'
    rwa [C0,C1] at F

  let t := w+r
  let f := fun p : O=>w+p
  have st : w+1≤t := (add_le_add_iff_left _).2 r1
  have rt : R 1 v t := bar_rowone hR b1 aA bi J
    (by rw [blockJBar,if_neg M.not_lt]; exact ⟨vw.trans le_self_add,Rm⟩)
  have wd : a∣w := dvd_add (K ▸ (nuVal_mem_nuSet hR b1 aA bi J).2.1) (dvd_mul_right _ _)
  obtain ⟨j,J'⟩ := wd
  have J'' : w=kappaVal R a*j := K.symm ▸ J'
  rw [crest,offset,add_zero]
  change InclusivePostTail R Y t
  refine ⟨v,y,w,w+1,⟨vy,yw,lt_add_one _,dy,dw,lead⟩,st,rt,f,⟨?_,?_,?_⟩,?_⟩
  · intro p P q Q L
    exact (add_lt_add_iff_left _).2 L
  · intro p P q Q L U
    change R 1 (w+p) (w+q)
    rw [J'']
    exact (smallInterval_recurrence hR b1 aA bi j p q (YB p P).1 L.le
      (((YB q Q).2.trans S.1.le).trans_eq K.symm)).1.2 U
  · intro p P q Q L U
    change R 2 (w+p) (w+q)
    rw [J'']
    exact (smallInterval_recurrence hR b1 aA bi j p q (YB p P).1 L.le
      (((YB q Q).2.trans S.1.le).trans_eq K.symm)).2.2 U
  · intro p P
    exact ⟨(add_le_add_iff_left _).2 (one_le_iff_pos.2 (YB p P).1),
      (add_le_add_iff_left _).2 (YB p P).2⟩

#print axioms least_inclusive_tail_normalizes
#print axioms exact_cycle_realizes_inclusive_tail_demand
end
end LogicUnity.CrossRepo.DotWilkenBridgeInclusiveRoomDemand
