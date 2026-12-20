import LogicUnity.CrossRepo.DotWilkenBridgeRestartCofinalPayload

namespace LogicUnity.CrossRepo.DotWilkenBridgeSeededTailNormalize
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows2_rows1)
open DotWilkenBridgeLeastPureTail DotWilkenBridgePureLimitTail
open DotWilkenBridgeRestartCofinalPayload AnswerCoreFirstChainThreshold
open Alexander313.Carlson (coreBound)
noncomputable section
set_option maxHeartbeats 2800000

def SeedMap (R : Rows) (Y : Finset O) (f : O→O) : Prop :=
  (∀ p∈Y,∀ q∈Y,p<q → f p<f q) ∧
  (∀ p∈Y,∀ q∈Y,p<q → R 1 p q → R 1 (f p) (f q)) ∧
  (∀ p∈Y,∀ q∈Y,p<q → R 2 p q → R 2 (f p) (f q))

def SeededTail (R : Rows) (Y : Finset O) (t : O) : Prop :=
  ∃ x u v, Tail4 R x u v t ∧ ∃ f : O→O,SeedMap R Y f ∧ ∀ p∈Y,x<f p ∧ f p≤t

private theorem strip_seeded_tail {R : Rows} {Y : Finset O} {k x u v t : O} {f : O→O}
    (kx : k<x) (T : Tail4 R x u v t) (F : SeedMap R Y f) (B : ∀ p∈Y,x<f p ∧ f p≤t)
    (Shift : ∀ α β : O,0<α → α<β → k+β≤t →
      (R 1 (k+α) (k+β) → R 1 α β) ∧ (R 2 (k+α) (k+β) → R 2 α β)) :
    SeededTail R Y (t-k) := by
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
  obtain ⟨xu,uv,vt,Ru,Rv,Rt⟩ := T
  have ut := uv.trans vt
  refine ⟨x-k,u-k,v-k,⟨lt' le_rfl xu,lt' xu.le uv,lt' (xu.trans uv).le vt,
    (cmp le_rfl xu ut.le).2 Ru,(cmp le_rfl (xu.trans uv) vt.le).2 Rv,
    (cmp xu.le ut le_rfl).1 Rt⟩,fun p=>f p-k,⟨?_,?_,?_⟩,?_⟩
  · intro p P q Q L
    exact lt' (B p P).1.le (F.1 p P q Q L)
  · intro p P q Q L H
    exact (cmp (B p P).1.le (F.1 p P q Q L) (B q Q).2).1 (F.2.1 p P q Q L H)
  · intro p P q Q L H
    exact (cmp (B p P).1.le (F.1 p P q Q L) (B q Q).2).2 (F.2.2 p P q Q L H)
  · intro p P
    exact ⟨lt' le_rfl (B p P).1,le' (B p P).1.le (B p P).2⟩

theorem least_seeded_tail_normalizes {R : Rows} (hR : presents (·≤2) false R)
    {Y : Finset O} {e : O} (B : e<nativeChainIndex 1) (M : IsLeast {u | SeededTail R Y u} e) :
    ∃ a<nativeChainIndex 1, TailHost R a ∧ e≤lhVal a ∧ kappaVal R a<e := by
  obtain ⟨x,y,z,T,f,F,S⟩ := M.1
  have xe := T.1.trans (T.2.1.trans T.2.2.1)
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
    K.2 ((laws hR).trans ((laws hR).trans rx (rows2_rows1 hR T.2.2.2.1)) T.2.2.2.2.2)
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
    have G := strip_seeded_tail kx T F S (fun p q P Q H=>⟨(sh p q P Q H).1.1,(sh p q P Q H).2.1⟩)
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
    have yD : y<d+k := positive_residual_cannot_leave_cell hR aA E rp rk
      (T0.symm ▸ rows2_rows1 hR T.2.2.2.1)
    let u := y-d
    have UD : d+u=y := Ordinal.add_sub_cancel_of_le (dx.trans T.1).le
    have uk : u<k := (add_lt_add_iff_left _).1 (UD.trans_lt yD)
    have up : 0<u := pos_iff_ne_zero.2 (fun O=>by rw [O,add_zero] at UD; exact (dx.trans T.1).ne UD)
    have eD : e<d+k := positive_residual_cannot_leave_cell hR aA E up uk (UD.symm ▸ T.2.2.2.2.2)
    obtain ⟨a1,ai⟩ := admissible_epsilon E
    have sh (p q : O) (p0 : 0<p) (pq : p<q) (Q : d+q≤e) :=
      smallInterval_recurrence hR a1 aA ai j p q p0 pq.le
        ((add_lt_add_iff_left d).1 (Q.trans_lt eD)).le
    have G := strip_seeded_tail dx T F S (fun p q P Q H=>⟨(sh p q P Q H).1.1,(sh p q P Q H).2.1⟩)
    have U : e-d<k := (add_lt_add_iff_left d).1
      ((Ordinal.add_sub_cancel_of_le (dx.le.trans xe.le)).trans_lt eD)
    exact (U.trans (kx.trans xe)).not_ge (M.2 G)
  exact ⟨a,aH,⟨aA,E,x,X,grid,y,z,e,T⟩,ed,X.1.trans_lt xe⟩

theorem seed_forces_cycle_limit_host_before_restart {R : Rows}
    (hR : presents (·≤2) false R) (Y : Finset O)
    (Y0 : ∀ p∈Y,0<p ∧ p<FirstChartBeyondCycle R) :
    ∃ a<FirstChartBeyondCycle R,TailHost R a ∧
      ∃ f : O→O,SeedMap R Y f ∧ ∀ p∈Y,0<f p ∧ f p≤lhVal a := by
  let β := FirstChartBeyondCycle R
  obtain ⟨x,u,v,t,P,T,f,B,S⟩ := first_restart_reflects_seeded_tail hR Y Y0
  have D : SeededTail R Y t := ⟨x,u,v,P,f,S,fun p hp=>
    ⟨P.1.trans (B p hp).1,((B p hp).2.trans P.2.2.1).le⟩⟩
  let e := sInf {s | SeededTail R Y s}
  have E : IsLeast {s | SeededTail R Y s} e := isLeast_csInf ⟨t,D⟩
  have eB : e<β := (E.2 D).trans_lt T
  have βH := firstChartBeyondCycle_lt_nativeChainIndex_one hR
  obtain ⟨a,aH,host,h,Ka⟩ := least_seeded_tail_normalizes hR (eB.trans βH) E
  obtain ⟨x',_,_,T',g,G,M⟩ := E.1
  have aB : a<β := by
    by_contra! O
    have K : kappaVal R β≤kappaVal R a := by
      rcases O.lt_or_eq with Q|Q
      · exact (kappaVal_strictMono hR Q host.1).le
      · rw [Q]
    have BW : kappaVal R β=β := (firstChartBeyondCycle_is_native_wall hR).1
    rw [BW] at K
    exact eB.not_ge (K.trans Ka.le)
  exact ⟨a,aB,host,g,G,fun p hp=>⟨zero_le.trans_lt (M p hp).1,(M p hp).2.trans h⟩⟩

#print axioms least_seeded_tail_normalizes
#print axioms seed_forces_cycle_limit_host_before_restart
end
end LogicUnity.CrossRepo.DotWilkenBridgeSeededTailNormalize

