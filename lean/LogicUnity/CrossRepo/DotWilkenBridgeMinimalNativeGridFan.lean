import LogicUnity.CrossRepo.DotWilkenBridgeNativeGridFanWitness
import LogicUnity.CrossRepo.DotWilkenBridgeLeastPureTail

namespace LogicUnity.CrossRepo.DotWilkenBridgeMinimalNativeGridFan
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open DotWilkenBridgePureLimitTail DotWilkenBridgePureTailReflection
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows2_rows1)
open DotWilkenBridgeNativeGridFanWitness DotWilkenBridgeRelativeGridChainTowers
open DotWilkenBridgeNativeBarTowerBounds DotWilkenBridgeEpsilonTowerEnvelope
open Alexander313.Carlson (coreBound)
noncomputable section
set_option maxHeartbeats 1850000

private theorem fan_transport {R : Rows} {n : Nat} {l : List O} {v u : O} (f : O→O)
    (len : l.length=n) (P : l.Pairwise (fun x y=>x<y ∧ R 1 x y))
    (A : ∀ x∈l, f v<f x ∧ f x≤u ∧ R 2 (f v) (f x))
    (C : ∀ x y, x∈l → y∈l → x<y ∧ R 1 x y → f x<f y ∧ R 1 (f x) (f y)) :
    PureFanUnder R n u := by
  refine ⟨f v,l.map f,by simpa using len,?_,?_⟩
  · exact List.pairwise_map.2 (P.imp_of_mem (fun hx hy G=>C _ _ hx hy G))
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hy
    exact A x hx

private theorem decrease_non_epsilon {R : Rows} (hR : presents (·≤2) false R)
    {n : Nat} {a v u : O} {l : List O} (aA : a<A) (kV : kappaVal R a<v)
    (Vu : v<u) (U : u≤lhVal a) (NE : ¬(ω:O)^a=a)
    (len : l.length=n) (P : l.Pairwise (fun x y=>x<y ∧ R 1 x y))
    (F : ∀ y∈l,v<y ∧ y≤u ∧ R 2 v y) :
    ∃ w<u,PureFanUnder R n w := by
  have ap : 0<a := by
    by_contra! Z
    have e := nonpos_iff_eq_zero.1 Z
    rw [e,lhVal_zero] at U
    exact Vu.not_ge (U.trans zero_le)
  obtain ⟨g,b,E,pow⟩ := exists_add_opow_last a ap
  have B : b<a := by
    have w := (Ordinal.right_le_opow b one_lt_omega0).trans pow
    refine w.lt_of_ne (fun n=>NE ?_)
    rw [←n]
    exact (pow.trans_eq n.symm).antisymm (Ordinal.right_le_opow b one_lt_omega0)
  have W : lhVal a=kappaVal R a+lhVal b := by
    rw [E]; exact lhVal_add_opow hR (E ▸ aA)
  let k := kappaVal R a
  let d := fun x : O=>x-k
  have V : k+d v=v := Ordinal.add_sub_cancel_of_le kV.le
  have D (x) (hx : x∈l) : k+d x=x := Ordinal.add_sub_cancel_of_le (kV.trans (F x hx).1).le
  have P0 (x) (X : k<x) : 0<d x :=
    pos_iff_ne_zero.2 fun Z=>X.not_ge (Ordinal.sub_eq_zero_iff_le.1 Z)
  have cmp (x y : O) (X : k<x) (XY : x<y) :
      (R 1 (k+d x) (k+d y) ↔ R 1 (d x) (d y)) ∧
      (R 2 (k+d x) (k+d y) ↔ R 2 (d x) (d y)) := by
    have E1 := Ordinal.add_sub_cancel_of_le X.le
    have E2 := Ordinal.add_sub_cancel_of_le (X.trans XY).le
    have O := (add_lt_add_iff_left k).1 (E1.trans_lt (XY.trans_eq E2.symm))
    exact min1_shift_iff hR (kappaVal_spec hR aA).1 (P0 x X) O.le
  refine ⟨lhVal b,(lhVal_lt_kappaVal_of_lt hR B aA).trans (kV.trans Vu),?_⟩
  apply fan_transport d len P
  · intro x hx
    have e := F x hx
    have P2 := (cmp v x kV e.1).2
    rw [V,D x hx] at P2
    exact ⟨(add_lt_add_iff_left k).1 (V.trans_lt (e.1.trans_eq (D x hx).symm)),
      (add_le_add_iff_left k).1 ((D x hx).trans_le ((e.2.1.trans U).trans_eq W)),P2.1 e.2.2⟩
  · intro x y hx hy E
    have P1 := (cmp x y (kV.trans (F x hx).1) E.1).1
    rw [D x hx,D y hy] at P1
    exact ⟨(add_lt_add_iff_left k).1 ((D x hx).trans_lt (E.1.trans_eq (D y hy).symm)),P1.1 E.2⟩

private theorem decrease_off_grid {R : Rows} (hR : presents (·≤2) false R)
    {n : Nat} {a v u : O} {l : List O} (aA : a<A) (E : (ω:O)^a=a)
    (kV : kappaVal R a≤v) (Vu : v<u) (nd : ¬kappaVal R a∣v)
    (len : l.length=n) (P : l.Pairwise (fun x y=>x<y ∧ R 1 x y))
    (F : ∀ y∈l,v<y ∧ y≤u ∧ R 2 v y) :
    ∃ w<u,PureFanUnder R n w := by
  let k := kappaVal R a
  let q := v/k
  let g := k*q
  let d := fun x : O=>x-g
  have kp := (native_kappa_gt_one hR aA E).pos
  have V := Ordinal.div_add_mod v k
  have GV : g≤v := le_self_add.trans_eq V
  have rV : d v=v%k := by
    change v-g=v%k
    calc
      v-g=(g+v%k)-g := congrArg (·-g) V.symm
      _=_ := Ordinal.add_sub_cancel _ _
  have rP : 0<d v := pos_iff_ne_zero.2 (fun N=>nd (Ordinal.dvd_iff_mod_eq_zero.2 (rV.symm.trans N)))
  have rK : d v<k := rV.trans_lt (Ordinal.mod_lt _ kp.ne')
  have T0 : g+d v=v := Ordinal.add_sub_cancel_of_le GV
  have D (x) (hx : x∈l) : g+d x=x := Ordinal.add_sub_cancel_of_le (GV.trans (F x hx).1.le)
  have P0 (x) (hx : x∈l) : d v<d x := (add_lt_add_iff_left g).1 (T0.trans_lt ((F x hx).1.trans_eq (D x hx).symm))
  have B0 (x) (hx : x∈l) : d x<k := by
    have L := positive_residual_cannot_leave_cell hR aA E rP rK
      (T0.symm ▸ rows2_rows1 hR (F x hx).2.2)
    exact (add_lt_add_iff_left _).1 ((D x hx).trans_lt L)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  refine ⟨k,kV.trans_lt Vu,?_⟩
  apply fan_transport d len P
  · intro x hx
    have RR := (smallInterval_recurrence hR a1 aA ai q (d v) (d x) rP (P0 x hx).le
      (B0 x hx).le).2.1
    change R 2 (g+d v) (g+d x) → _ at RR
    rw [T0,D x hx] at RR
    exact ⟨P0 x hx,(B0 x hx).le,RR (F x hx).2.2⟩
  · intro x y hx hy Z
    have O : d x<d y := (add_lt_add_iff_left g).1 ((D x hx).trans_lt (Z.1.trans_eq (D y hy).symm))
    have RR := (smallInterval_recurrence hR a1 aA ai q (d x) (d y) (rP.trans (P0 x hx)) O.le
      (B0 y hy).le).1
    change R 1 (g+d x) (g+d y) ↔ _ at RR
    rw [D x hx,D y hy] at RR
    exact ⟨O,RR.1 Z.2⟩

theorem least_pure_fan_yields_relative_grid_chain {R : Rows} (hR : presents (·≤2) false R)
    {n : Nat} (N : 0<n) :
    ∃ a<nativeChainIndex 1, (ω:O)^a=a ∧ ∃ ξ≤muVal R a, ∃ l : List O,
      l.length=n ∧ GridChain a l ∧
        ∀ x∈l, ∃ y∈blockJBar R a ξ,x=y-nuVal R a ξ := by
  obtain ⟨u,uh,U⟩ := arbitrary_pure_fans_below_first_host hR n
  let top : O := sInf {x | PureFanUnder R n x}
  have M : IsLeast {x | PureFanUnder R n x} top := isLeast_csInf ⟨u,U⟩
  obtain ⟨v,l,len,P,F⟩ := M.1
  have pick : ∃ x,x∈l := by
    cases l with
    | nil => simp at len; omega
    | cons x l => exact ⟨x,by simp⟩
  obtain ⟨x,xL⟩ := pick
  have Vt : v<top := (F x xL).1.trans_le (F x xL).2.1
  have ht := (M.2 U).trans_lt uh
  let h := nativeChainIndex 1
  have hA := nativeChainIndex_lt_A 1
  have hK := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
  have Vc : v<coreBound := (Vt.trans ht).trans (hK ▸ kappaVal_lt_coreBound hR hA)
  let a := kIndex v
  have aA := (kIndex_spec_of_lt_coreBound Vc).1
  have vC : v∈CompI R a := (kIndex_eq_iff_mem_compI hR aA).1 rfl
  have aH : a<h := by
    by_contra! J
    have T : kappaVal R h≤kappaVal R a := by
      rcases J.lt_or_eq with J|J
      · exact (kappaVal_strictMono hR J aA).le
      · rw [J]
    exact (Vt.trans ht).not_ge (hK ▸ T.trans vC.1)
  have W := (kappaVal_spec hR aA).2.1
  have Kv : R 1 (kappaVal R a) v := (laws hR).between W.1 vC.1 vC.2
  have All (x) (hx : x∈l) : x≤lhVal a := W.2 ((laws hR).trans Kv (rows2_rows1 hR (F x hx).2.2))
  have Ut : top≤lhVal a := M.2 ⟨v,l,len,P,fun x hx=>⟨(F x hx).1,All x hx,(F x hx).2.2⟩⟩
  have kv : kappaVal R a<v := vC.1.lt_of_ne (fun J=>
    RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (J ▸ (kappaVal_spec hR aA).1) (F x xL).1 (F x xL).2.2)
  have E : (ω:O)^a=a := by
    by_contra N
    obtain ⟨w,wu,U⟩ := decrease_non_epsilon hR aA kv Vt Ut N len P F
    exact wu.not_ge (M.2 U)
  have dv : kappaVal R a∣v := by
    by_contra N
    obtain ⟨w,wu,U⟩ := decrease_off_grid hR aA E vC.1 Vt N len P F
    exact wu.not_ge (M.2 U)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  obtain ⟨ξ,H,V⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 vC
  let s := nuVal R a ξ
  let d := fun x : O=>x-s
  have sv := DotWilkenBridgeNativeCellFold.in_bar_lower V
  have RV := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai H).2 ⟨V,dv⟩
  have Q (x) (hx : x∈l) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai H).1
    (presented_row_trans hR (by decide) RV (F x hx).2.2)
  have EQ (x) (hx : x∈l) : s+d x=x := Ordinal.add_sub_cancel_of_le (sv.trans (F x hx).1.le)
  have dp (x) (hx : x∈l) : 0<d x := pos_iff_ne_zero.2 (fun Z=>
    (sv.trans_lt (F x hx).1).not_ge (Ordinal.sub_eq_zero_iff_le.1 Z))
  have dd (x) (hx : x∈l) : a∣d x :=
    grid_sub a1.pos (K ▸ (Q x hx).2) (K ▸ (nuVal_mem_nuSet hR a1 aA ai H).2.1) (sv.trans (F x hx).1.le)
  refine ⟨a,aH,E,ξ,H,l.map d,by simp [len],⟨?_,?_⟩,?_⟩
  · apply List.pairwise_map.2
    apply P.imp_of_mem
    intro x y hx hy M
    have lt : d x<d y := (add_lt_add_iff_left _).1 ((EQ x hx).trans_lt (M.1.trans_eq (EQ y hy).symm))
    refine ⟨lt,?_⟩
    obtain ⟨i,qi⟩ := dd x hx
    obtain ⟨j,qj⟩ := dd y hy
    have ip : 0 < i := pos_iff_ne_zero.2 (fun Z=>(dp x hx).ne' (by rw [qi,Z,mul_zero]))
    have T : s+kappaVal R a*j+0∈blockJBar R a ξ := by rw [K,add_zero,←qj,EQ y hy]; exact (Q y hy).1
    have V := (native_grid_to_residual hR aA E H (i:=i) (j:=j) (s:=0) ip
      (native_kappa_gt_one hR aA E).pos T).1.1
    rw [K,add_zero,←qi,←qj,EQ x hx,EQ y hy,show kIndex (0:O)=0 from by simpa using kIndex_nat 0,
      add_zero] at V
    exact V M.2
  · intro y Y
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 Y
    exact ⟨dp x hx,dd x hx⟩
  · intro y Y
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 Y
    exact ⟨x,(Q x hx).1,rfl⟩

/-- No single finite marked tower height bounds every native epsilon
donor strictly below the first native three-chain host. -/
theorem arbitrary_native_tower_surpluses_below_first_host {R : Rows} (hR : presents (·≤2) false R)
    (n : Nat) :
    ∃ a<nativeChainIndex 1, (ω:O)^a=a ∧ tower a n<muVal R a := by
  obtain ⟨a,ah,E,ξ,H,l,len,L,Exist⟩ := least_pure_fan_yields_relative_grid_chain hR (show 0<n+4 by omega)
  have aA := ah.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah.le E
  refine ⟨a,ah,E,?_⟩
  by_contra! Bound
  have P (x) (hx : x∈l) : x<tower a (n+2) := by
    obtain ⟨y,hy,rfl⟩ := Exist x hx
    exact bounded_mu_bounds_raw_native_bar hR aA E K n Bound H hy
  have O := grid_chain_length_lt_tower E (n+2) l L P
  rw [len] at O
  omega

#print axioms least_pure_fan_yields_relative_grid_chain
#print axioms arbitrary_native_tower_surpluses_below_first_host
end
end LogicUnity.CrossRepo.DotWilkenBridgeMinimalNativeGridFan
