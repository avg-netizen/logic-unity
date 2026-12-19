import LogicUnity.CrossRepo.DotWilkenBridgePairedCofinality
import LogicUnity.CrossRepo.DotWilkenBridgePureFanRelocation

namespace LogicUnity.CrossRepo.DotWilkenBridgeExactPureFan
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows2_rows1)
open DotWilkenBridgeFirstHostFanSupremum DotWilkenBridgePairedCofinality
open DotWilkenBridgePairedFanLandmarks DotWilkenBridgeExactRelativeGridFan
open DotWilkenBridgeNativeGridFanWitness DotWilkenBridgePureFanRelocation
open DotWilkenBridgeNativeCellFold
noncomputable section
set_option maxHeartbeats 2100000

private theorem reflect_arbitrary_pure_fan {R : Rows} (hR : presents (·≤2) false R)
    {a u v : O} {n : Nat} {l : List O}
    (aA : a<A) (K : kappaVal R a=a) (ap : 0<a)
    (uv : u<lhVal a) (av : a≤v) (vu : v≤u) (Len : l.length=n)
    (F : l.Pairwise (fun x y=>x<y ∧ R 1 x y))
    (G : ∀ x∈l,v<x ∧ x≤u ∧ R 2 v x) :
    ∃ z<a,PureFanUnder R n z := by
  let S := insert v l.toFinset
  have H (x) (hx : x∈S) : a≤x ∧ x<lhVal a := by
    rcases Finset.mem_insert.1 hx with rfl|J
    · exact ⟨av,vu.trans_lt uv⟩
    · have P := G x (List.mem_toFinset.1 J)
      exact ⟨av.trans P.1.le,P.2.1.trans_lt uv⟩
  have rr := (kappaVal_spec hR aA).2.1.1
  rw [K] at rr
  obtain ⟨f,P,FB,_⟩ := covering_lt_of_rowOne hR rr (fun x hx=>(H x hx).2)
  let z := (l.map f).toFinset.sup id
  have hv : v∈S := Finset.mem_insert_self ..
  have hs (x) (hx : x∈l) : x∈S := Finset.mem_insert_of_mem (List.mem_toFinset.2 hx)
  refine ⟨z,(Finset.sup_lt_iff ap).2 ?_,f v,l.map f,by simp [Len],?_,?_⟩
  · intro y Y
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 Y)
    exact FB _ (hs x hx)
  · apply List.pairwise_map.2
    exact F.imp_of_mem fun {x y} X Y J=>⟨P.1 _ (hs _ X) _ (hs _ Y) J.1,
      P.2.1 _ (hs _ X) _ (hs _ Y) J.2⟩
  · intro y Y
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 Y
    obtain ⟨L,_,T⟩ := G x hx
    exact ⟨P.1 _ hv _ (hs _ hx) L,
      Finset.le_sup (f:=id) (List.mem_toFinset.2 Y),P.2.2 _ hv _ (hs _ hx) T⟩

theorem native_minimum_pure_fan_top_exact {R : Rows} (hR : presents (·≤2) false R)
    (n : Nat) (u : O) : PureFanUnder R (n+2) u ↔ lhVal (nBase R n)≤u := by
  let a := nBase R n
  let q := fanCut a n
  let v := nuVal R a q
  obtain ⟨M,aH⟩ := minimum_fan_host hR (n+1)
  have E : IsEps a := M.1.2.1
  have aA : a<A := M.1.1
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  change kappaVal R a=a at K
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  constructor
  · intro U
    by_contra! UL
    have stop (w : O) (wa : w<a) (F : PureFanUnder R (n+2) w) : False := by
      obtain ⟨b,bw,Be,G⟩ := pure_fan_yields_smaller_relative_host hR (by omega : 0<n+2)
        (wa.trans aH) F
      have B : FanHost R (n+1) b := ⟨(bw.trans wa).trans aA,Be,G⟩
      exact (bw.trans wa).not_ge (M.2 B)
    obtain ⟨s,l,len,P,G⟩ := U
    have non : ∃ x,x∈l := by
      cases l with
      | nil => simp at len
      | cons x l => exact ⟨x,by simp⟩
    obtain ⟨x,hx⟩ := non
    have su := (G x hx).1.le.trans (G x hx).2.1
    by_cases as' : a≤s
    · obtain ⟨w,W,F⟩ := reflect_arbitrary_pure_fan hR aA K a1.pos UL as' su len P G
      exact stop w W F
    · have sa := lt_of_not_ge as'
      have sc := sa.trans (K ▸ kappaVal_lt_coreBound hR aA)
      let c := kIndex s
      have cA := (kIndex_spec_of_lt_coreBound sc).1
      have sC : s∈CompI R c := (kIndex_eq_iff_mem_compI hR cA).1 rfl
      have ca : c<a := by
        by_contra! J
        have T : kappaVal R a≤kappaVal R c := by
          rcases J.lt_or_eq with J|J
          · exact (kappaVal_strictMono hR J cA).le
          · rw [J]
        exact sa.not_ge (K ▸ T.trans sC.1)
      have W := (kappaVal_spec hR cA).2.1
      have Rs := (laws hR).between W.1 sC.1 sC.2
      have Z : lhVal c<a := K ▸ lhVal_lt_kappaVal_of_lt hR ca aA
      exact stop (lhVal c) Z ⟨s,l,len,P,fun y Y=>
        ⟨(G y Y).1,W.2 ((laws hR).trans Rs (rows2_rows1 hR (G y Y).2.2)),(G y Y).2.2⟩⟩
  · intro U
    obtain ⟨Q,L⟩ := native_fan_minimum_cut_and_wall hR n
    change muVal R a=q at Q
    change lhVal a=v+leastRack a (n+1) at L
    have Q' : q≤muVal R a := Q.ge
    obtain ⟨l,len,G,F⟩ := grid_chain_minimum_attained E (n+1)
    have inside (x) (hx : x∈l) : v+x∈blockJBar R a q := by
      unfold blockJBar
      rw [if_neg Q.symm.not_lt]
      exact ⟨le_self_add,((add_le_add_iff_left _).2 (F x hx)).trans_eq L.symm⟩
    have root2 (x) (hx : x∈l) : R 2 v (v+x) :=
      (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai Q').2
        ⟨inside x hx,dvd_add (nuVal_mem_nuSet hR a1 aA ai Q').2.1 (K.symm ▸ (G.2 x hx).2)⟩
    have pair (x y) (hx : x∈l) (hy : y∈l) (Z : x<y ∧ DotAnswerCoreWall.rel1 a x y) :
        v+x<v+y ∧ R 1 (v+x) (v+y) := by
      obtain ⟨i,I⟩ := (G.2 x hx).2
      obtain ⟨j,J⟩ := (G.2 y hy).2
      have ip : 0 < i := pos_iff_ne_zero.2 (fun N=>(G.2 x hx).1.ne' (by rw [I,N,mul_zero]))
      have B : v+kappaVal R a*j+0∈blockJBar R a q := by rw [K,add_zero,←J]; exact inside y hy
      have T := (native_grid_to_residual hR aA E Q' (i:=i) (j:=j) (s:=0) ip
        (native_kappa_gt_one hR aA E).pos B).1.2
      have E0 : kIndex (0:O)=0 := by simpa using kIndex_nat 0
      simp only [E0,add_zero,K] at T
      change (DotAnswerCoreWall.rel1 a (a*i) (a*j) → R 1 (v+a*i) (v+a*j)) at T
      rw [←I,←J] at T
      exact ⟨(add_lt_add_iff_left _).2 Z.1,T Z.2⟩
    refine ⟨v,l.map (v+·),by simp [len],List.pairwise_map.2 (G.1.imp_of_mem (fun {x y}=>pair x y)),?_⟩
    intro y Y
    obtain ⟨x,X,rfl⟩ := List.mem_map.1 Y
    exact ⟨lt_add_of_pos_right _ (G.2 x X).1,
      ((add_le_add_iff_left _).2 (F x X)).trans (L.symm.le.trans U),root2 x X⟩

theorem native_pure_fan_minimum {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    IsLeast {u | PureFanUnder R (n+2) u}
      (nuVal R (nBase R n) (fanCut (nBase R n) n)+leastRack (nBase R n) (n+1)) := by
  have L : lhVal (nBase R n)=nuVal R (nBase R n) (fanCut (nBase R n) n)+leastRack (nBase R n) (n+1) :=
    (native_fan_minimum_cut_and_wall hR n).2
  rw [←L]
  exact ⟨(native_minimum_pure_fan_top_exact hR n _).2 le_rfl,
    fun u F=>(native_minimum_pure_fan_top_exact hR n u).1 F⟩

#print axioms native_minimum_pure_fan_top_exact
#print axioms native_pure_fan_minimum
end
end LogicUnity.CrossRepo.DotWilkenBridgeExactPureFan

