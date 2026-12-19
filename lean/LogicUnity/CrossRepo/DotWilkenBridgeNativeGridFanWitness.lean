import LogicUnity.CrossRepo.DotWilkenBridgeNativeBarTowerBounds
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryNativeWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeGridFanWitness
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows2_rows1)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence
open DotWilkenBridgeRelativeGridChainTowers DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeAllNonterminalWidths
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 1350000

def PureFanUnder (R : Rows) (n : Nat) (u : O) : Prop :=
  ∃ v : O, ∃ l : List O, l.length=n ∧ l.Pairwise (fun x y=>x<y ∧ R 1 x y) ∧
    ∀ x∈l, v<x ∧ x≤u ∧ R 2 v x

private theorem limit_power_cap_ge_base_mul {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aa : a<A) (E : (ω:O)^a=a) (L : IsSuccLimit e)
    (B : a*e<nextEps a) (H : (ω:O)^e<muVal R a) :
    a*e≤powerCap R a e := by
  have a0 := (admissible_epsilon E).1.pos
  obtain ⟨X,Y⟩ := has_below_nextEps (addIndec_of_eps E) (NativeMuFirstLevel.nextEps_spec a) B
  have W : a*e≤relativeWallIndex a (a*e) := (le_relKappa X).trans (relKappa_le_relLh a0 Y)
  have I := nonterminal_limit_cap_exact hR aa E L H
  by_cases C : ∃ j,relativeWallIndex a (a*e)=a*(j+1)
  · exact W.trans_eq (I.1 C).symm
  · exact W.trans (le_self_add.trans_eq (I.2 C).symm)

theorem arbitrary_pure_fans_below_first_host {R : Rows} (hR : presents (·≤2) false R)
    (n : Nat) :
    ∃ u<nativeChainIndex 1, PureFanUnder R n u := by
  let a := nativeChainIndex 1
  have aa := nativeChainIndex_lt_A 1
  obtain ⟨K,H,_,_⟩ := NativeMuFirstLevel.nativeChainIndex_one_data hR
  have Ka : kappaVal R a=a := K
  have E : (ω:O)^a=a :=
    (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have cE := nextEps_isEps a
  obtain ⟨l,len,G,L⟩ := arbitrary_relative_grid_chains E n
  let t := l.toFinset.sup id
  have tC : t<nextEps a := (Finset.sup_lt_iff (a1.pos.trans (lt_nextEps a))).2
    (fun x hx=>L x (List.mem_toFinset.1 hx))
  let e := t+ω
  have el : IsSuccLimit e := Ordinal.isSuccLimit_add t isSuccLimit_omega0
  have ec : e<nextEps a := (principal_of_eps cE) tC
    ((omega0_le_of_opow_self E).trans_lt (lt_nextEps a))
  let q : O := ω^e
  have Q : q<muVal R a := by
    rw [H]
    exact ((isNormal_opow one_lt_omega0).strictMono ec).trans_eq cE
  have W : a*e≤nuWidth R a q := by
    rw [normalized_native_width hR aa E K Q]
    have pq : logend q=e := by
      apply (isNormal_opow one_lt_omega0).strictMono.injective
      exact (opow_logend (opow_pos e omega0_pos).ne').trans
        (tEnd_of_principal (isPrincipal_add_omega0_opow e) (opow_pos e omega0_pos).ne')
    rw [pq]
    exact limit_power_cap_ge_base_mul hR aa E el ((epsMult₁₉ cE).1 (lt_nextEps a) ec) Q
  let v := nuVal R a q
  have vl : a≤v := K.symm.trans_le (nuVal_mem_nuSet hR a1 aa ai Q.le).1.1
  have vl2 : nuVal R a (q+1)≤lhVal a :=
    (nuVal_mem_nuSet hR a1 aa ai (add_one_le_of_lt Q)).1.2
  have nice (x) (hx : x∈l) : x<nuWidth R a q :=
    ((Finset.le_sup (f:=id) (List.mem_toFinset.2 hx)).trans_lt
      (lt_add_of_pos_right t omega0_pos)).trans_le
        ((one_mul e).symm.trans_le (mul_le_mul_left a1.le e) |>.trans W)
  have inside (x) (hx : x∈l) : v+x∈blockJBar R a q := by
    unfold blockJBar
    rw [if_pos Q,←nuWidth_endpoint hR aa E Q]
    exact ⟨le_self_add,(add_lt_add_iff_left _).2 (nice x hx)⟩
  have root2 (x) (hx : x∈l) : R 2 v (v+x) := by
    have V := (nuVal_mem_nuSet hR a1 aa ai Q.le).2.1
    have J : kappaVal R a∣x := K.symm ▸ (G.2 x hx).2
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai Q.le).2 ⟨inside x hx,dvd_add V J⟩
  have pairs (x y) (hx : x∈l) (hy : y∈l) (Z : x<y ∧ DotAnswerCoreWall.rel1 a x y) :
      v+x<v+y ∧ R 1 (v+x) (v+y) := by
    obtain ⟨i,I⟩ := (G.2 x hx).2
    obtain ⟨j,J⟩ := (G.2 y hy).2
    have ip : 0 < i := pos_iff_ne_zero.2 (fun N=>(G.2 x hx).1.ne' (by rw [I,N,mul_zero]))
    have B : v+kappaVal R a*j+0∈blockJBar R a q := by rw [Ka,add_zero,←J]; exact inside y hy
    have T := (native_grid_to_residual hR aa E Q.le (i:=i) (j:=j) (s:=0) ip
      (native_kappa_gt_one hR aa E).pos B).1.2
    have E0 : kIndex (0:O)=0 := by simpa using kIndex_nat 0
    simp only [E0,add_zero,K] at T
    change (DotAnswerCoreWall.rel1 a (a*i) (a*j) → R 1 (v+a*i) (v+a*j)) at T
    rw [←I,←J] at T
    exact ⟨(add_lt_add_iff_left _).2 Z.1,T Z.2⟩
  let F := insert v ((l.map (v+·)).toFinset)
  have Y (x) (hx : x∈F) : a≤x ∧ x<lhVal a := by
    rcases Finset.mem_insert.1 hx with rfl|hp
    · have z := nuWidth_endpoint hR aa E Q
      have p : 0<nuWidth R a q := by
        obtain ⟨i,I⟩ := nuWidth_grid hR aa E Q
        rw [I]
        exact mul_pos (native_kappa_gt_one hR aa E).pos (lt_add_one i).pos
      exact ⟨vl,((lt_add_of_pos_right _ p).trans_eq z).trans_le vl2⟩
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      refine ⟨vl.trans le_self_add,?_⟩
      have J := inside y hy
      unfold blockJBar at J
      rw [if_pos Q] at J
      exact J.2.trans_le vl2
  have rr := (kappaVal_spec hR aa).2.1.1
  rw [K] at rr
  obtain ⟨f,P,FB,_⟩ := covering_lt_of_rowOne hR rr (fun x hx=>(Y x hx).2)
  let out := fun x : O=>f (v+x)
  let u := (l.map out).toFinset.sup id
  have vf : v∈F := Finset.mem_insert_self _ _
  have mf (x) (hx : x∈l) : v+x∈F :=
    Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map_of_mem hx))
  have BH : u<a := (Finset.sup_lt_iff a1.pos).2 fun x hx=>by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact FB _ (mf y hy)
  refine ⟨u,BH,f v,l.map out,by simp [len],?_,?_⟩
  · apply List.pairwise_map.2
    apply G.1.imp_of_mem
    intro x y hx hy Z
    have T := pairs x y hx hy Z
    exact ⟨P.1 _ (mf x hx) _ (mf y hy) T.1,P.2.1 _ (mf x hx) _ (mf y hy) T.2⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hy
    exact ⟨P.1 _ vf _ (mf x hx) (lt_add_of_pos_right _ (G.2 x hx).1),
      Finset.le_sup (f:=id) (List.mem_toFinset.2 (List.mem_map_of_mem hx)),
      P.2.2 _ vf _ (mf x hx) (root2 x hx)⟩

#print axioms arbitrary_pure_fans_below_first_host
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeGridFanWitness
