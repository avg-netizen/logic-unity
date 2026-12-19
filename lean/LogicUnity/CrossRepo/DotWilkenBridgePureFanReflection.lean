import LogicUnity.CrossRepo.DotWilkenBridgeNativeGridFanWitness
import LogicUnity.CrossRepo.DotWilkenBridgeNativeBarTowerBounds
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryNativeWall

namespace LogicUnity.CrossRepo.DotWilkenBridgePureFanReflection
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows2_rows1)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence
open DotWilkenBridgeRelativeGridChainTowers DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeNativeGridFanWitness
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeAllNonterminalWidths
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 1350000

/-- Reflect a marked grid fan that is strictly inside a native wall. -/
theorem reflected_grid_fan_before_base {R : Rows} (hR : presents (·≤2) false R)
    {a q : O} (aA : a<A) (E : (ω:O)^a=a) (Ka : kappaVal R a=a)
    (HQ : q≤muVal R a) (Vlt : nuVal R a q<lhVal a)
    (l : List O) (G : GridChain a l)
    (HY : ∀ x∈l,nuVal R a q+x∈blockJBar R a q)
    (HL : ∀ x∈l,nuVal R a q+x<lhVal a) :
    ∃ u<a,PureFanUnder R l.length u := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a q
  have aa := aA
  have vl : a≤v := Ka.symm.trans_le (nuVal_mem_nuSet hR a1 aa ai HQ).1.1
  have inside (x) (hx : x∈l) := HY x hx
  have root2 (x) (hx : x∈l) : R 2 v (v+x) := by
    have V := (nuVal_mem_nuSet hR a1 aa ai HQ).2.1
    have J : kappaVal R a∣x := Ka.symm ▸ (G.2 x hx).2
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai HQ).2 ⟨inside x hx,dvd_add V J⟩
  have pairs (x y) (hx : x∈l) (hy : y∈l) (Z : x<y ∧ DotAnswerCoreWall.rel1 a x y) :
      v+x<v+y ∧ R 1 (v+x) (v+y) := by
    obtain ⟨i,I⟩ := (G.2 x hx).2
    obtain ⟨j,J⟩ := (G.2 y hy).2
    have ip : 0 < i := pos_iff_ne_zero.2 (fun N=>(G.2 x hx).1.ne' (by rw [I,N,mul_zero]))
    have B : v+kappaVal R a*j+0∈blockJBar R a q := by rw [Ka,add_zero,←J]; exact inside y hy
    have T := (native_grid_to_residual hR aa E HQ (i:=i) (j:=j) (s:=0) ip
      (native_kappa_gt_one hR aa E).pos B).1.2
    have E0 : kIndex (0:O)=0 := by simpa using kIndex_nat 0
    simp only [E0,add_zero,Ka] at T
    change (DotAnswerCoreWall.rel1 a (a*i) (a*j) → R 1 (v+a*i) (v+a*j)) at T
    rw [←I,←J] at T
    exact ⟨(add_lt_add_iff_left _).2 Z.1,T Z.2⟩
  let F := insert v ((l.map (v+·)).toFinset)
  have Y (x) (hx : x∈F) : a≤x ∧ x<lhVal a := by
    rcases Finset.mem_insert.1 hx with rfl|hp
    · exact ⟨vl,Vlt⟩
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      exact ⟨vl.trans le_self_add,HL y hy⟩
  have rr := (kappaVal_spec hR aa).2.1.1
  rw [Ka] at rr
  obtain ⟨f,P,FB,_⟩ := covering_lt_of_rowOne hR rr (fun x hx=>(Y x hx).2)
  let out := fun x : O=>f (v+x)
  let u := (l.map out).toFinset.sup id
  have vf : v∈F := Finset.mem_insert_self _ _
  have mf (x) (hx : x∈l) : v+x∈F :=
    Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map_of_mem hx))
  have BH : u<a := (Finset.sup_lt_iff a1.pos).2 fun x hx=>by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact FB _ (mf y hy)
  refine ⟨u,BH,f v,l.map out,by simp,?_,?_⟩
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


#print axioms reflected_grid_fan_before_base
end
end LogicUnity.CrossRepo.DotWilkenBridgePureFanReflection
