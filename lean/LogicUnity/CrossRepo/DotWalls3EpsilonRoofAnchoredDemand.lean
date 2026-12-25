import LogicUnity.CrossRepo.DotWalls3EpsilonRoofTransLower
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q:ℕ} {D:PosDemand n q} {z:O}

noncomputable def prependDemand (n q:ℕ) (D:PosDemand n q):PosDemand n (q+1):=
  fun i j r=>open Classical in decide (∃ a b:Fin (q+1),i.val=a.val+1∧j.val=b.val+1∧D a b r=true)

theorem anchored_demand (pos:z∈PosMinSet R n):
    ∃ q,∃ D:PosDemand n q,IsPosMinOf R n q D z∧
      ∃ u:Fin (q+1)→O,SatPos R n q D u∧u 0=0∧u (Fin.last q)=z := by
  obtain ⟨q,D,least⟩:=pos
  obtain ⟨u,sat,uz⟩:=least.1
  rcases eq_zero_or_pos (u 0) with h|hp
  · exact ⟨q,D,least,u,sat,h,uz⟩
  let v (i:Fin (q+2)):=if i.val=0 then 0 else u ⟨i.val-1,by have :=i.2;omega⟩
  have vs:SatPos R n (q+1) (prependDemand n q D) v:=by
    refine ⟨?_,?_⟩
    · intro i j ij
      have ij:i.val<j.val:=ij
      have jnz:j.val≠0:=by omega
      by_cases iz:i.val=0
      · simp only [v,iz,if_true,jnz,if_false]
        exact hp.trans_le (sat.1.monotone (Fin.zero_le _))
      · simp only [v,iz,jnz,if_false]
        exact sat.1 (by show i.val-1<j.val-1;omega)
    · intro i j r d
      obtain ⟨a,b,hi,hj,d⟩:=of_decide_eq_true d
      simp only [v,hi,hj,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact sat.2 a b r d
  have v0:v 0=0:=by simp [v]
  have vl:v (Fin.last (q+1))=z:=by simpa [v,Fin.last] using uz
  refine ⟨q+1,prependDemand n q D,⟨⟨v,vs,vl⟩,?_⟩,v,vs,v0,vl⟩
  intro w ws
  let a (i:Fin (q+1)):=w ⟨i.val+1,by omega⟩
  have asat:SatPos R n q D a:=by
    refine ⟨fun i j ij=>ws.1 (by show i.val+1<j.val+1;have :i.val<j.val:=ij;omega),?_⟩
    intro i j r d
    exact ws.2 _ _ r (decide_eq_true ⟨i,j,rfl,rfl,d⟩)
  exact least.2 a asat

#print axioms anchored_demand
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
