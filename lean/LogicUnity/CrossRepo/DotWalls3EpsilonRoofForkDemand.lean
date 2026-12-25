import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondFork
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q:ℕ} {D:PosDemand n q} {x y z:O}

def ForkNested (R:Rows) (n q:ℕ) (D:PosDemand n q) (x y z:O):Prop :=
  Nested R n q D x y∧y<z∧R 2 x z

noncomputable def appendTwoDemand (n q:ℕ) (D:PosDemand n q):PosDemand n (q+1):=
  fun i j r=>open Classical in decide ((i.val=0∧j.val=q+1∧r.val=1)∨
    ∃ a b:Fin (q+1),i.val=a.val∧j.val=b.val∧D a b r=true)

theorem append_two_sat {u:Fin (q+1)→O} (sat:SatPos R n q D u)
    (yz:u (Fin.last q)<z) (T:R 2 (u 0) z):
    ∃ v:Fin (q+2)→O,SatPos R n (q+1) (appendTwoDemand n q D) v∧v (Fin.last (q+1))=z := by
  let v (i:Fin (q+2)):=if h:i.val<q+1 then u ⟨i.val,h⟩ else z
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · intro i j ij
    have lt:i.val<j.val:=ij
    have hi:i.val<q+1:=by have :=j.2;omega
    by_cases hj:j.val<q+1
    · simp only [v,dif_pos hi,dif_pos hj];exact sat.1 lt
    · simp only [v,dif_pos hi,dif_neg hj];exact (sat.1.monotone (Fin.le_last _)).trans_lt yz
  · intro i j r d
    rcases of_decide_eq_true d with ⟨hi,hj,hr⟩|⟨a,b,hi,hj,d⟩
    · simp only [v,hi,hj,hr,show 0<q+1 by omega,dif_pos,lt_irrefl];exact T
    · simp only [v,hi,hj,a.2,b.2,dif_pos];exact sat.2 a b r d
  · simp [v]

theorem append_two_decode (hn:2≤n) {v:Fin (q+2)→O}
    (sat:SatPos R n (q+1) (appendTwoDemand n q D) v):
    ∃ u:Fin (q+1)→O,SatPos R n q D u∧u (Fin.last q)<v (Fin.last (q+1))∧R 2 (u 0) (v (Fin.last (q+1))) := by
  let u (a:Fin (q+1)):=v ⟨a.val,by omega⟩
  refine ⟨u,⟨fun a b ab=>sat.1 (by exact ab),fun a b r d=>sat.2 _ _ r (decide_eq_true (Or.inr ⟨a,b,rfl,rfl,d⟩))⟩,
    sat.1 (by show q<q+1;omega),?_⟩
  exact sat.2 0 (Fin.last _) ⟨1,by omega⟩ (decide_eq_true (Or.inl ⟨rfl,rfl,rfl⟩))

noncomputable def forkDemand (n q:ℕ) (D:PosDemand n q):PosDemand n (q+3):=
  appendTwoDemand n (q+2) (nestedDemand n q D)

theorem fork_value (hn:2≤n) (H:∃ x y z,ForkNested R n q D x y z):
    ∃ v∈PosMinSet R n,(∃ x y,ForkNested R n q D x y v)∧∀ x y z,ForkNested R n q D x y z→v≤z := by
  let V:Set O:={z|∃ x y,ForkNested R n q D x y z}
  have ne:V.Nonempty:=by obtain ⟨x,y,z,h⟩:=H;exact ⟨z,x,y,h⟩
  have least:∀ x y z,ForkNested R n q D x y z→sInf V≤z:=fun x y z h=>csInf_le' ⟨x,y,h⟩
  refine ⟨sInf V,⟨q+3,forkDemand n q D,?_,?_⟩,csInf_mem ne,least⟩
  · obtain ⟨x,y,nest,yz,T⟩:∃ x y,ForkNested R n q D x y (sInf V):=csInf_mem ne
    obtain ⟨u,sat,hx,hy⟩:=nestTuple_sat hn nest
    exact append_two_sat sat (hy.symm ▸ yz) (hx.symm ▸ T)
  · intro v sat
    obtain ⟨u,sat',lt,two⟩:=append_two_decode hn sat
    exact least _ _ _ ⟨nestTuple_decode hn sat',lt,two⟩

#print axioms fork_value
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
