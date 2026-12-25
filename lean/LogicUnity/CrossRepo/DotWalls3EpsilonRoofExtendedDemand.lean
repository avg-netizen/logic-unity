import LogicUnity.CrossRepo.DotWalls3EpsilonRoofTail
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q:ℕ} {D:PosDemand n q} {x y z:O}

/-- A nested row-two pair whose source reaches a genuinely later point. -/
def Continued (R:Rows) (n q:ℕ) (D:PosDemand n q) (x y z:O):Prop :=
  Nested R n q D x y∧y<z∧R 1 x z

noncomputable def nestTuple (x:O) (u:Fin (q+1)→O) (y:O) : Fin (q+3)→O :=
  fun i=>if i.val=0 then x else if h:i.val-1<q+1 then u ⟨i.val-1,h⟩ else y

theorem nestTuple_zero (x y:O) (u:Fin (q+1)→O):nestTuple x u y 0=x:=by simp [nestTuple]
theorem nestTuple_last (x y:O) (u:Fin (q+1)→O):nestTuple x u y (Fin.last (q+2))=y:=by
  unfold nestTuple
  rw [if_neg (by simp),dif_neg (by simp)]

theorem nestTuple_sat (hn:2≤n) (T:Nested R n q D x y) :
    ∃ u:Fin (q+3)→O,SatPos R n (q+2) (nestedDemand n q D) u∧u 0=x∧u (Fin.last (q+2))=y := by
  obtain ⟨two,w,sat,x0,wy⟩:=T
  refine ⟨nestTuple x w y,⟨?_,?_⟩,nestTuple_zero ..,nestTuple_last ..⟩
  · have xw : ∀ a, x < w a := fun a => x0.trans_le (sat.1.monotone (Fin.zero_le a))
    have wv : ∀ a, w a < y := fun a => (sat.1.monotone (Fin.le_last a)).trans_lt wy
    intro i j ij
    have ij : i.val < j.val := ij
    have := j.2
    unfold nestTuple
    split_ifs <;> first
      | omega
      | exact xw _
      | exact wv _
      | exact (xw 0).trans (wv 0)
      | exact sat.1 (by show _ - 1 < _ - 1; omega)
  · intro i j r d
    rcases of_decide_eq_true d with ⟨hi,hj,hr⟩|⟨a,b,hi,hj,d⟩
    · have i0:i=0:=Fin.ext hi
      have jl:j=Fin.last (q+2):=Fin.ext hj
      rw [i0,jl,nestTuple_zero,nestTuple_last,hr]
      exact two
    · have ha:=a.2
      have hb:=b.2
      simp only [nestTuple,hi,hj,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,ha,hb,dif_pos]
      exact sat.2 a b r d

theorem nestTuple_decode (hn:2≤n) {u:Fin (q+3)→O}
    (sat:SatPos R n (q+2) (nestedDemand n q D) u) :
    Nested R n q D (u 0) (u (Fin.last (q+2))) := by
  refine ⟨sat.2 0 (Fin.last _) ⟨1,by omega⟩ (decide_eq_true (Or.inl ⟨rfl,rfl,rfl⟩)),
    fun a=>u ⟨a.val+1,by omega⟩,
    ⟨fun a b ab=>sat.1 (by show a.val+1<b.val+1;have : a.val<b.val:=ab;omega),
     fun a b r d=>sat.2 _ _ r (decide_eq_true (Or.inr ⟨a,b,rfl,rfl,d⟩))⟩,
    sat.1 (by show 0<_;simp),sat.1 ?_⟩
  show q+1<q+2;omega

noncomputable def appendDemand (n q:ℕ) (D:PosDemand n q) : PosDemand n (q+1) :=
  fun i j r=>open Classical in decide ((i.val=0∧j.val=q+1∧r.val=0)∨
    ∃ a b:Fin (q+1),i.val=a.val∧j.val=b.val∧D a b r=true)

theorem append_sat (hn:1≤n) {u:Fin (q+1)→O} (sat:SatPos R n q D u)
    (yz:u (Fin.last q)<z) (T:R 1 (u 0) z) :
    ∃ v:Fin (q+2)→O,SatPos R n (q+1) (appendDemand n q D) v∧v (Fin.last (q+1))=z := by
  let v (i:Fin (q+2)):=if h:i.val<q+1 then u ⟨i.val,h⟩ else z
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · intro i j ij
    have lt:i.val<j.val:=ij
    have hi:i.val<q+1:=by have :=j.2;omega
    by_cases hj:j.val<q+1
    · simp only [v,dif_pos hi,dif_pos hj]
      exact sat.1 lt
    · simp only [v,dif_pos hi,dif_neg hj]
      exact (sat.1.monotone (Fin.le_last _)).trans_lt yz
  · intro i j r d
    rcases of_decide_eq_true d with ⟨hi,hj,hr⟩|⟨a,b,hi,hj,d⟩
    · simp only [v,hi,hj,hr,show 0<q+1 by omega,dif_pos,lt_irrefl,dif_neg]
      exact T
    · simp only [v,hi,hj,a.2,b.2,dif_pos]
      exact sat.2 a b r d
  · simp [v]

theorem append_decode (hn:1≤n) {v:Fin (q+2)→O}
    (sat:SatPos R n (q+1) (appendDemand n q D) v) :
    ∃ u:Fin (q+1)→O,SatPos R n q D u∧
      u (Fin.last q)<v (Fin.last (q+1))∧R 1 (u 0) (v (Fin.last (q+1))) := by
  let u (a:Fin (q+1)):=v ⟨a.val,by omega⟩
  refine ⟨u,⟨fun a b ab=>sat.1 (by exact ab),fun a b r d=>sat.2 _ _ r (decide_eq_true (Or.inr ⟨a,b,rfl,rfl,d⟩))⟩,
    sat.1 (by show q<q+1;omega),?_⟩
  exact sat.2 0 (Fin.last _) ⟨0,hn⟩ (decide_eq_true (Or.inl ⟨rfl,rfl,rfl⟩))

noncomputable def continuedDemand (n q:ℕ) (D:PosDemand n q):PosDemand n (q+3) :=
  appendDemand n (q+2) (nestedDemand n q D)

theorem continued_value (hn:2≤n) (H:∃ x y z, Continued R n q D x y z) :
    ∃ v ∈ PosMinSet R n,(∃ x y,Continued R n q D x y v)∧
      ∀ x y z,Continued R n q D x y z→v≤z := by
  let V:Set O:={z|∃ x y,Continued R n q D x y z}
  have ne:V.Nonempty:=by obtain ⟨x,y,z,h⟩:=H;exact ⟨z,x,y,h⟩
  have least:∀ x y z,Continued R n q D x y z→sInf V≤z:=fun x y z h=>csInf_le' ⟨x,y,h⟩
  refine ⟨sInf V,⟨q+3,continuedDemand n q D,?_,?_⟩,csInf_mem ne,least⟩
  · obtain ⟨x,y,nest,yz,T⟩:∃ x y,Continued R n q D x y (sInf V):=csInf_mem ne
    obtain ⟨u,sat,hx,hy⟩:=nestTuple_sat hn nest
    exact append_sat (by omega) sat (hy.symm ▸ yz) (hx.symm ▸ T)
  · intro v sat
    obtain ⟨u,sat',lt,one⟩:=append_decode (by omega) sat
    exact least _ _ _ ⟨nestTuple_decode hn sat',lt,one⟩

#print axioms continued_value
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
