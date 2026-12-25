import LogicUnity.CrossRepo.DotWalls3EpsilonRoofLimitGlobal
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x y z t:O}
def P3Nested (R:Rows) (n q:ℕ) (D:PosDemand n q) (x y z:O):Prop :=
  Nested R n q D x y∧y<z∧R 1 y z

noncomputable def appendP3Demand (n q:ℕ) (D:PosDemand n q):PosDemand n (q+1):=
  fun i j r=>open Classical in decide ((i.val=q∧j.val=q+1∧r.val=0)∨
    ∃ a b:Fin (q+1),i.val=a.val∧j.val=b.val∧D a b r=true)

theorem append_p3_sat_keep {u:Fin (q+1)→O} (sat:SatPos R n q D u)
    (yz:u (Fin.last q)<z) (T:R 1 (u (Fin.last q)) z) :
    ∃ v:Fin (q+2)→O,SatPos R n (q+1) (appendP3Demand n q D) v∧v 0=u 0∧v (Fin.last (q+1))=z := by
  let v (i:Fin (q+2)):=if h:i.val<q+1 then u ⟨i.val,h⟩ else z
  refine ⟨v,⟨?_,?_⟩,?_,?_⟩
  · intro i j ij
    have lt:i.val<j.val:=ij
    have hi:i.val<q+1:=by have :=j.2;omega
    by_cases hj:j.val<q+1
    · simp only [v,dif_pos hi,dif_pos hj];exact sat.1 lt
    · simp only [v,dif_pos hi,dif_neg hj]
      exact (sat.1.monotone (Fin.le_last _)).trans_lt yz
  · intro i j r d
    rcases of_decide_eq_true d with ⟨hi,hj,hr⟩|⟨a,b,hi,hj,d⟩
    · simp only [v,hi,hj,hr,show q<q+1 by omega,dif_pos,lt_irrefl];exact T
    · simp only [v,hi,hj,a.2,b.2,dif_pos];exact sat.2 a b r d
  · simp [v]
  · simp [v]

theorem append_p3_decode_keep (hn:2≤n) {v:Fin (q+2)→O}
    (sat:SatPos R n (q+1) (appendP3Demand n q D) v) :
    ∃ u:Fin (q+1)→O,SatPos R n q D u∧u 0=v 0∧
      u (Fin.last q)<v (Fin.last (q+1))∧R 1 (u (Fin.last q)) (v (Fin.last (q+1))) := by
  let u (a:Fin (q+1)):=v ⟨a.val,by omega⟩
  refine ⟨u,⟨fun a b ab=>sat.1 (by exact ab),fun a b r d=>sat.2 _ _ r (decide_eq_true (Or.inr ⟨a,b,rfl,rfl,d⟩))⟩,rfl,
    sat.1 (by show q<q+1;omega),?_⟩
  exact sat.2 (Fin.castSucc (Fin.last q)) (Fin.last _) ⟨0,by omega⟩ (decide_eq_true (Or.inl ⟨rfl,rfl,rfl⟩))


noncomputable def p3Demand (n q:ℕ) (D:PosDemand n q):PosDemand n (q+3):=appendP3Demand n (q+2) (nestedDemand n q D)

theorem p3Tuple_sat (hn:2≤n) (T:P3Nested R n q D x y z):
    ∃ v:Fin (q+4)→O,SatPos R n (q+3) (p3Demand n q D) v∧v 0=x∧v (Fin.last (q+3))=z:=by
  obtain ⟨nest,yz,two⟩:=T
  obtain ⟨u,us,ux,uy⟩:=nestTuple_sat hn nest
  obtain ⟨v,vs,vx,vz⟩:=append_p3_sat_keep us (uy.symm ▸ yz) (uy.symm ▸ two)
  exact ⟨v,vs,vx.trans ux,vz⟩
theorem p3Tuple_decode (hn:2≤n) {v:Fin (q+4)→O}
    (sat:SatPos R n (q+3) (p3Demand n q D) v):
    ∃ y,P3Nested R n q D (v 0) y (v (Fin.last (q+3))) := by
  obtain ⟨u,us,ux,uy,two⟩:=append_p3_decode_keep hn sat
  exact ⟨u (Fin.last (q+2)),ux ▸ nestTuple_decode hn us,uy,two⟩

def P3Glued (R:Rows) (n q p:ℕ) (D:PosDemand n q) (E:PosDemand n p) (x y z t:O):Prop :=
  P3Nested R n q D x y z∧(∃ u:Fin (p+1)→O,SatPos R n p E u∧u 0=z∧u (Fin.last p)=t)∧R 1 x t

theorem P3Glued.bounds (H:P3Glued R n q p D E x y z t):x<y∧y<z∧z≤t:=by
  obtain ⟨⟨⟨_,w,sat,xw,wy⟩,yz,_⟩,⟨u,us,uz,ut⟩,_⟩:=H
  exact ⟨xw.trans_le ((sat.1.monotone (Fin.zero_le _)).trans wy.le),yz,by rw [←uz,←ut];exact us.1.monotone (Fin.zero_le _)⟩

noncomputable def p3GlueDemand (n q p:ℕ) (D:PosDemand n q) (E:PosDemand n p):PosDemand n (q+3+p):=
  spliceDemand n (q+1) p (p3Demand n q D) E

theorem p3_glueSat (hn:2≤n) (T:P3Glued R n q p D E x y z t):
    ∃ w:Fin (q+3+p+1)→O,SatPos R n (q+3+p) (p3GlueDemand n q p D E) w∧w (Fin.last (q+3+p))=t:=by
  obtain ⟨fork,⟨r,rs,rz,rt⟩,one⟩:=T
  obtain ⟨l,ls,lx,lz⟩:=p3Tuple_sat hn fork
  obtain ⟨w,ws,wt⟩:=splice_sat ls rs (lz.trans rz.symm) (lx.symm ▸ rt.symm ▸ one)
  exact ⟨w,ws,wt.trans rt⟩

theorem p3_glueDecode (hn:2≤n) {w:Fin (q+3+p+1)→O}
    (sat:SatPos R n (q+3+p) (p3GlueDemand n q p D E) w):
    ∃ x y z,P3Glued R n q p D E x y z (w (Fin.last (q+3+p))) := by
  obtain ⟨l,r,ls,rs,eq,last,one⟩:=splice_decode (by omega) sat
  obtain ⟨y,fork⟩:=p3Tuple_decode hn ls
  exact ⟨l 0,y,l (Fin.last (q+3)),fork,⟨r,rs,eq.symm,last⟩,last ▸ one⟩

theorem p3_glued_value (hn:2≤n) (H:∃ x y z t,P3Glued R n q p D E x y z t):
    ∃ v∈PosMinSet R n,(∃ x y z,P3Glued R n q p D E x y z v)∧∀ x y z t,P3Glued R n q p D E x y z t→v≤t := by
  let V:Set O:={t|∃ x y z,P3Glued R n q p D E x y z t}
  have ne:V.Nonempty:=by obtain ⟨x,y,z,t,h⟩:=H;exact ⟨t,x,y,z,h⟩
  have least:∀ x y z t,P3Glued R n q p D E x y z t→sInf V≤t:=fun x y z t h=>csInf_le' ⟨x,y,z,h⟩
  refine ⟨sInf V,⟨q+3+p,p3GlueDemand n q p D E,?_,?_⟩,csInf_mem ne,least⟩
  · obtain ⟨x,y,z,T⟩:∃ x y z,P3Glued R n q p D E x y z (sInf V):=csInf_mem ne
    exact p3_glueSat hn T
  · intro w sat
    obtain ⟨x,y,z,T⟩:=p3_glueDecode hn sat
    exact least _ _ _ _ T

#print axioms p3_glued_value
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
