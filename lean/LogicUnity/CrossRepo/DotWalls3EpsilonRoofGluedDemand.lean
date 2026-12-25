import LogicUnity.CrossRepo.DotWalls3EpsilonRoofAnchoredDemand
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x y z:O}

/-- The row-two source surrounds demand D, then reaches an
entire demand E glued at the pair's target. -/
def Glued (R:Rows) (n q p:ℕ) (D:PosDemand n q) (E:PosDemand n p) (x y z:O):Prop :=
  Nested R n q D x y∧(∃ u:Fin (p+1)→O,SatPos R n p E u∧u 0=y∧u (Fin.last p)=z)∧R 1 x z

theorem Glued.bounds (H:Glued R n q p D E x y z):x<y∧y≤z:=by
  obtain ⟨⟨_,w,sat,xw,wy⟩,⟨u,us,hy,hz⟩,_⟩:=H
  exact ⟨xw.trans_le ((sat.1.monotone (Fin.zero_le _)).trans wy.le),by rw [←hy,←hz];exact us.1.monotone (Fin.zero_le _)⟩

noncomputable def glueDemand (n q p:ℕ) (D:PosDemand n q) (E:PosDemand n p):PosDemand n (q+2+p):=
  fun i j r=>open Classical in decide ((i.val=0∧j.val=q+2+p∧r.val=0)∨
      (∃ a b:Fin (q+3),i.val=a.val∧j.val=b.val∧nestedDemand n q D a b r=true)∨
      (∃ a b:Fin (p+1),i.val=q+2+a.val∧j.val=q+2+b.val∧E a b r=true))

noncomputable def glueTuple (u:Fin (q+3)→O) (v:Fin (p+1)→O):Fin (q+2+p+1)→O:=
  fun i=>if h:i.val<q+3 then u ⟨i.val,h⟩ else v ⟨i.val-(q+2),by have :=i.2;omega⟩

theorem glueTuple_left (u:Fin (q+3)→O) (v:Fin (p+1)→O) (a:Fin (q+3)):
    glueTuple u v ⟨a.val,by have :=a.2;omega⟩=u a:=by simp [glueTuple,a.2]

theorem glueTuple_right (u:Fin (q+3)→O) (v:Fin (p+1)→O)
    (eq:u (Fin.last (q+2))=v 0) (a:Fin (p+1)):
    glueTuple u v ⟨q+2+a.val,by have :=a.2;omega⟩=v a:=by
  by_cases h:a=0
  · subst a
    simpa using (glueTuple_left u v (Fin.last (q+2))).trans eq
  have ap:0<a.val:=Nat.pos_of_ne_zero (fun e=>h (Fin.ext (by simpa using e)))
  simp only [glueTuple,dif_neg (show ¬ q+2+a.val<q+3 by omega)]
  apply congrArg v
  apply Fin.ext
  simp

theorem glue_sat (hn:2≤n) (H:Glued R n q p D E x y z):
    ∃ v:Fin (q+2+p+1)→O,SatPos R n (q+2+p) (glueDemand n q p D E) v∧v (Fin.last (q+2+p))=z := by
  obtain ⟨nest,⟨v,vs,vy,vz⟩,T⟩:=H
  obtain ⟨u,us,ux,uy⟩:=nestTuple_sat hn nest
  let f:=glueTuple u v
  have eq:u (Fin.last (q+2))=v 0:=uy.trans vy.symm
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i j ij
    have ij:i.val<j.val:=ij
    by_cases hi:i.val<q+3
    · by_cases hj:j.val<q+3
      · simp only [f,glueTuple,dif_pos hi,dif_pos hj];exact us.1 ij
      · simp only [f,glueTuple,dif_pos hi,dif_neg hj]
        have v0:v 0 < v ⟨j.val-(q+2),by have :=j.2;omega⟩:=vs.1 (by show 0<j.val-(q+2);omega)
        exact (us.1.monotone (Fin.le_last _)).trans_lt (eq.symm ▸ v0)
    · have hj:¬j.val<q+3:=by omega
      simp only [f,glueTuple,dif_neg hi,dif_neg hj]
      exact vs.1 (by show i.val-(q+2)<j.val-(q+2);omega)
  · intro i j r d
    rcases of_decide_eq_true d with ⟨hi,hj,hr⟩|⟨a,b,hi,hj,cond⟩|⟨a,b,hi,hj,cond⟩
    · have h0:i=0:=Fin.ext hi
      have hl:j=Fin.last (q+2+p):=Fin.ext hj
      rw [h0,hl,hr]
      have g0:f 0=u 0:=glueTuple_left u v 0
      have gl:f (Fin.last (q+2+p))=v (Fin.last p):=glueTuple_right u v eq (Fin.last p)
      rw [g0,gl,ux,vz];exact T
    · have ie:i=⟨a.val,by have :=a.2;omega⟩:=Fin.ext hi
      have je:j=⟨b.val,by have :=b.2;omega⟩:=Fin.ext hj
      rw [ie,je];simp only [f,glueTuple_left];exact us.2 a b r cond
    · have ie:i=⟨q+2+a.val,by have :=a.2;omega⟩:=Fin.ext hi
      have je:j=⟨q+2+b.val,by have :=b.2;omega⟩:=Fin.ext hj
      rw [ie,je];simp only [f,glueTuple_right u v eq];exact vs.2 a b r cond
  · exact (glueTuple_right u v eq (Fin.last p)).trans vz

theorem glue_decode (hn:2≤n) {v:Fin (q+2+p+1)→O}
    (sat:SatPos R n (q+2+p) (glueDemand n q p D E) v):
    ∃ x y,Glued R n q p D E x y (v (Fin.last (q+2+p))) := by
  let l (a:Fin (q+3)):=v ⟨a.val,by have :=a.2;omega⟩
  let r (a:Fin (p+1)):=v ⟨q+2+a.val,by have :=a.2;omega⟩
  have ls:SatPos R n (q+2) (nestedDemand n q D) l:=by
    refine ⟨fun a b ab=>sat.1 (by exact ab),fun a b j h=>?_⟩
    exact sat.2 _ _ j (decide_eq_true (Or.inr (Or.inl ⟨a,b,rfl,rfl,h⟩)))
  have rs:SatPos R n p E r:=by
    refine ⟨fun a b ab=>sat.1 (by show q+2+a.val<q+2+b.val;have :a.val<b.val:=ab;omega),fun a b j h=>?_⟩
    exact sat.2 _ _ j (decide_eq_true (Or.inr (Or.inr ⟨a,b,rfl,rfl,h⟩)))
  refine ⟨l 0,l (Fin.last (q+2)),nestTuple_decode hn ls,⟨r,rs,?_ ,rfl⟩,?_⟩
  · simp [r,l]
  · exact sat.2 0 (Fin.last _) ⟨0,by omega⟩ (decide_eq_true (Or.inl ⟨rfl,rfl,rfl⟩))

theorem glued_value (hn:2≤n) (H:∃ x y z,Glued R n q p D E x y z):
    ∃ v∈PosMinSet R n,(∃ x y,Glued R n q p D E x y v)∧∀ x y z,Glued R n q p D E x y z→v≤z := by
  let V:Set O:={z|∃ x y,Glued R n q p D E x y z}
  have ne:V.Nonempty:=by obtain ⟨x,y,z,h⟩:=H;exact ⟨z,x,y,h⟩
  have least:∀ x y z,Glued R n q p D E x y z→sInf V≤z:=fun x y z h=>csInf_le' ⟨x,y,h⟩
  refine ⟨sInf V,⟨q+2+p,glueDemand n q p D E,?_,?_⟩,csInf_mem ne,least⟩
  · obtain ⟨x,y,T⟩:∃ x y,Glued R n q p D E x y (sInf V):=csInf_mem ne
    exact glue_sat hn T
  · intro v sat
    obtain ⟨x,y,T⟩:=glue_decode hn sat
    exact least _ _ _ T

#print axioms glue_sat
#print axioms glue_decode
#print axioms glued_value
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
