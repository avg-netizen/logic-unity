import LogicUnity.CrossRepo.DotWalls3EpsilonRoofZLower
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p:ℕ} {E:PosDemand n p}
noncomputable def spliceDemand (n q p:ℕ) (F:PosDemand n (q+2)) (E:PosDemand n p):PosDemand n (q+2+p):=
  fun i j r=>open Classical in decide ((i.val=0∧j.val=q+2+p∧r.val=0)∨
      (∃ a b:Fin (q+3),i.val=a.val∧j.val=b.val∧F a b r=true)∨
      (∃ a b:Fin (p+1),i.val=q+2+a.val∧j.val=q+2+b.val∧E a b r=true))

theorem splice_sat {F:PosDemand n (q+2)} {u:Fin (q+3)→O} {v:Fin (p+1)→O}
    (us:SatPos R n (q+2) F u) (vs:SatPos R n p E v)
    (eq:u (Fin.last (q+2))=v 0) (T:R 1 (u 0) (v (Fin.last p))):
    ∃ w:Fin (q+2+p+1)→O,SatPos R n (q+2+p) (spliceDemand n q p F E) w∧w (Fin.last (q+2+p))=v (Fin.last p) := by
  let f:=glueTuple u v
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
      rw [g0,gl];exact T
    · have ie:i=⟨a.val,by have :=a.2;omega⟩:=Fin.ext hi
      have je:j=⟨b.val,by have :=b.2;omega⟩:=Fin.ext hj
      rw [ie,je];simp only [f,glueTuple_left];exact us.2 a b r cond
    · have ie:i=⟨q+2+a.val,by have :=a.2;omega⟩:=Fin.ext hi
      have je:j=⟨q+2+b.val,by have :=b.2;omega⟩:=Fin.ext hj
      rw [ie,je];simp only [f,glueTuple_right u v eq];exact vs.2 a b r cond
  · exact glueTuple_right u v eq (Fin.last p)

theorem splice_decode (hn:1≤n) {F:PosDemand n (q+2)} {v:Fin (q+2+p+1)→O}
    (sat:SatPos R n (q+2+p) (spliceDemand n q p F E) v):
    ∃ l:Fin (q+3)→O,∃ r:Fin (p+1)→O,SatPos R n (q+2) F l∧SatPos R n p E r∧l (Fin.last (q+2))=r 0∧r (Fin.last p)=v (Fin.last (q+2+p))∧R 1 (l 0) (r (Fin.last p)) := by
  let l (a:Fin (q+3)):=v ⟨a.val,by have :=a.2;omega⟩
  let r (a:Fin (p+1)):=v ⟨q+2+a.val,by have :=a.2;omega⟩
  have ls:SatPos R n (q+2) F l:=by
    refine ⟨fun a b ab=>sat.1 (by exact ab),fun a b j h=>?_⟩
    exact sat.2 _ _ j (decide_eq_true (Or.inr (Or.inl ⟨a,b,rfl,rfl,h⟩)))
  have rs:SatPos R n p E r:=by
    refine ⟨fun a b ab=>sat.1 (by show q+2+a.val<q+2+b.val;have :a.val<b.val:=ab;omega),fun a b j h=>?_⟩
    exact sat.2 _ _ j (decide_eq_true (Or.inr (Or.inr ⟨a,b,rfl,rfl,h⟩)))
  refine ⟨l,r,ls,rs,?_,rfl,?_⟩
  · simp [r,l]
  · exact sat.2 0 (Fin.last _) ⟨0,hn⟩ (decide_eq_true (Or.inl ⟨rfl,rfl,rfl⟩))


#print axioms splice_sat
#print axioms splice_decode
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
