import LogicUnity.CrossRepo.DotWilkenBridgeCofinalFanLimit
import LogicUnity.CrossRepo.RnDepthTwoPatterns

namespace LogicUnity.CrossRepo.DotWilkenBridgeDisjointRankReflection
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O)
open RnDepthTwo (Ex Ex.lt Ex.le Ex.guard Ex.comp rowOne_of_rowTwo)
open RnCarlsonIncompressible (IsCovering)
open RnKappaIndex (laws)
open RnSerialCalibration (rows_le rows2_rows1)
noncomputable section
set_option maxHeartbeats 1600000

/-- Disjoint linked pairs under one common row-two source.
The last completed pair can lie at or below the endpoint. -/
def Q (R : Rows) : ℕ→O→O→Prop
  | 0,c,d => c<d ∧ R 2 c d
  | j+1,c,d => (∃ y, (∃ x, Q R j c x ∧ x<y ∧ R 1 x y) ∧ R 2 c y ∧ y≤d) ∧ R 2 c d

theorem Q.lt {R : Rows} : ∀ {j : ℕ} {c d : O}, Q R j c d → c<d
  | 0,_,_, h => h.1
  | j+1,_,_,⟨⟨y,⟨x,h,hxy,_⟩,_,hld⟩,_⟩ => ((Q.lt h).trans hxy).trans_le hld

theorem Q.rowTwo {R : Rows} : ∀ {j : ℕ} {c d : O}, Q R j c d → R 2 c d
  | 0,_,_, h => h.2
  | j+1,_,_, h => h.2

theorem Q.rowOne {R : Rows} (hR : presents (·≤2) false R) {j : ℕ} {c d : O} (h : Q R j c d) :
    R 1 c d := rowOne_of_rowTwo hR h.rowTwo

theorem Q.ex {R : Rows} : ∀ j : ℕ, Ex R (Q R j)
  | 0 => Ex.lt.guard (k:=2) (by decide)
  | j+1 => by
    change Ex R (fun c d=> (∃ y, (∃ x, Q R j c x ∧ x<y ∧ R 1 x y) ∧ R 2 c y ∧ y≤d) ∧ R 2 c d)
    have h := ((Q.ex (R:=R) j).comp ((Ex.lt (rows:=R)).guard (k:=1) (by decide))
      (fun _ _ q=>q.1.le)).guard (k:=2) (by decide)
    simpa only [and_assoc] using (h.comp (Ex.le (rows:=R)) (fun _ _ h=>h)).guard (k:=2) (by decide)

theorem Q.extend {R : Rows} {j : ℕ} {c y d : O} (P : Q R j c y) (L : y≤d) (H : R 2 c d) :
    Q R j c d := by
  cases j with
  | zero => exact ⟨P.1.trans_le L,H⟩
  | succ j =>
    obtain ⟨⟨y',F,R,b⟩,_⟩ := P
    exact ⟨⟨y',F,R,b.trans L⟩,H⟩

theorem Q.cover_support {R : Rows} :
    ∀ {j : ℕ} {c d : O}, Q R j c d →
      ∃ S : Finset O, c∈S ∧ d∈S ∧ (∀ x∈S,x≤d) ∧
        ∀ f, IsCovering R S f → Q R j (f c) (f d)
  | 0,c,d,h => by
    refine ⟨{c,d},by simp,by simp,?_,?_⟩
    · intro x hx
      rcases (by simpa using hx : x=c ∨ x=d) with rfl|rfl
      · exact h.1.le
      · exact le_rfl
    · intro f F
      exact ⟨F.1 c (by simp) d (by simp) h.1,F.2.2 c (by simp) d (by simp) h.2⟩
  | j+1,c,d,⟨⟨y,⟨x,Qxy,xy,rx⟩,ry,yd⟩,rd⟩ => by
    classical
    obtain ⟨S,cS,xS,bS,FS⟩ := Q.cover_support Qxy
    let T := insert d (insert y S)
    have ST : S⊆T := (Finset.subset_insert y S).trans (Finset.subset_insert d _)
    have cT := ST cS
    have xT := ST xS
    have yT : y∈T := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    have dT : d∈T := Finset.mem_insert_self ..
    refine ⟨T,cT,dT,?_,?_⟩
    · intro z zT
      rcases Finset.mem_insert.1 zT with rfl|zM
      · exact le_rfl
      · rcases Finset.mem_insert.1 zM with rfl|zS
        · exact yd
        · exact (bS z zS).trans (xy.le.trans yd)
    · intro f F
      exact ⟨⟨f y,⟨f x,FS f (F.mono_set ST),F.1 _ xT _ yT xy,F.2.1 _ xT _ yT rx⟩,
        F.2.2 _ cT _ yT ry,(F.le_iff yT dT).2 yd⟩,F.2.2 _ cT _ dT rd⟩

theorem Q_alt_reflect {R : Rows} (hR : presents (·≤2) false R) {j : ℕ} {c d u : O}
    (P : Q R (j+1) c d) (U : u<c) :
    ∃ x y, u<x ∧ x<y ∧ y<c ∧ Q R j x y ∧ R 1 y c := by
  obtain ⟨⟨y,⟨x,Qx,xy,Rx⟩,R2,yd⟩,_⟩ := P
  obtain ⟨S,cS,xS,BS,CS⟩ := Q.cover_support Qx
  let T := insert u S
  have uT : u∈T := Finset.mem_insert_self ..
  have cT : c∈T := Finset.mem_insert_of_mem cS
  have xT : x∈T := Finset.mem_insert_of_mem xS
  have LT (z : O) (zT : z∈T) : z<y := by
    rcases Finset.mem_insert.1 zT with rfl|zS
    · exact U.trans ((Q.lt Qx).trans xy)
    · exact (BS z zS).trans_lt xy
  obtain ⟨f,G,link⟩ := ((RnSignedCovering313.forward hR c y).2 R2).2.1 T LT
  have F : IsCovering R T f := ⟨G.2.2.1,G.2.2.2.1,G.2.2.2.2⟩
  have G' := CS f (F.mono_set (Finset.subset_insert u S))
  have fu := G.2.1 u uT U
  refine ⟨f c,f x,?_ ,G'.lt,G.1 _ xT,G',?_⟩
  · exact fu ▸ F.1 _ uT _ cT U
  · exact link x xT (Q.lt Qx).le Rx

theorem Q_below_of_rowOne {R : Rows} (hR : presents (·≤2) false R) {j : ℕ} {c γ d u : O}
    (P : Q R j c γ) (G : γ<d) (R1 : R 1 γ d) (U : u<γ) :
    ∃ b'<γ,u<b' ∧ Q R j c b' := by
  obtain ⟨S,cS,gS,BS,CS⟩ := Q.cover_support P
  let T := insert u S
  have uT : u∈T := Finset.mem_insert_self ..
  have cT : c∈T := Finset.mem_insert_of_mem cS
  have gT : γ∈T := Finset.mem_insert_of_mem gS
  have LT (z : O) (zT : z∈T) : z<d := by
    rcases Finset.mem_insert.1 zT with rfl|zS
    · exact U.trans G
    · exact (BS z zS).trans_lt G
  obtain ⟨f,L,Fx,O,Rw,Rs⟩ := ((RnSignedCovering313.forward hR γ d).1 R1).2 T LT
  have Q' := CS f ((show IsCovering R T f from ⟨O,Rw,Rs⟩).mono_set (Finset.subset_insert u S))
  have UU := Fx u uT U
  have cc := Fx c cT P.lt
  exact ⟨f γ,L _ gT,UU ▸ O u uT γ gT U,cc ▸ Q'⟩

theorem fan_yields_Q {R : Rows} {n : ℕ} {c d : O} (P : c<d) (R2 : R 2 c d)
    (x y : Fin n→O)
    (F : ∀ i, c<x i ∧ x i<y i ∧ y i≤d ∧ R 2 c (x i) ∧ R 2 c (y i) ∧ R 1 (x i) (y i))
    (J : ∀ i k, i<k → y i<x k) :
    Q R n c d := by
  induction n generalizing d with
  | zero => exact ⟨P,R2⟩
  | succ n IH =>
    let i := Fin.last n
    have H := F i
    have pres :=  IH H.1 H.2.2.2.1
      (fun i : Fin n=>x i.castSucc) (fun i : Fin n=>y i.castSucc)
      (fun k=>⟨(F k.castSucc).1,(F k.castSucc).2.1,(J _ i (Fin.castSucc_lt_last k)).le,
        (F k.castSucc).2.2.2.1,(F k.castSucc).2.2.2.2⟩) (fun k l kl=>J _ _ kl)
    exact ⟨⟨y i,⟨x i,pres,H.2.1,H.2.2.2.2.2⟩,H.2.2.2.2.1,H.2.2.1⟩,R2⟩

#print axioms Q_alt_reflect
#print axioms Q_below_of_rowOne
#print axioms fan_yields_Q
end
end LogicUnity.CrossRepo.DotWilkenBridgeDisjointRankReflection
