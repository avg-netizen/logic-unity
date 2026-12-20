import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryPowerWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeVariableRoofSyntax
open Ordinal Order OriginalProblems.Patterns Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open RnDepthTwo (Ex ren ren_eval ren_scope eval_congr)
open DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeStackedRoofSyntax
open DotWilkenBridgeSeedFamilyExtension (Leaf)
open DotWilkenBridgePromotedTail (PositiveTransport)
open private baseMatrix baseMatrix_scope baseMatrix_eval boundsThrough boundsThrough_scope boundsThrough_eval from
  LogicUnity.CrossRepo.DotWilkenBridgeStackedRoofSyntax
noncomputable section
set_option maxHeartbeats 3200000

def Gap (n : Nat) (s e : O) : Prop := s+(n:O)≤e

theorem gap_succ {n : Nat} {s e : O} :
    Gap (n+1) s e ↔ ∃ t,s<t ∧ Gap n t e := by
  have H : s+((n+1:Nat):O)=(s+1)+(n:O) := by
    have E : (((n+1:Nat):O))=1+(n:O) := by
      rw [Nat.add_comm n 1,Nat.cast_add,Nat.cast_one]
    rw [E,add_assoc]
  unfold Gap
  rw [H]
  exact ⟨fun J=>⟨s+1,lt_add_one _,J⟩,fun ⟨t,L,J⟩=>
    (add_le_add_left (Order.add_one_le_of_lt L) _).trans J⟩

theorem gap_ex (n : Nat) (R : Rows) : Ex R (Gap n) := by
  induction n with
  | zero =>
    have H : Gap 0 = (fun (u e : O)=>u≤e) := by
      funext u e
      simp [Gap]
    rw [H]
    exact Ex.le
  | succ n IH =>
    obtain ⟨k,p,P,F⟩ := Ex.lt.comp IH (fun _ _ W=>(le_self_add.trans W))
    exact ⟨k,p,P,fun _ _=>(gap_succ).trans (F _ _)⟩

theorem gap_moves_increasing {n : Nat} {s e : O} {f : O→O} (H : Gap n s e)
    (F : ∀ x y,s≤x → x<y → y≤e → f x<f y) : Gap n (f s) (f e) := by
  induction n generalizing s with
  | zero =>
    have h : s≤e := le_self_add.trans H
    rcases h.lt_or_eq with L|rfl
    · simpa only [Gap,Nat.cast_zero,add_zero] using (F _ _ le_rfl L le_rfl).le
    · simp [Gap]
  | succ n IH =>
    obtain ⟨u,SU,U⟩ := gap_succ.1 H
    exact gap_succ.2 ⟨f u,F _ _ le_rfl SU (le_self_add.trans U),
      IH U (fun x y X Y Z=>F x y (SU.le.trans X) Y Z)⟩

def BelowHead (P : RoofPredicate) (R : Rows) (x y : O) : Prop :=
  ∃ p,Head P R x p ∧ p<y

def Frame (k : Nat) (P : RoofPredicate) (R : Rows) (x e : O) : Prop :=
  ∃ y z s, RoofTail R x y z s e ∧ BelowHead P R x y ∧ Gap (k+1) s e

/-- One finite matrix: the old lower-head witnesses retain their own
upper bound y, while the independent roof-gap witnesses use e. -/
theorem variable_frame_ex {R : Rows} {P : RoofPredicate} (k : Nat)
    (HP : Ex R (Head P R)) : Ex R (Frame k P R) := by
  obtain ⟨m,p,PS,PF⟩ := HP.comp Ex.lt (fun _ _ H=>H.le)
  obtain ⟨n,q,QS,QF⟩ := gap_ex (k+1) R
  let g (j : Nat) := if j=m+1 then m+n+4 else if j=m then m+n else j
  let h (j : Nat) := if j=n+1 then m+n+2 else if j=n then m+n+3 else m+j
  have Gm (j : Nat) (J : j<m+2) : g j<m+n+5 := by dsimp [g]; split_ifs <;> omega
  have Hn (j : Nat) (J : j<n+2) : h j<m+n+5 := by dsimp [h]; split_ifs <;> omega
  let yI := m+n
  let zI := m+n+1
  let sI := m+n+2
  let eI := m+n+3
  let xI := m+n+4
  let M : Matrix := .conj (baseMatrix yI zI sI eI xI)
    (.conj (ren g (boundsThrough m m)) (.conj (ren g p) (ren h q)))
  have Scope : M.inScope (m+n+5) :=
    ⟨baseMatrix_scope (by dsimp [yI]; omega) (by dsimp [zI]; omega)
      (by dsimp [sI]; omega) (by dsimp [eI]; omega) (by dsimp [xI]; omega),
      ren_scope Gm _ (boundsThrough_scope (by omega) (by omega)),
      ren_scope Gm _ PS,ren_scope Hn _ QS⟩
  refine ⟨m+n+3,M,Scope,?_⟩
  intro x e
  constructor
  · rintro ⟨y,z,s,T,L,Q⟩
    obtain ⟨v,V,VY,VX,VP⟩ := (PF x y).1 L
    obtain ⟨w,W,WE,WS,WQ⟩ := (QF s e).1 Q
    let u (i : Nat) : O := if i<m then v i else if i<m+n then w (i-m)
      else if i=yI then y else if i=zI then z else if i=sI then s else if i=eI then e else x
    have UY : u yI=y := by dsimp [u,yI]; split_ifs <;> first | rfl | omega
    have UZ : u zI=z := by dsimp [u,yI,zI]; split_ifs <;> first | rfl | omega
    have US : u sI=s := by dsimp [u,yI,zI,sI]; split_ifs <;> first | rfl | omega
    have UE : u eI=e := by dsimp [u,yI,zI,sI,eI]; split_ifs <;> first | rfl | omega
    have UX : u xI=x := by dsimp [u,yI,zI,sI,eI,xI]; split_ifs <;> first | rfl | omega
    have VG (j : Nat) (J : j<m+2) : v j=u (g j) := by
      by_cases A : j<m
      · have D : j≠m+1 ∧ j≠m := by omega
        simp [g,D.1,D.2,u,A]
      · have A' : j=m ∨ j=m+1 := by omega
        rcases A' with Eq|Eq
        · rw [Eq]
          have D : m≠m+1 := by omega
          have J : g m=yI := by simp [g,D,yI]
          exact VY.trans ((congrArg u J).trans UY).symm
        · rw [Eq]
          simpa only [g,if_pos rfl,←show xI=m+n+4 from rfl,UX] using VX
    have WH (j : Nat) (J : j<n+2) : w j=u (h j) := by
      by_cases A : j<n
      · have D : j≠n+1 ∧ j≠n := by omega
        have K : ¬m+j<m := by omega
        have L : m+j<m+n := by omega
        simp [h,D.1,D.2,u,K,L]
      · have A' : j=n ∨ j=n+1 := by omega
        rcases A' with Eq|Eq
        · rw [Eq]
          have D : n≠n+1 := by omega
          have J : h n=eI := by simp [h,D,eI]
          exact WE.trans ((congrArg u J).trans UE).symm
        · rw [Eq]
          simpa only [h,if_pos rfl,←show sI=m+n+2 from rfl,US] using WS
    refine ⟨u,?_,UE,UX,?_⟩
    · intro i I
      by_cases F : i<m
      · simpa only [u,if_pos F] using (V i F).trans
          (T.1.2.1.trans (T.1.2.2.1.trans T.2.1)).le
      · by_cases J : i<m+n
        · simpa only [u,if_neg F,if_pos J] using W (i-m) (by omega)
        · have K : i=yI ∨ i=zI ∨ i=sI := by dsimp [yI,zI,sI]; omega
          rcases K with Eq|Eq|Eq
          · rw [Eq,UY]; exact (T.1.2.1.trans (T.1.2.2.1.trans T.2.1)).le
          · rw [Eq,UZ]; exact (T.1.2.2.1.trans T.2.1).le
          · rw [Eq,US]; exact T.2.1.le
    · change _∧_∧_∧_
      refine ⟨(baseMatrix_eval u _ _ _ _ _).2 (by rwa [UY,UZ,US,UE,UX]),?_,?_,?_⟩
      · rw [ren_eval]
        exact (eval_congr VG _ (boundsThrough_scope (by omega) (by omega))).1
          ((boundsThrough_eval v m m).2 (by simpa only [VY] using V))
      · rw [ren_eval]
        exact (eval_congr VG _ PS).1 VP
      · rw [ren_eval]
        exact (eval_congr WH _ QS).1 WQ
  · rintro ⟨u,U,UE,UX,T,GB,GP,HQ⟩
    have E : u eI=e := UE
    have X : u xI=x := UX
    let y := u yI
    let z := u zI
    let s := u sI
    have Bare : RoofTail R x y z s e := by
      simpa only [E,X] using (baseMatrix_eval u yI zI sI eI xI).1 T
    have YG : u (g m)=y := by
      have D : m≠m+1 := by omega
      simp [g,D,y,yI]
    have XG : u (g (m+1))=x := by simpa only [g,if_pos rfl] using X
    have EH : u (h n)=e := by
      have D : n≠n+1 := by omega
      simpa [h,D,eI] using E
    have SH : u (h (n+1))=s := by simp only [h,if_pos rfl,s,sI]
    have BV := (boundsThrough_eval (fun j=>u (g j)) m m).1 ((ren_eval g u _).1 GB)
    have First : BelowHead P R x y := (PF x y).2 ⟨fun j=>u (g j),
      (fun j J=>(BV j J).trans_eq YG),YG,XG,(ren_eval g u _).1 GP⟩
    have Last : Gap (k+1) s e := (QF s e).2 ⟨fun j=>u (h j),?_,EH,SH,(ren_eval h u _).1 HQ⟩
    · exact ⟨y,z,s,Bare,First,Last⟩
    · intro j J
      have D : j≠n+1 ∧ j≠n := by omega
      simpa [h,D.1,D.2] using U (m+j) (by omega)

theorem frame_transports {P : RoofPredicate} (k : Nat) (HP : Transports P)
    (Proper : ∀ R x e,P R x e→x≤e) : Transports (Frame k P) := by
  rintro R x e f ⟨y,z,s,T,⟨p,⟨r,XR,J⟩,PY⟩,Q⟩ F Row
  have YE := T.1.2.1.trans (T.1.2.2.1.trans T.2.1)
  have PE := PY.trans YE
  have rp := Proper R r p J
  have JP := HP J (fun l m L M N=>F l m (XR.le.trans L) M (N.trans PE.le))
    (fun l m L M N=>Row l m (XR.le.trans L) M (N.trans PE.le))
  have TP := roof_tail_maps_forward T F Row
  exact ⟨f y,f z,f s,TP,⟨f p,⟨f r,F x r le_rfl XR (rp.trans PE.le),JP⟩,
    F p y (XR.le.trans rp) PY YE.le⟩,
    gap_moves_increasing Q (fun l m L M N=>F l m
      (T.1.1.le.trans (T.1.2.1.le.trans (T.1.2.2.1.le.trans L))) M N)⟩

#print axioms gap_ex
#print axioms variable_frame_ex
#print axioms frame_transports
end
end LogicUnity.CrossRepo.DotWilkenBridgeVariableRoofSyntax
