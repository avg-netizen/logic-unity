import LogicUnity.CrossRepo.DotWilkenBridgeCappedSuccessorIteration

namespace LogicUnity.CrossRepo.DotWilkenBridgeStackedRoofSyntax
open Ordinal Order OriginalProblems.Patterns Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open RnDepthTwo (Ex ren ren_eval ren_scope eval_congr)
open DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeSeedFamilyExtension (Leaf)
open DotWilkenBridgePromotedTail (PositiveTransport)
noncomputable section
set_option maxHeartbeats 2600000

def RoofPredicate := Rows→O→O→Prop

def Head (P : RoofPredicate) (R : Rows) (u e : O) : Prop :=
  ∃ x,u<x ∧ P R x e

def BareRoof (R : Rows) (x e : O) : Prop := ∃ y z s,RoofTail R x y z s e

def Enclose (P : RoofPredicate) (R : Rows) (x e : O) : Prop :=
  ∃ y z s,RoofTail R x y z s e ∧ ∃ p,Head P R x p ∧ p<y

def RoofStack : Nat→RoofPredicate
  | 0=>BareRoof
  | n+1=>Enclose (RoofStack n)

def Transports (P : RoofPredicate) : Prop :=
  ∀ {R : Rows} {x e : O} {f : O→O}, P R x e →
    (∀ p q,x≤p → p<q → q≤e → f p<f q) →
    (∀ p q,x≤p → p≤q → q≤e → (R 1 p q → R 1 (f p) (f q)) ∧
      (R 2 p q → R 2 (f p) (f q))) → P R (f x) (f e)

theorem Enclose.bare {P : RoofPredicate} {R : Rows} {x e : O}
    (T : Enclose P R x e) : BareRoof R x e := by
  obtain ⟨y,z,s,W,_⟩ := T
  exact ⟨y,z,s,W⟩

theorem stack_bare {n : Nat} {R : Rows} {x e : O} (T : RoofStack n R x e) : BareRoof R x e := by
  cases n with
  | zero => exact T
  | succ n => exact Enclose.bare T

theorem bare_lt {R : Rows} {x e : O} (H : BareRoof R x e) : x<e := by
  obtain ⟨y,z,s,⟨X,Y,Z,_,_,_⟩,S,_⟩ := H
  exact X.trans (Y.trans (Z.trans S))

theorem bare_row {R : Rows} {x e : O} (H : BareRoof R x e) : R 1 x e := by
  obtain ⟨_,_,_,_,_,R⟩ := H
  exact R

theorem roof_tail_maps_forward {R : Rows} {x y z s e : O} {f : O→O}
    (T : RoofTail R x y z s e)
    (F : ∀ p q,x≤p → p<q → q≤e → f p<f q)
    (Row : ∀ p q,x≤p → p≤q → q≤e → (R 1 p q → R 1 (f p) (f q)) ∧
      (R 2 p q → R 2 (f p) (f q))) : RoofTail R (f x) (f y) (f z) (f s) (f e) := by
  obtain ⟨⟨X,Y,Z,R1,R2,R3⟩,S,R4⟩ := T
  have Yx := X.le
  have Zx := X.le.trans Y.le
  have Sx := Zx.trans Z.le
  have Se := S.le
  have Ze := Z.le.trans Se
  have Ye := Y.le.trans Ze
  exact ⟨⟨F x y le_rfl X Ye,F y z Yx Y Ze,F z s Zx Z Se,
    (Row x y le_rfl X.le Ye).2 R1,(Row x z le_rfl (X.trans Y).le Ze).2 R2,
    (Row y s Yx (Y.trans Z).le Se).1 R3⟩,F s e Sx S le_rfl,
    (Row x e le_rfl (X.trans (Y.trans (Z.trans S))).le le_rfl).1 R4⟩

theorem stack_transports (n : Nat) : Transports (RoofStack n) := by
  induction n with
  | zero =>
    rintro R x e f ⟨y,z,s,T⟩ F Row
    exact ⟨f y,f z,f s,roof_tail_maps_forward T F Row⟩
  | succ n IH =>
    rintro R x e f ⟨y,z,s,T,p,⟨r,XR,In⟩,PY⟩ F Row
    have RP := bare_lt (stack_bare In)
    have TR : p<e := PY.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1))
    have IR := IH In (fun v w A B C=>F v w (XR.le.trans A) B (C.trans TR.le))
      (fun v w A B C=>Row v w (XR.le.trans A) B (C.trans TR.le))
    exact ⟨f y,f z,f s,roof_tail_maps_forward T F Row,f p,
      ⟨f r,F x r le_rfl XR (RP.trans TR).le,IR⟩,
      F p y (XR.trans RP).le PY (T.1.2.1.trans (T.1.2.2.1.trans T.2.1)).le⟩

private def baseMatrix (y z s e x : Nat) : Matrix :=
  .conj (.neg (.le y x))
  (.conj (.neg (.le z y))
  (.conj (.neg (.le s z))
  (.conj (.neg (.le e s))
  (.conj (.row 2 x y)
  (.conj (.row 2 x z)
  (.conj (.row 1 y s) (.row 1 x e)))))))

private theorem baseMatrix_scope {m y z s e x : Nat}
    (Y : y<m) (Z : z<m) (S : s<m) (E : e<m) (X : x<m) :
    (baseMatrix y z s e x).inScope m := by
  simp only [baseMatrix,Matrix.inScope,Y,Z,S,E,X,and_self]

private theorem baseMatrix_eval {R : Rows} (v : Nat→O) (y z s e x : Nat) :
    (baseMatrix y z s e x).eval R (·≤2) false v ↔
      RoofTail R (v x) (v y) (v z) (v s) (v e) := by
  simp only [baseMatrix,Matrix.eval,not_le,show (1:Nat)≤2 by decide,show (2:Nat)≤2 by decide,
    true_and,RoofTail,Tail4]
  tauto

theorem bare_roof_ex {R : Rows} : Ex R (BareRoof R) := by
  refine ⟨3,baseMatrix 0 1 2 3 4,baseMatrix_scope (by decide) (by decide) (by decide)
    (by decide) (by decide),?_⟩
  intro x e
  constructor
  · rintro ⟨y,z,s,T⟩
    let v (i : Nat) : O := if i=0 then y else if i=1 then z else if i=2 then s else if i=3 then e else x
    refine ⟨v,?_,by simp [v],by simp [v],(baseMatrix_eval v _ _ _ _ _).2 (by simpa [v] using T)⟩
    intro i I
    interval_cases i <;> simp [v]
    · exact (T.1.2.1.trans (T.1.2.2.1.trans T.2.1)).le
    · exact (T.1.2.2.1.trans T.2.1).le
    · exact T.2.1.le
  · rintro ⟨v,_,E,X,T⟩
    exact ⟨v 0,v 1,v 2,by simpa only [E,X] using (baseMatrix_eval v 0 1 2 3 4).1 T⟩

private def boundsThrough (j y : Nat) : Matrix := match j with
  | 0=>.le y y
  | k+1=>.conj (.le k y) (boundsThrough k y)

private theorem boundsThrough_scope {m j y : Nat} (J : j≤m) (Y : y<m) :
    (boundsThrough j y).inScope m := by
  induction j with
  | zero => exact ⟨Y,Y⟩
  | succ k IH => exact ⟨⟨by omega,Y⟩,IH (by omega)⟩

private theorem boundsThrough_eval {R : Rows} (v : Nat→O) (j y : Nat) :
    (boundsThrough j y).eval R (·≤2) false v ↔ ∀ k<j,v k≤v y := by
  induction j with
  | zero => simp [boundsThrough,Matrix.eval]
  | succ k IH =>
    change (v k≤v y ∧ (boundsThrough k y).eval R (·≤2) false v) ↔ _
    rw [IH]
    constructor
    · rintro ⟨E,A⟩ i I
      rcases (Nat.lt_succ_iff.1 I).lt_or_eq with L|rfl
      · exact A i L
      · exact E
    · intro A
      exact ⟨A k (Nat.lt_succ_self _),fun i I=>A i (Nat.lt_succ_of_lt I)⟩

theorem enclose_ex {P : RoofPredicate} {R : Rows} (X : Ex R (Head P R)) : Ex R (Enclose P R) := by
  obtain ⟨m,p,MS,MP⟩ := X.comp Ex.lt (fun _ _ H=>H.le)
  let g (j : Nat) := if j=m+1 then m+4 else j
  have GM (j : Nat) (J : j<m+2) : g j < m+5 := by dsimp [g]; split_ifs <;> omega
  refine ⟨m+3,.conj (baseMatrix m (m+1) (m+2) (m+3) (m+4)) (.conj (boundsThrough m m) (ren g p)),
    ⟨baseMatrix_scope (by omega) (by omega) (by omega) (by omega) (by omega),
      ⟨boundsThrough_scope (by omega) (by omega),ren_scope GM p MS⟩⟩,?_⟩
  intro x e
  constructor
  · rintro ⟨y,z,s,T,w,PW,W⟩
    obtain ⟨v,V,VY,VX,EV⟩ := (MP x y).1 ⟨w,PW,W⟩
    let u (i : Nat) := if i<m then v i else if i=m then y else if i=m+1 then z
      else if i=m+2 then s else if i=m+3 then e else x
    have Y : u m=y := by simp [u]
    have Z : u (m+1)=z := by simp [u]
    have S : u (m+2)=s := by dsimp [u]; split_ifs <;> first | rfl | omega
    have E : u (m+3)=e := by dsimp [u]; split_ifs <;> first | rfl | omega
    have U : u (m+4)=x := by dsimp [u]; split_ifs <;> first | rfl | omega
    refine ⟨u,?_,E,by simpa only [Nat.add_assoc] using U,?_⟩
    · intro j J
      by_cases K : j<m
      · simpa only [u,if_pos K] using (V j K).trans
          (T.1.2.1.trans (T.1.2.2.1.trans T.2.1)).le
      · have J' : j=m ∨ j=m+1 ∨ j=m+2 := by omega
        rcases J' with rfl|rfl|rfl
        · rw [Y]; exact (T.1.2.1.trans (T.1.2.2.1.trans T.2.1)).le
        · rw [Z]; exact (T.1.2.2.1.trans T.2.1).le
        · rw [S]; exact T.2.1.le
    · change _∧_
      refine ⟨(baseMatrix_eval u _ _ _ _ _).2 (by rwa [Y,Z,S,E,U]),?_,?_⟩
      · apply (boundsThrough_eval u m m).2
        intro i I
        simpa only [Y,u,if_pos I] using V i I
      rw [ren_eval]
      apply (eval_congr (m:=m+2) ?_ p MS).1 EV
      intro i I
      by_cases K : i<m
      · have L : i≠m+1 := by omega
        simp only [g,if_neg L,u,if_pos K]
      · have L : i=m ∨ i=m+1 := by omega
        rcases L with J|J
        · rw [J]
          have Z : m≠m+1 := by omega
          simpa only [g,if_neg Z,Y] using VY
        · rw [J]
          simpa only [g,if_pos rfl,U] using VX
  · rintro ⟨u,U,E,X,TA,BA,TB⟩
    have X' : u (m+4)=x := by simpa only [Nat.add_assoc] using X
    have T := (baseMatrix_eval u m (m+1) (m+2) (m+3) (m+4)).1 TA
    rw [E,X'] at T
    refine ⟨u m,u (m+1),u (m+2),T,(MP x (u m)).2 ⟨fun j=>u (g j),?_,?_,?_,?_⟩⟩
    · intro j J
      have L : j≠m+1 := by omega
      simpa only [g,if_neg L] using (boundsThrough_eval u m m).1 BA j J
    · have L : m≠m+1 := by omega
      simp only [g,if_neg L]
    · simpa only [g,if_pos rfl] using X'
    · exact (ren_eval g u p).1 TB

theorem stack_ex (n : Nat) (R : Rows) : Ex R (RoofStack n R) := by
  induction n with
  | zero => exact bare_roof_ex
  | succ n IH =>
    exact enclose_ex (Ex.lt.comp IH (fun _ _ H=>(bare_lt (stack_bare H)).le))

def stackedLeaf (n : Nat) (a : O) (P : 0<a) : Leaf where
  level := a
  positive := P
  head := Head (RoofStack n)
  ex := fun R=>Ex.lt.comp (stack_ex n R) (fun _ _ H=>(bare_lt (stack_bare H)).le)
  lt := fun ⟨_,H,T⟩=>H.trans (bare_lt (stack_bare T))
  mono := fun H ⟨x,X,T⟩=>⟨x,H.trans_lt X,T⟩

theorem stacked_leaf_transports (n : Nat) (a : O) (P : 0<a) :
    PositiveTransport (stackedLeaf n a P) := by
  rintro R f u e F Row ⟨x,X,T⟩
  exact ⟨f x,F X,stack_transports n T (fun _ _ _ L _=>F L)
    (fun p q XP PQ QE=>⟨(Row p q (X.trans_le XP) PQ QE).1.2,
      (Row p q (X.trans_le XP) PQ QE).2.2⟩)⟩

#print axioms stack_transports
#print axioms stack_ex
#print axioms stacked_leaf_transports
end
end LogicUnity.CrossRepo.DotWilkenBridgeStackedRoofSyntax
