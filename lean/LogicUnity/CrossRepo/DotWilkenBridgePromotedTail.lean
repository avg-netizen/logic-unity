import LogicUnity.CrossRepo.DotWilkenBridgeSeedFamilyExtension
import LogicUnity.CrossRepo.DotWilkenBridgeTailAtomLanguage

namespace LogicUnity.CrossRepo.DotWilkenBridgePromotedTail
open Ordinal OriginalProblems.Patterns Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open RnDepthTwo (Ex ren ren_eval ren_scope eval_congr)
open DotWilkenBridgeSeedFamilyExtension (Leaf)
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeTailAtomLanguage (TailHead tail_head_ex tail_head_lt tail_head_mono)

noncomputable section
set_option maxHeartbeats 2200000

/-- Existential conjunction with shared anchor and roof. -/
theorem simultaneous_heads {R : Rows} {A B : O→O→Prop} (HA : Ex R A)
    (HB : Ex R B) : Ex R (fun u e=>A u e ∧ B u e) := by
  obtain ⟨m,p,PS,P⟩ := HA
  obtain ⟨n,q,QS,Q⟩ := HB
  let f : Nat→Nat := fun i=>if i<m then i else i+n
  let g : Nat→Nat := fun i=>m+i
  refine ⟨m+n,.conj (ren f p) (ren g q),
    ⟨ren_scope (by intro i I; dsimp [f]; split_ifs <;> omega) p PS,
      ren_scope (by intro i I; dsimp [g]; omega) q QS⟩,?_⟩
  intro u e
  constructor
  · rintro ⟨H,J⟩
    obtain ⟨x,X,Xe,Xu,Px⟩ := (P u e).1 H
    obtain ⟨y,Y,Ye,Yu,Qy⟩ := (Q u e).1 J
    let v : Nat→O := fun i=>if i<m then x i else y (i-m)
    have VX (i : Nat) (I : i<m) : v i=x i := by simp [v,I]
    have VY (i : Nat) : v (m+i)=y i := by
      simp only [v,if_neg (show ¬m+i<m by omega),Nat.add_sub_cancel_left]
    refine ⟨v,?_,(VY n).trans Ye,?_,?_⟩
    · intro i I
      rcases lt_or_ge i m with L|L
      · exact (VX i L).trans_le (X i L)
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le L
        exact (VY j).trans_le (Y j (by omega))
    · simpa only [Nat.add_assoc] using (VY (n+1)).trans Yu
    · change (ren f p).eval R (·≤2) false v ∧ (ren g q).eval R (·≤2) false v
      rw [ren_eval,ren_eval]
      refine ⟨(eval_congr (m:=m+2) ?_ _ PS).1 Px,(eval_congr (m:=n+2) ?_ _ QS).1 Qy⟩
      · intro i I
        by_cases B : i<m
        · simpa only [f,if_pos B] using (VX i B).symm
        · have D : i=m ∨ i=m+1 := by omega
          rcases D with rfl|rfl
          · simp only [f,if_neg (lt_irrefl _)]
            exact Xe.trans ((VY n).trans Ye).symm
          · rw [show f (m+1)=m+(n+1) by simp [f]; omega]
            exact Xu.trans ((VY (n+1)).trans Yu).symm
      · intro i I
        exact (VY i).symm
  · rintro ⟨v,V,Ve,Vu,Pv,Qv⟩
    rw [ren_eval] at Pv Qv
    refine ⟨(P u e).2 ⟨fun i=>v (f i),?_ ,?_,?_,Pv⟩,
      (Q u e).2 ⟨fun i=>v (g i),?_,?_,?_,Qv⟩⟩
    · intro i I; simpa only [f,if_pos I] using V i (by omega)
    · simpa only [f,if_neg (lt_irrefl _)] using Ve
    · change v (f (m+1))=u
      rw [show f (m+1)=m+n+1 by simp [f]; omega]; exact Vu
    · intro i I; exact V _ (by dsimp [g]; omega)
    · exact Ve
    · simpa only [Nat.add_assoc] using Vu

private def matrixBareTail : Matrix :=
  .conj (.neg (.le 0 3))
  (.conj (.neg (.le 1 0))
  (.conj (.neg (.le 2 1))
  (.conj (.row 2 3 0)
  (.conj (.row 2 3 1) (.row 1 0 2)))))

theorem bare_tail_ex {R : Rows} : Ex R (fun x e=>∃ y z,Tail4 R x y z e) := by
  refine ⟨2,matrixBareTail,by simp [matrixBareTail,Matrix.inScope],?_⟩
  intro x e
  constructor
  · rintro ⟨y,z,XY,YZ,ZE,RY,RZ,RE⟩
    let v (i : Nat) : O := if i=0 then y else if i=1 then z else if i=2 then e else x
    refine ⟨v,?_,by simp [v],by simp [v],?_⟩
    · intro i I
      interval_cases i <;> simp [v]
      · exact (YZ.trans ZE).le
      · exact ZE.le
    · simpa [matrixBareTail,Matrix.eval,v,not_le] using ⟨XY,YZ,ZE,RY,RZ,RE⟩
  · rintro ⟨v,_,Ev,Uv,H⟩
    simp only [Nat.reduceAdd] at Uv
    exact ⟨v 0,v 1,by simpa only [matrixBareTail,Matrix.eval,Tail4,Ev,Uv,not_le,
      show (2:Nat)≤2 by decide,show (1:Nat)≤2 by decide,true_and] using H⟩

/-- The next leaf is still finite: one outer four-point tail and
one occurrence of the preceding leaf strictly before its exit. -/
def PromoteHead (S : Leaf) (R : Rows) (u e : O) : Prop :=
  ∃ x, u<x ∧ (∃ y z, Tail4 R x y z e) ∧ ∃ p, S.head R x p ∧ p<e

theorem promote_head_ex (S : Leaf) (R : Rows) : Ex R (PromoteHead S R) :=
  Ex.lt.comp (simultaneous_heads bare_tail_ex
    ((S.ex R).comp Ex.lt (fun _ _ h=>h.le)))
      (fun _ _ h=>by
        obtain ⟨y,z,T⟩ := h.1
        exact (T.1.trans (T.2.1.trans T.2.2.1)).le)

theorem promote_head_lt {S : Leaf} {R : Rows} {u e : O} (H : PromoteHead S R u e) : u<e := by
  obtain ⟨x,X,⟨y,z,T⟩,_⟩ := H
  exact X.trans (T.1.trans (T.2.1.trans T.2.2.1))

theorem promote_head_mono {S : Leaf} {R : Rows} {u v e : O}
    (H : u≤v) (T : PromoteHead S R v e) : PromoteHead S R u e := by
  obtain ⟨x,X,T,Y⟩ := T
  exact ⟨x,H.trans_lt X,T,Y⟩

def promotedLeaf (S : Leaf) (σ : O) (P : 0<σ) : Leaf where
  level := σ
  positive := P
  head := PromoteHead S
  ex := promote_head_ex S
  lt := promote_head_lt
  mono := promote_head_mono

/-- Only points strictly above the anchor need any row preservation. -/
def PositiveTransport (S : Leaf) : Prop :=
  ∀ R f u e, StrictMono f →
    (∀ x y,u<x → x≤y → y≤e →
      (R 1 (f x) (f y) ↔ R 1 x y) ∧ (R 2 (f x) (f y) ↔ R 2 x y)) →
    S.head R u e → S.head R (f u) (f e)

def basicTailLeaf : Leaf where
  level := RnTernaryVeblen.phiOmega00
  positive := (Wilken2021.one_lt_of_eps RnTernaryVeblen.omega0_opow_phiOmega00).pos
  head := TailHead
  ex := fun _=>tail_head_ex
  lt := tail_head_lt
  mono := tail_head_mono

theorem basic_tail_transports : PositiveTransport basicTailLeaf := by
  intro R f u e F I T
  obtain ⟨x,y,z,U,XY,YZ,ZE,R1,R2,RE⟩ := T
  exact ⟨f x,f y,f z,F U,F XY,F YZ,F ZE,
    (I _ _ U XY.le (YZ.trans ZE).le).2.2 R1,
    (I _ _ U (XY.trans YZ).le ZE.le).2.2 R2,
    (I _ _ (U.trans XY) (YZ.trans ZE).le le_rfl).1.2 RE⟩

theorem promoted_tail_transports {S : Leaf} {σ : O} {P : 0<σ}
    (C : PositiveTransport S) : PositiveTransport (promotedLeaf S σ P) := by
  intro R f u e F I T
  obtain ⟨x,X,⟨y,z,XY,YZ,ZE,R1,R2,RE⟩,p,Q,L⟩ := T
  have Q' := C R f x p F (fun y z XY YZ ZE=> I y z (X.trans XY) YZ (ZE.trans L.le)) Q
  exact ⟨f x,F X,⟨f y,f z,F XY,F YZ,F ZE,
    (I _ _ X XY.le (YZ.trans ZE).le).2.2 R1,(I _ _ X (XY.trans YZ).le ZE.le).2.2 R2,
    (I _ _ (X.trans XY) (YZ.trans ZE).le le_rfl).1.2 RE⟩,f p,Q',F L⟩

#print axioms simultaneous_heads
#print axioms promote_head_ex
#print axioms promoted_tail_transports
end
end LogicUnity.CrossRepo.DotWilkenBridgePromotedTail
