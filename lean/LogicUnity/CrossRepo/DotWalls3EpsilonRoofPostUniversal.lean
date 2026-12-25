import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostCount
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n k:ℕ} {L H Q:O}
def postIndex (i:Fin k):Fin (k+3):=⟨i.val+3,by have :=i.isLt;omega⟩
def PostWitness (R:Rows) (k:ℕ) (f:Fin (k+3)→O):Prop:=
  f 0 < f 1∧f 1 < f 2∧R 2 (f 0) (f 1)∧R 1 (f 1) (f 2)∧
  StrictMono (fun i:Fin k=>f (postIndex i))∧∀ i:Fin k,f 2 < f (postIndex i)∧R 2 (f 0) (f (postIndex i))
def UniversalPostBelow (R:Rows) (k:ℕ) (Q:O):Prop:=
  ∃ f:Fin (k+3)→O,(∀ i,f i < Q)∧PostWitness R k f∧∀ z < Q,f 0≤z→R 1 (f 0) z

theorem PostWitness.postAt {f:Fin (k+3)→O} (F:PostWitness R k f):PostAt R k (f 0):=by
  obtain ⟨a,b,c,d,e,g⟩:=F
  exact ⟨f 1,f 2,a,b,c,d,fun i=>f (postIndex i),e,g⟩

theorem universalPost_of (x y z:O) (f:Fin k→O) (xy:x < y) (yz:y < z)
    (two:R 2 x y) (one:R 1 y z) (mono:StrictMono f) (fr:∀ i,z < f i∧R 2 x (f i))
    (xb:x < Q) (yb:y < Q) (zb:z < Q) (fb:∀ i,f i < Q)
    (reach:∀ t < Q,x≤t→R 1 x t):UniversalPostBelow R k Q:=by
  let g (i:Fin (k+3)):O:=if h0:i.val=0 then x else if h1:i.val=1 then y else if h2:i.val=2 then z else
    f ⟨i.val-3,by have :=i.isLt;omega⟩
  have g0:g 0=x:=by simp [g]
  have g1:g 1=y:=by simp [g]
  have g2:g 2=z:=by
    have e:(2:Fin (k+3)).val=2:=by change 2%(k+3)=2;exact Nat.mod_eq_of_lt (by omega)
    have h0:(2:Fin (k+3)).val≠0:=by rw [e];decide
    have h1:(2:Fin (k+3)).val≠1:=by rw [e];decide
    dsimp only [g];rw [dif_neg h0,dif_neg h1,dif_pos e]
  have gi:∀ i:Fin k,g (postIndex i)=f i:=by
    intro i
    simp [g,postIndex]
  refine ⟨g,?_,?_,?_⟩
  · intro i
    by_cases i0:i.val=0
    · dsimp only [g];rw [dif_pos i0];exact xb
    by_cases i1:i.val=1
    · dsimp only [g];rw [dif_neg i0,dif_pos i1];exact yb
    by_cases i2:i.val=2
    · dsimp only [g];rw [dif_neg i0,dif_neg i1,dif_pos i2];exact zb
    · simp only [g,dif_neg i0,dif_neg i1,dif_neg i2]
      exact fb _
  · exact ⟨by rwa [g0,g1],by rwa [g1,g2],by rwa [g0,g1],by rwa [g1,g2],
      fun i j ij=>by change g (postIndex i)<g (postIndex j);rw [gi,gi];exact mono ij,fun i=>by rw [g2,g0,gi];exact fr i⟩
  · rw [g0];exact reach

theorem universalPost_transfer (hR:presents (·≤n) false R) (hn:2≤n)
    {q t:O} (qp:0 < q) (tp:0 < t) (rel:R 2 q t):
    UniversalPostBelow R k q↔UniversalPostBelow R k t:=by
  let Test:(ℕ→O)→Prop:=fun v=>
    v 1 < v 2∧v 2 < v 3∧R 2 (v 1) (v 2)∧R 1 (v 2) (v 3)∧
    (∀ i j:Fin k,i < j→v (i.val+4)< v (j.val+4))∧
    (∀ i:Fin k,v 3 < v (i.val+4)∧R 2 (v 1) (v (i.val+4)))∧
    (v 1≤v 0→R 1 (v 1) (v 0))
  obtain ⟨χ,scope,eval⟩:=definableN (rows:=R) (level:=n) (N:=k+3+1) (by omega) Set.univ Test (by
    intro u _ v _ s
    have lt:∀ i < k+3+1,∀ j < k+3+1,(u i < u j↔v i < v j):=fun i hi j hj=>by
      rw [←not_le,←not_le,(s j hj i hi).1]
    refine and_congr (lt 1 (by omega) 2 (by omega)) (and_congr (lt 2 (by omega) 3 (by omega))
      (and_congr ((s 1 (by omega) 2 (by omega)).2 2 (by omega) hn)
      (and_congr ((s 2 (by omega) 3 (by omega)).2 1 (by omega) (by omega)) (and_congr ?_ (and_congr ?_ ?_)))))
    · exact forall_congr' fun i=>forall_congr' fun j=>imp_congr_right fun _=>lt _ (by omega) _ (by omega)
    · exact forall_congr' fun i=>and_congr (lt _ (by omega) _ (by omega)) ((s 1 (by omega) (i.val+4) (by omega)).2 2 (by omega) hn)
    · exact imp_congr ((s 1 (by omega) 0 (by omega)).1) ((s 1 (by omega) 0 (by omega)).2 1 (by omega) (by omega)))
  have key:=((hR.2 2 (by decide) hn _ _).1 rel).2 [k+3,1] le_rfl 0 χ
    (by simpa [Nat.add_comm,Nat.add_left_comm,Matrix.inScope] using scope)
    (fun _=>0) (fun i hi=>absurd hi (Nat.not_lt_zero i))
  rw [sigma_two,sigma_two] at key
  have ev:∀ (x:Fin (k+3)→O) (z:Fin 1→O),
      χ.eval R (·≤n) false (push 1 z (push (k+3) x fun _=>0))↔
        PostWitness R k x∧(x 0≤z 0→R 1 (x 0) (z 0)):=by
    intro x z
    have ei:∀ i:Fin (k+3),push 1 z (push (k+3) x fun _=>0) (i.val+1)=x i:=by
      intro i;rw [push_ge_N _ _ (by omega),show i.val+1-1=i.val from by omega,push_lt_N _ _ i.2]
    have e1:push 1 z (push (k+3) x fun _=>0) 1=x 0:=ei 0
    have e2:push 1 z (push (k+3) x fun _=>0) 2=x 1:=ei 1
    have e3:push 1 z (push (k+3) x fun _=>0) 3=x 2:=ei 2
    have en:∀ i:Fin k,push 1 z (push (k+3) x fun _=>0) (i.val+4)=x (postIndex i):=fun i=>ei (postIndex i)
    have e0:push 1 z (push (k+3) x fun _=>0) 0=z 0:=by rw [push_lt_N _ _ Nat.one_pos];rfl
    exact (eval _ trivial).trans (by simp only [Test,PostWitness,e1,e2,e3,en,e0,StrictMono];tauto)
  have equiv (a:O) (ap:0 < a):
      (∃ x:Fin (k+3)→O,(∀ i,x i < a)∧∀ z:Fin 1→O,(∀ i,z i < a)→
        χ.eval R (·≤n) false (push 1 z (push (k+3) x fun _=>0)))↔UniversalPostBelow R k a:=by
    constructor
    · rintro ⟨x,xb,h⟩
      exact ⟨x,xb,((ev x (fun _=>0)).mp (h _ (fun _=>ap))).1,
        fun z zb hz=>((ev x (fun _=>z)).mp (h _ (fun _=>zb))).2 hz⟩
    · rintro ⟨x,xb,wit,reach⟩
      exact ⟨x,xb,fun z zb=>(ev _ _).2 ⟨wit,reach _ (zb 0)⟩⟩
  exact (equiv q qp).symm.trans (key.trans (equiv t tp))

#print axioms universalPost_of
#print axioms universalPost_transfer
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
