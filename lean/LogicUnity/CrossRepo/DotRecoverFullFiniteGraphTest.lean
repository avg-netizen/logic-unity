import LogicUnity.CrossRepo.DotRecoverFullCappedAction
namespace LogicUnity.CrossRepo.DotRecoverFullFiniteGraphTest
open DotRecoverFullScalarProgram DotRecoverFullConstraintElimination DotRecoverFullCappedAction
variable {α : Type*} [CompleteLinearOrder α] [WellFoundedLT α]
variable {K I : Type*} [DecidableEq I]

/-- Combine exactly the finitely many lower-bound requirements
on one directed edge. Empty edges contribute bottom. -/
def combine (i j : I) : List (Edge K I)→Expr (Prim K)
  | [] => .bot
  | e::l => if e.src=i ∧ e.dst=j then .max e.code (combine i j l) else combine i j l

theorem combine_iff (A : Capped K α) (x : I→α) (i j : I) (l : List (Edge K I)) :
    eval A.primitive (combine i j l) (x i)≤x j ↔
      ∀ e∈l,e.src=i→e.dst=j→eval A.primitive e.code (x i)≤x j := by
  induction l with
  | nil => simp [combine,eval]
  | cons e l IH =>
    by_cases H : e.src=i∧e.dst=j
    · simp [combine,H,eval,max_le_iff,IH,H.1,H.2]
    · simp only [combine,if_neg H,IH,List.mem_cons,forall_eq_or_imp]
      exact ⟨fun L=>⟨fun A B=>False.elim (H ⟨A,B⟩),L⟩,fun H=>H.2⟩

/-- The single retained sink is an upper bound on all the
variables. A below-cap sink enforces every variable below cap. -/
def network (n : ℕ) (cs : List (Constraint K (Vars n))) : ExprNetwork (Prim K) (Vars n) where
  bound _ := .bot
  edge i j := .max (combine i j (cs.flatMap lower))
    (if j=sink n then .id else .bot)

theorem network_iff (A : Capped K α) (n : ℕ) (cs : List (Constraint K (Vars n))) (x : Vars n→α) :
    ((network n cs).realize A.primitive A.primitive_mono).Solves x ↔
      (∀ i,x i≤x (sink n)) ∧
      ∀ e∈cs.flatMap lower,eval A.primitive e.code (x e.src)≤x e.dst := by
  classical
  constructor
  · intro H
    refine ⟨fun i=>?_,fun e E=>?_⟩
    · have L := H.2 i (sink n)
      change max (eval A.primitive (combine i (sink n) (cs.flatMap lower)) (x i))
        (eval A.primitive (if sink n=sink n then .id else .bot) (x i))≤x (sink n) at L
      simpa [eval] using (le_max_right ..).trans L
    · have L := H.2 e.src e.dst
      change max (eval A.primitive (combine e.src e.dst (cs.flatMap lower)) (x e.src)) _≤x e.dst at L
      exact (combine_iff A x e.src e.dst _).mp ((le_max_left ..).trans L) e E rfl rfl
  · rintro ⟨R,H⟩
    refine ⟨fun _=>bot_le,fun i j=>?_⟩
    change max (eval A.primitive (combine i j (cs.flatMap lower)) (x i))
      (eval A.primitive (if j=sink n then .id else .bot) (x i))≤x j
    apply max_le
    · apply (combine_iff A x i j _).mpr
      intro e E F G
      simpa only [F,G] using H e E
    · by_cases E : j=sink n
      · simpa [E,eval] using R i
      · simp [E,eval]

/-- All the signed comparison constraints are decided by a
single scalar expression, with no loss of negative graph facts. -/
theorem graph_test (A : Capped K α) (n : ℕ) (cs : List (Constraint K (Vars n))) :
    eval A.primitive (ExprNetwork.scalar n (network n cs)) ⊥<⊤ ↔
      ∃ x : Vars n→α,(∀ i,x i≤x (sink n)) ∧ x (sink n)<⊤ ∧
        ∀ c∈cs,Holds A x c := by
  rw [ExprNetwork.scalar_test A.primitive A.primitive_mono]
  constructor
  · rintro ⟨x,H,L⟩
    obtain ⟨R,E⟩:=(network_iff A n cs x).mp H
    refine ⟨x,R,L,fun c C=>?_⟩
    apply (constraint_iff A x (fun i=>(R i).trans_lt L) c).mpr
    intro e P
    exact E e (List.mem_flatMap.mpr ⟨c,C,P⟩)
  · rintro ⟨x,R,L,H⟩
    refine ⟨x,(network_iff A n cs x).mpr ⟨R,?_⟩,L⟩
    intro e E
    obtain ⟨c,C,P⟩:=List.mem_flatMap.mp E
    exact (constraint_iff A x (fun i=>(R i).trans_lt L) c).mp (H c C) e P

/-- A common scalar truth test is sufficient for equality of
every finite, oriented signed graph/order observation on the
capped actions, with the sink constraint explicit. -/
theorem graph_transfer {β : Type*} [CompleteLinearOrder β] [WellFoundedLT β]
    (A : Capped K α) (B : Capped K β)
    (H : ∀ w : Expr (Prim K),eval A.primitive w ⊥<⊤↔eval B.primitive w ⊥<⊤)
    (n : ℕ) (cs : List (Constraint K (Vars n))) :
    (∃ x : Vars n→α,(∀ i,x i≤x (sink n)) ∧ x (sink n)<⊤ ∧ ∀ c∈cs,Holds A x c) ↔
      (∃ y : Vars n→β,(∀ i,y i≤y (sink n)) ∧ y (sink n)<⊤ ∧ ∀ c∈cs,Holds B y c) :=
  (graph_test A n cs).symm.trans ((H _).trans (graph_test B n cs))

#print axioms combine_iff
#print axioms network_iff
#print axioms graph_test
#print axioms graph_transfer
end LogicUnity.CrossRepo.DotRecoverFullFiniteGraphTest
