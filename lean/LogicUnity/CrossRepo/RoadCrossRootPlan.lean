import LogicUnity.CrossRepo.RoadCrossRootCompileRank

/-!
# A decidable syntactic test for the domain of the compiler

Evaluate the level of the position and test the other branches against it.
The test reads no literal names and performs no ordinal search.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}

mutual
  def plan (j : ℕ) : Expr → Option ℕ
    | .seed => some 0
    | .move i u v s => (plan j u).bind fun n =>
        (plan j v).bind fun k =>
          if i=j ∧ k≤n ∧ admits j n s=true then some (n+1) else none
  def admits (j n : ℕ) : Cnf → Bool
    | [] => true
    | (none,_)::_ => false
    | (some u,_)::s => (plan j u).any (fun k=>decide (k≤n)) && admits j n s
end

theorem plan_move :
    plan j (.move i u v s)=some m ↔
    ∃ n k, plan j u=some n ∧ plan j v=some k ∧ i=j ∧ k≤n ∧ admits j n s=true ∧ n+1=m := by
  rw [plan]
  constructor
  · intro h
    obtain ⟨n,p,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,q,t⟩ := Option.bind_eq_some_iff.mp r
    split at t
    next l => exact ⟨_,_,p,q,l.1,l.2.1,l.2.2,Option.some.inj t⟩
    contradiction
  rintro ⟨n,k,p,q,l,e,w,rfl⟩
  rw [p,Option.bind_some,q,Option.bind_some,if_pos ⟨l,e,w⟩]

theorem admits_cons : admits j n ((some u,f)::s)=true ↔
    ∃ k, plan j u=some k ∧ k≤n ∧ admits j n s=true := by
  cases e : plan j u <;> simp [admits,e]

theorem compile_plan_aux (T : ℕ → Pat) (j fuel m : ℕ) :
    (∀ u : Expr, u.wt < m → ∀ a, compile T j fuel u=some a → plan j u=some a.1) ∧
    (∀ s : Cnf, cnfWt s < m → ∀ n ds, sumDigits T j fuel n s=some ds → admits j n s=true) := by
  induction m with
  | zero => exact ⟨fun _ l=>(Nat.not_lt_zero _ l).elim,fun _ l=>(Nat.not_lt_zero _ l).elim⟩
  | succ m ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro e l z t
      cases e with
      | seed =>
        rw [compile] at t
        obtain rfl := Option.some.inj t
        rfl
      | move i u v s =>
        rw [Expr.wt] at l
        obtain ⟨A,B,ds,f,k,i,e,d,rfl⟩ := compile_move.mp t
        exact plan_move.mpr ⟨_,_,p u (by omega) _ f,p v (by omega) _ k,i,e,q s (by omega) _ _ d,rfl⟩
    intro s l n ds t
    rcases s with _|⟨⟨_|u,f⟩,s⟩
    · rfl
    · simp [sumDigits] at t
    rw [cnfWt] at l
    obtain ⟨a,Y,d,r,e,_,z,_⟩ := sum_cons.mp t
    exact admits_cons.mpr ⟨_,p u (by omega) _ r,e,q s (by omega) _ _ z⟩

theorem compile_plan {p : ℕ × Pat} (h : compile T j fuel u=some p) : plan j u=some p.1 :=
  (compile_plan_aux T j fuel (u.wt+1)).1 u (by omega) p h

theorem plan_total_aux (T : ℕ → Pat) (j m : ℕ) :
    (∀ u : Expr, u.wt < m → ∀ n, plan j u=some n →
      ∃ X k, ∀ fuel≥k, compile T j fuel u=some (n,X)) ∧
    (∀ s : Cnf, cnfWt s < m → ∀ n, admits j n s=true →
      ∃ ds k, ∀ fuel≥k, sumDigits T j fuel n s=some ds) := by
  induction m with
  | zero => exact ⟨fun _ l=>(Nat.not_lt_zero _ l).elim,fun _ l=>(Nat.not_lt_zero _ l).elim⟩
  | succ m ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro e l n t
      cases e with
      | seed =>
        rw [plan] at t
        obtain rfl := Option.some.inj t
        exact ⟨factorRows,0,fun _ _=>rfl⟩
      | move i u v s =>
        rw [Expr.wt] at l
        obtain ⟨a,b,f,k,i,e,d,rfl⟩ := plan_move.mp t
        obtain ⟨U,r,h⟩ := p u (by omega) _ f
        obtain ⟨V,w,z⟩ := p v (by omega) _ k
        obtain ⟨ds,m,y⟩ := q s (by omega) _ d
        refine ⟨(joinMove T (a,U) (b,V) ds).2,max (max r w) m,?_⟩
        intro fuel hf
        exact compile_move.mpr ⟨_,_,_,h fuel (by omega),z fuel (by omega),
          i,e,y fuel (by omega),rfl⟩
    intro s l n t
    rcases s with _|⟨⟨_|u,f⟩,s⟩
    · exact ⟨[],0,fun _ _=>rfl⟩
    · simp [admits] at t
    rw [cnfWt] at l
    obtain ⟨a,r,e,h⟩ := admits_cons.mp t
    obtain ⟨U,b,p₀⟩ := p u (by omega) _ r
    obtain ⟨ds,c,q₀⟩ := q s (by omega) _ h
    obtain ⟨m,Y,y⟩ := pick_total f
    refine ⟨joinDigit (a,U) Y ds,max (max b c) m,?_⟩
    intro fuel hf
    exact sum_cons.mpr ⟨_,_,_,p₀ fuel (by omega),e,pick_mono (by omega) y,q₀ fuel (by omega),rfl⟩

theorem plan_total (T : ℕ → Pat) (p : plan j u=some n) :
    ∃ X k, ∀ fuel≥k, compile T j fuel u=some (n,X) :=
  (plan_total_aux T j (u.wt+1)).1 u (by omega) _ p

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.plan_move
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.admits_cons
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.compile_plan_aux
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.compile_plan
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.plan_total_aux
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.plan_total
