import LogicUnity.CrossRepo.RoadCrossRootClean

/-!
# Indexed moves in all positions, with every legal pointer word

An arbitrary number of children is allowed. Each coefficient and child
has at most the level of the position. Uniform outer lifts are free.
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
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}

theorem admits_onto {r : Cnf} (a : admits j n s=true) (b : admits j n r=true)
    (z : Option Expr) (f : NONote) : admits j n (cnfAddOnto z f r s)=true := by
  induction s with
  | nil => exact b
  | cons hd s ih =>
    rcases hd with ⟨_|u,t⟩
    · simp [admits] at a
    obtain ⟨k,p,l,q⟩ := admits_cons.mp a
    rw [cnfAddOnto]
    cases cmpOptExp (some u) t z f
    · exact b
    · exact admits_cons.mpr ⟨k,p,l,ih q⟩
    · exact admits_cons.mpr ⟨k,p,l,ih q⟩

theorem admits_add {r : Cnf} (a : admits j n s=true) (b : admits j n r=true) :
    admits j n (cnfAdd s r)=true := by
  rcases r with _|⟨⟨z,f⟩,r⟩
  · exact a
  exact admits_onto a b z f

theorem admits_mul (a : admits j n s=true) (v : NONote) :
    admits j n (cnfMulPow s v)=true := by
  rcases s with _|⟨⟨_|u,t⟩,s⟩
  · rfl
  · simp [admits] at a
  obtain ⟨k,p,l,q⟩ := admits_cons.mp a
  rw [cnfMulPow]
  split
  · exact admits_cons.mpr ⟨k,p,l,rfl⟩
  exact a

theorem admits_script {A : Script} {c : Fin d → Expr}
    (h : ∀ i, ∃ k, plan j (c i)=some k ∧ k≤n)
    (l : ∀ i, Mixed.Parse.occurs i A → i<d) : admits j n (scriptToCnf d c A)=true := by
  induction A with
  | nil => rfl
  | say i =>
    rw [scriptToCnf,dif_pos (l i rfl)]
    obtain ⟨k,p,z⟩ := h ⟨i,l i rfl⟩
    exact admits_cons.mpr ⟨k,p,z,rfl⟩
  | seq s t p q =>
    exact admits_add (p (fun i v=>l i (.inl v))) (q (fun i v=>l i (.inr v)))
  | loop s t p _ => exact admits_mul (p l) _

inductive PosLed : ℕ → Mixed → Prop
  | seed : PosLed 0 .seed
  | atom {p : Mixed} : PosLed 0 p → PosLed 0 (.raise p)
  | move {p q : Mixed} {n k d : ℕ} {kids : Fin d → Mixed} {w : Word}
      {m : Fin d → ℕ} :
      PosLed n p → PosLed k q → k≤n → (∀ i, PosLed (m i) (kids i)) → (∀ i, m i≤n) →
      Allowed (lower d w) → PosLed (n+1) (.move p q d kids w)

theorem PosLed.source (a : PosLed n p) : p.legal ∧ ∀ j, plan j (p.toExpr j)=some n := by
  induction a with
  | seed => exact ⟨trivial,fun _=>rfl⟩
  | @atom p a ih =>
    refine ⟨ih.1,?_⟩
    intro j
    rw [Mixed.toExpr]
    have r := ih.2 (j+1)
    cases e : p.toExpr (j+1) with
    | seed => rfl
    | move =>
      rw [e] at r
      obtain ⟨_,_,_,_,_,_,_,k⟩ := plan_move.mp r
      omega
  | @move p q n k d kids w m u v l h y z a b c =>
    refine ⟨⟨a.1,b.1,fun i=>(c i).1,z⟩,?_⟩
    intro j
    rw [Mixed.toExpr]
    refine plan_move.mpr ⟨_,_,a.2 j,b.2 j,rfl,l,?_,rfl⟩
    apply admits_script _ (fun _=>bound_free (scoped_iff.mpr z))
    intro i
    exact ⟨m i,(c i).2 j,y i⟩

theorem raised_expr (p : Mixed) (j n : ℕ) :
    (Mixed.raise^[n] p).toExpr j=p.toExpr (j+n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Mixed.toExpr,ih,show j+1+n=j+(n+1) by omega]

theorem position_total (g : Jumps T F) (a : PosLed n p) (j : ℕ) :
    ∃ fuel ij, transIndex T fuel ((Mixed.raise^[j] p).tape T) = some ij := by
  refine source_total g (j:=j) (n:=n) ?_ ?_
  · induction j with
    | zero => exact a.source.1
    | succ j ih => rw [Function.iterate_succ_apply'];exact ih
  rw [raised_expr,zero_add];exact a.source.2 j

theorem seeded_total (g : Jumps T F) (h : Allowed (lower d w)) (j : ℕ) :
    ∃ fuel ij, transIndex T fuel
      ((Mixed.raise^[j] (.move .seed .seed d (fun _=>.seed) w)).tape T)=some ij :=
  position_total g (.move (m:=fun _=>0) .seed .seed le_rfl (fun _=>.seed) (fun _=>le_rfl) h) j

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.admits_onto
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.admits_add
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.admits_mul
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.admits_script
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.PosLed.source
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.raised_expr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.position_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.seeded_total
