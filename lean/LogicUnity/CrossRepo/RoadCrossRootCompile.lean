import LogicUnity.CrossRepo.RoadCrossRootBand

/-!
# An executable translation of indexed position-led expressions

The second input is the stage already built into the supplied base.
The number of moves on the left determines the reading interval.
Only the small-code path search consumes fuel in this part.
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

def pad : Digits → Digits
  | [] => [([],1)]
  | d::t => d::t

def joinMove (T : ℕ → Pat) (u v : ℕ × Pat) (ds : Digits) : ℕ × Pat :=
  (u.1+1,windowTape T (pb T u.1) u.2 v.2 (pad ds))

def joinDigit (q : ℕ × Pat) (Y : Pat) (ds : Digits) := countIn (product q.2 Y) ds

mutual
  def compile (T : ℕ → Pat) (j fuel : ℕ) : Expr → Option (ℕ × Pat)
    | .seed => some (0,factorRows)
    | .move i u v s => (compile T j fuel u).bind fun a =>
        (compile T j fuel v).bind fun b =>
          if i=j ∧ b.1≤a.1 then (sumDigits T j fuel a.1 s).map (joinMove T a b)
          else none
  def sumDigits (T : ℕ → Pat) (j fuel n : ℕ) : Cnf → Option Digits
    | [] => some []
    | (none,_)::_ => none
    | (some u,f)::s => (compile T j fuel u).bind fun a =>
        if a.1≤n then (pick f fuel).bind fun Y =>
          (sumDigits T j fuel n s).map (joinDigit a Y)
        else none
end

variable {p : ℕ × Pat}

theorem compile_move :
    compile T j fuel (.move i u v s)=some p ↔
    ∃ a b ds, compile T j fuel u=some a ∧ compile T j fuel v=some b ∧
      i=j ∧ b.1≤a.1 ∧ sumDigits T j fuel a.1 s=some ds ∧ joinMove T a b ds=p := by
  rw [compile]
  constructor
  · intro h
    obtain ⟨a,ea,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,eb,t⟩ := Option.bind_eq_some_iff.mp r
    split at t
    next l =>
      obtain ⟨ds,k,r⟩ := Option.map_eq_some_iff.mp t
      exact ⟨a,b,ds,ea,eb,l.1,l.2,k,r⟩
    contradiction
  rintro ⟨a,b,ds,ea,eb,l,k,t,rfl⟩
  rw [ea,Option.bind_some,eb,Option.bind_some,if_pos ⟨l,k⟩,t];rfl

theorem sum_cons :
    sumDigits T j fuel n ((some u,f)::s)=some ds ↔
    ∃ a Y t, compile T j fuel u=some a ∧ a.1≤n ∧ pick f fuel=some Y ∧
      sumDigits T j fuel n s=some t ∧ joinDigit a Y t=ds := by
  rw [sumDigits]
  constructor
  · intro h
    obtain ⟨a,ea,t⟩ := Option.bind_eq_some_iff.mp h
    split at t
    next l =>
      obtain ⟨Y,k,r⟩ := Option.bind_eq_some_iff.mp t
      obtain ⟨d,v,p⟩ := Option.map_eq_some_iff.mp r
      exact ⟨a,Y,d,ea,l,k,v,p⟩
    contradiction
  rintro ⟨a,Y,d,ea,l,k,t,rfl⟩
  rw [ea,Option.bind_some,if_pos l,k,Option.bind_some,t];rfl

theorem pad_fits (h : Fits (pb T n) ds x) (a : 1+x=x ∨ (ds=[] ∧ x=0)) :
    Fits (pb T n) (pad ds) (1+x) := by
  rcases ds with _|⟨y,t⟩
  · cases h
    have q : InPlace (pb T n) (initial []) := .pre (pb_factor _ _) pick_zero
    simpa only [pad,Nat.cast_one,mul_one] using Fits.cons (k:=1) unit q (.nil _)
  rcases a with w|⟨w,_⟩
  · rw [w];exact h
  contradiction

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.compile_move
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.sum_cons
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pad_fits
