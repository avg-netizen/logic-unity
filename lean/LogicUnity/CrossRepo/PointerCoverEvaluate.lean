import LogicUnity.CrossRepo.PointerCoverRebase
import LogicUnity.CrossRepo.PointerCoverRank

/-!
# The finite cut compiler calculates literal rank for all legal pointer words
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000

variable [Flow X] {x y z : X}
open Flow
open Act
variable {i j p : ℕ} {ρ σ : ℕ → X}
open LogicUnity.TrackA.Raw RawPointerWords
variable {s t w : Word} {a d n : ℕ}
open Script

structure Sees (g : X → K) : Prop where
  inc : Monotone g
  spec : ∀ {a : K} (l : Order.IsSuccLimit a) (f : ∀ i, i < a → X) (b : K),
    g (lim l f) ≤ b ↔ ∀ i h, g (f i h) ≤ b

variable {g : X → K}

theorem Sees.run (h : Sees g) (x : X) : Sees (fun f : Act X => g (Act.run f x)) where
  inc := fun _ _ l => h.inc (ord l x)
  spec := fun l f b => h.spec l (fun i p => Act.run (f i p) x) b

theorem Sees.dyadic (h : Sees g) (x : X) :
    g (rep x ω) = ⨆ m : ℕ, g (rep x ((2^(m+1) : ℕ) : K)) := by
  apply le_antisymm
  · rw [rep_lim _ isSuccLimit_omega0,h.spec]
    intro i u
    obtain ⟨n,rfl⟩ := lt_omega0.mp u
    have q : n ≤ 2^(n+1) := by have := Nat.lt_two_pow_self (n:=n+1); omega
    exact (h.inc (right x (by exact_mod_cast q : (n:K) ≤ ((2^(n+1) : ℕ):K)))).trans
      (Ordinal.le_iSup (fun m : ℕ => g (rep x ((2^(m+1) : ℕ) : K))) n)
  exact Ordinal.iSup_le fun _ => h.inc (right x (natCast_lt_omega0 _).le)

theorem opened (h : Sees g) (v : Flat ρ i) (s : Word) (p : 0 < t.length) :
    g (out ρ i ((s++t)++[s.length+i])) =
      ⨆ m : ℕ, g (out ρ i (s++blocks (s.length+i) t (2^(m+1)))) := by
  induction s generalizing X i with
  | nil =>
    simp only [List.length_nil,zero_add,List.nil_append,call _ _ p,copies v]
    exact h.dyadic _
  | cons r s ih =>
    simp only [List.length_cons,List.cons_append,out_cons,
      show s.length+1+i=s.length+(i+1) by omega]
    exact ih (h.run (ρ r)) v.lift

open BOPath.Above.Words LogicUnity.Lanes.AstraA

def code (w : Word) := read 3 w

theorem closed : Closed (fun w a => size (code w) = a) := by
  constructor
  · rfl
  · intro w a u
    rw [← u,code,code,←eval_one,←eval_one]
    exact old (fun _ => (1:K)) w (by decide : 0<3)
  intro s t x f p _ c
  simp only [code,← eval_one] at c ⊢
  have h : Sees (id : K → K) := ⟨monotone_id,fun l f b => lim_le l f b⟩
  refine (opened h (ρ:=fun _ => (1:K)) (i:=3) (fun _ _ => rfl) s p).trans ?_
  exact congrArg sSup (congrArg Set.range (funext c))

theorem exact_size (v : Allowed w) (r : HasRankRaw (encode w) α) : (code w).size = α :=
  closed.all v r

theorem rank_code (v : Allowed w) : HasRankRaw (encode w) (code w).size := by
  obtain ⟨a,r⟩ := ranked v
  rwa [exact_size v r]

#print axioms opened
#print axioms exact_size
#print axioms rank_code

end
end LogicUnity.CrossRepo.PointerCover.Stack
