import LogicUnity.CrossRepo.BOPathSuccessorSqueeze

/-!
# Filling unused addresses by repetition

Keep canonical address j at j+1. Fill any other place with the
last eligible address, using zero before the first one. The lower
cutoff d protects a finite set of addresses from repetition.
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open Primrec
open Notation (pathOf number path_number number_path)

variable {d : ℕ}

def previous (P : Pat) (d n : ℕ) :=
  (List.range n).foldl (fun acc j=>if d≤j then if good P j=true then j+1 else acc else acc) 0

def select (P : Pat) (d n : ℕ) :=
  if good P (n-1)=true then n else previous P d n

theorem previous_step (P : Pat) (d n : ℕ) : previous P d (n+1)=
    if d≤n then if good P n=true then n+1 else previous P d n else previous P d n := by
  rw [previous,List.range_succ,List.foldl_append]
  rfl

theorem previous_spec (p : previous P d n=j+1) : d≤j ∧ good P j=true := by
  induction n with
  | zero => cases p
  | succ n ih =>
    rw [previous_step] at p
    split at p
    · split at p
      · cases Nat.succ.inj p
        exact ⟨by assumption,by assumption⟩
      exact ih p
    exact ih p

theorem select_zero (P : Pat) (d : ℕ) : select P d 0=0 := by simp [select,previous]

theorem select_good (d : ℕ) (h : good P j=true) : select P d (j+1)=j+1 := by simp [select,h]

theorem select_spec (p : select P d n=j+1) : good P j=true ∧ (n=j+1 ∨ d≤j) := by
  rw [select] at p
  split at p
  · subst n
    exact ⟨by simpa using ‹good P (j+1-1)=true›,.inl rfl⟩
  exact ⟨(previous_spec p).2,.inr (previous_spec p).1⟩

theorem select_after (t : d≤j) (h : good P j=true) (l : j<n) : j<select P d n := by
  suffices j<previous P d n by rw [select];split <;> assumption
  induction n, l using Nat.le_induction with
  | base => simp [previous_step,t,h]
  | succ n l ih =>
    rw [previous_step]
    split <;> [split;skip] <;> omega

theorem previous_pr {X : Type} [Primcodable X] {p : X → Pat} {u v : X → ℕ}
    (s : Primrec p) (t : Primrec u) (b : Primrec v) :
    Primrec fun x=>previous (p x) (u x) (v x) :=
  list_foldl (list_range.comp b) (const 0)
    (Primrec.ite (nat_le.comp (t.comp fst) (snd.comp snd))
      (Primrec.ite (Primrec.eq.comp (good_pr (s.comp fst) (snd.comp snd)) (const true))
        (Primrec.succ.comp (snd.comp snd)) (fst.comp snd)) (fst.comp snd)).to₂

theorem select_pr {X : Type} [Primcodable X] {p : X → Pat} {u v : X → ℕ}
    (s : Primrec p) (t : Primrec u) (b : Primrec v) :
    Primrec fun x=>select (p x) (u x) (v x) :=
  Primrec.ite (Primrec.eq.comp (good_pr s (nat_sub.comp b (const 1))) (const true))
    b (previous_pr s t b)

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.previous_step
#print axioms LogicUnity.CrossRepo.BOPath.Successor.previous_spec
#print axioms LogicUnity.CrossRepo.BOPath.Successor.select_good
#print axioms LogicUnity.CrossRepo.BOPath.Successor.select_spec
#print axioms LogicUnity.CrossRepo.BOPath.Successor.select_after
#print axioms LogicUnity.CrossRepo.BOPath.Successor.previous_pr
#print axioms LogicUnity.CrossRepo.BOPath.Successor.select_pr
