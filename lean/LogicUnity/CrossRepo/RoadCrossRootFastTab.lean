import LogicUnity.CrossRepo.RoadCrossRootLeafRun

/-!
# CROSS-ROOT: tables and programs with a memory

`Tri`: a binary tree of lists, `Tab`: a table on it; both reduce in the kernel. `Prog St α` is a program with a state.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

/-! ## Tables -/

inductive Tri (β : Type) where
  | lf (l : List β)
  | nd (a b : Tri β)

variable {β γ δ κ ν : Type}

def Tri.get : Tri β → ℕ → List β
  | .lf l, _ => l
  | .nd a b, c => if c % 2 = 0 then a.get (c/2) else b.get (c/2)

/-- A tree with one entry. -/
def Tri.new (x : β) : ℕ → ℕ → Tri β
  | 0, _ => .lf [x]
  | d+1, c => if c % 2 = 0 then .nd (Tri.new x d (c/2)) (.lf []) else .nd (.lf []) (Tri.new x d (c/2))

def Tri.put (x : β) : Tri β → ℕ → ℕ → Tri β
  | .lf [], d, c => Tri.new x d c
  | .lf (y::l), _, _ => .lf (x::y::l)
  | .nd a b, d, c => if c % 2 = 0 then .nd (a.put x (d-1) (c/2)) b else .nd a (b.put x (d-1) (c/2))

theorem Tri.get_new (x : β) : ∀ d c : ℕ, (Tri.new x d c).get c = [x] ∧
    ∀ c', (Tri.new x d c).get c' = [x] ∨ (Tri.new x d c).get c' = []
  | 0, _ => ⟨rfl,fun _ => .inl rfl⟩
  | d+1, c => by
    have h := Tri.get_new x d (c/2)
    rw [Tri.new]
    by_cases e : c % 2 = 0
    · rw [if_pos e]
      refine ⟨by rw [Tri.get,if_pos e]; exact h.1,fun c' => ?_⟩
      rw [Tri.get]
      split
      · exact h.2 _
      · exact .inr rfl
    · rw [if_neg e]
      refine ⟨by rw [Tri.get,if_neg e]; exact h.1,fun c' => ?_⟩
      rw [Tri.get]
      split
      · exact .inr rfl
      · exact h.2 _

theorem Tri.get_put (x : β) : ∀ (t : Tri β) (d c : ℕ), (t.put x d c).get c = x :: t.get c ∧
    ∀ c', (t.put x d c).get c' = x :: t.get c' ∨ (t.put x d c).get c' = t.get c'
  | .lf [], d, c => Tri.get_new x d c
  | .lf (_::_), _, _ => ⟨rfl,fun _ => .inl rfl⟩
  | .nd a b, d, c => by
    have ia := Tri.get_put x a (d-1) (c/2)
    have ib := Tri.get_put x b (d-1) (c/2)
    rw [Tri.put]
    by_cases e : c % 2 = 0
    · rw [if_pos e]
      refine ⟨by rw [Tri.get,if_pos e,Tri.get,if_pos e]; exact ia.1,fun c' => ?_⟩
      rw [Tri.get,Tri.get]
      split
      · exact ia.2 _
      · exact .inr rfl
    · rw [if_neg e]
      refine ⟨by rw [Tri.get,if_neg e,Tri.get,if_neg e]; exact ib.1,fun c' => ?_⟩
      rw [Tri.get,Tri.get]
      split
      · exact .inr rfl
      · exact ib.2 _

/-- A number for a key, to find its place in a table. -/
class Code (κ : Type) where
  code : κ → ℕ

abbrev Tab (κ ν : Type) := Tri (κ × ν)
def Tab.nil : Tab κ ν := .lf []
def Tab.look [Code κ] [DecidableEq κ] (t : Tab κ ν) (k : κ) : Option ν :=
  ((Tri.get t (Code.code k)).find? fun x => decide (x.1 = k)).map Prod.snd
def Tab.add [Code κ] (t : Tab κ ν) (k : κ) (v : ν) : Tab κ ν := Tri.put (k,v) t 12 (Code.code k)

variable [Code κ] [DecidableEq κ]

theorem Tab.look_nil (k : κ) : (Tab.nil : Tab κ ν).look k = none := rfl
theorem Tab.look_add (t : Tab κ ν) (k k' : κ) (v : ν) :
    (t.add k v).look k' = if k = k' then some v else t.look k' := by
  unfold Tab.look Tab.add
  have h := Tri.get_put (k,v) t 12 (Code.code k)
  by_cases e : k = k'
  · subst e
    rw [if_pos rfl,h.1,List.find?_cons_of_pos (by simp)]; rfl
  · rw [if_neg e]
    rcases h.2 (Code.code k') with q|q
    · rw [q,List.find?_cons_of_neg (by simpa using e)]
    · rw [q]

/-! ## Programs -/

/-- A program with a state. -/
def Prog (σ α : Type) := σ → α × σ
variable {σ α : Type}

def ret (a : α) : Prog σ α := fun s => (a,s)
def Prog.next (m : Prog σ α) (f : α → Prog σ β) : Prog σ β := fun s => let r := m s; f r.1 r.2
def Prog.bnd (m : Prog σ (Option α)) (f : α → Prog σ (Option β)) : Prog σ (Option β) :=
  m.next fun r => match r with
    | none => ret none
    | some a => f a
def Prog.els (m : Prog σ (Option α)) (f : Unit → Prog σ (Option α)) : Prog σ (Option α) :=
  m.next fun r => match r with
    | none => f ()
    | some a => ret (some a)
/-- The first answer in a list. -/
def fst1 (f : α → Prog σ (Option β)) : List α → Prog σ (Option β)
  | [] => ret none
  | x::l => (f x).els fun _ => fst1 f l
/-- All lists, joined. -/
def allL (f : α → Prog σ (List β)) : List α → Prog σ (List β)
  | [] => ret []
  | x::l => (f x).next fun a => (allL f l).next fun b => ret (a++b)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
