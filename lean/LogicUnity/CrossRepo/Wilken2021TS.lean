import LogicUnity.CrossRepo.Wilken2021Mu

noncomputable section
open Ordinal Classical
namespace LogicUnity.CrossRepo.Wilken2021

abbrev TSOrd := Ordinal.{0}
local notation "O" => TSOrd
local notation "S" => List TSOrd

def IsMultPrincipal (a : O) := IsPrincipal (· * ·) a ∧ 1 < a
def IsEps (a : O) := ω ^ a = a
def IsAddPrincipal (a : O) := IsPrincipal (· + ·) a ∧ a ≠ 0

theorem multPrincipal_edges : ¬ IsMultPrincipal 1 ∧ IsMultPrincipal ω :=
  ⟨fun h => lt_irrefl _ h.2, isPrincipal_mul_omega0, one_lt_omega0⟩

def SeqLexLT (s t : S) := List.Lex (· < ·) s t

theorem SeqLexLT.irrefl (s : S) : ¬ SeqLexLT s s := by
  unfold SeqLexLT
  exact Std.Irrefl.irrefl _

theorem SeqLexLT.trans {s t u : S} (h : SeqLexLT s t) (k : SeqLexLT t u) :
    SeqLexLT s u := List.lex_trans lt_trans h k

theorem SeqLexLT.trichotomy (s t : S) : SeqLexLT s t ∨ s = t ∨ SeqLexLT t s := by
  unfold SeqLexLT
  by_cases h : List.Lex (· < ·) s t
  · exact .inl h
  by_cases k : List.Lex (· < ·) t s
  · exact .inr (.inr k)
  exact .inr (.inl (Std.Trichotomous.trichotomous s t h k))

/-- A nonempty reference part, indexed by its final entry. -/
inductive RefEnd (t : O) : S → O → Prop where
  | first {a} : t < a → IsEps a → a < infOp t → RefEnd t [a] a
  | step {s a b} : RefEnd t s a → a < b → IsEps b → b < infOp t →
      b ≤ muBase t a → RefEnd t (s ++ [b]) b

inductive Tracking (t : O) : S → Prop where
  | single {a} : IsAddPrincipal a → t ≤ a → a < infOp t → Tracking t [a]
  | more {s a b} : RefEnd t s a → IsAddPrincipal b → 1 < b → b < infOp t →
      b ≤ muBase t a → Tracking t (s ++ [b])

def IsTS (t : O) := Tracking (max t 1)
def IsRS (t : O) (s : S) := ∃ b, IsTS t (s ++ [b])

def segPrefix (l : O) : ℕ → S
  | 0 => []
  | n + 1 => segPrefix l n ++ [upsilon (l + n + 1)]

def IsLamRS (l : O) (r : S) :=
  (l = 0 ∨ Order.IsSuccLimit l) ∧ ∃ m : ℕ, ∃ s : S,
    r = segPrefix l m ++ s ∧ (s = [] ∨ ∃ a, RefEnd (max (upsilon (l + m)) 1) s a)

/-- At a segment endpoint the relativizing base is the preceding segment root. -/
def segmentMu (a : O) : O :=
  if h : ∃ i, a = upsilon (i + 1) then muExt (baseΩ (max (upsilon h.choose) 1)) a
  else muBase (max (upsilon ((upsilonSeg a).1 + (upsilonSeg a).2)) 1) a

def IsLamTS (l : O) (s : S) :=
  (l = 0 ∨ Order.IsSuccLimit l) ∧ ∃ b, IsAddPrincipal b ∧
    ((s = [b] ∧ upsilon l ≤ b ∧ b ≤ upsilon (l + 1)) ∨
      ∃ r a, s = r ++ [a, b] ∧ IsLamRS l (r ++ [a]) ∧ 1 < b ∧ b ≤ segmentMu a)

def IsExtRS (s : S) := ∃ l, IsLamRS l s
def IsExtTS (s : S) := ∃ l, IsLamTS l s

def IsMuCover (t a b : O) (s : S) :=
  IsE1 t ∧ IsEps a ∧ t < a ∧ a < infOp t ∧ IsAddPrincipal b ∧ a ≤ b ∧ b < infOp a ∧
    ((s = [a] ∧ a = b) ∨ ∃ c r, s = a :: c :: r ∧ (c :: r).getLast? = some b ∧
      IsTS a (c :: r) ∧ a < c ∧ c ≤ muBase t a)

#print axioms multPrincipal_edges
#print axioms SeqLexLT.irrefl
#print axioms SeqLexLT.trans
#print axioms SeqLexLT.trichotomy
end LogicUnity.CrossRepo.Wilken2021
