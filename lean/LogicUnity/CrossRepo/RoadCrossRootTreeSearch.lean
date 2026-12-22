import LogicUnity.CrossRepo.RoadCrossRootBlockLeaves

/-!
# Enumerating finite derivations with partial operations

A derivation has a numbered leaf or a numbered binary rule at its root.
Unary rules can ignore the second premise. An exact graph theorem allows
composition of these searches without an oracle for invalid derivations.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {r₁ r₂ : Result} {r₃ : Letters}
open RawFrozenSuffixCopy RawIsolatedProduct
variable {ds₁ ds₂ ds₃ : Digits} {ij kl mn : ℕ × ℕ}
open OmegaLinedSeeds
variable {Q : Pat} {h₁ h₂ : Trial (ℕ×ℕ)} {ys₁ : List ℕ}
variable {K₁ K₂ : ℕ×ℕ} {j₀ j₁ j₂ j₃ : ℕ×ℕ}
variable {s₁ s₂ s₃ s₄ : Trial Label} {catalog : Alphabet} {flag : Bool}

structure Machine where
  start : Alphabet
  apply : ℕ → Label → Label → Trial Label

open Machine
variable {M : Machine} {u₁ u₂ u₃ : Label}

def Machine.run (M : Machine) : ℕ → ℕ → Trial Label
  | 0,_ => Trial.fail _
  | n+1,c =>
    let k := c.unpair.2
    match c.unpair.1 with
    | 0 => M.start k
    | i+1 => (M.run n k.unpair.1).thenDo fun a=>
      (M.run n k.unpair.2).thenDo (M.apply i a)

inductive Machine.Builds (M : Machine) : Label → Prop
  | leaf {i : ℕ} {v : Label} (h : Hits (M.start i) v) : Builds M v
  | join {i : ℕ} {u v w : Label} (a : Builds M u) (b : Builds M v) (h : Hits (M.apply i u v) w) : Builds M w

def Machine.enumerate (M : Machine) (i : ℕ) : Trial Label := M.run i.unpair.1 i.unpair.2

theorem Machine.run_ok (h : Hits (M.run n i) u₁) : M.Builds u₁ := by
  induction n generalizing i u₁ with
  | zero =>
    rw [run] at h
    exact h.impossible.elim
  | succ n ih =>
    rw [run] at h
    split at h
    · exact .leaf h
    obtain ⟨_,p,t⟩ := h.split
    obtain ⟨_,q,v⟩ := t.split
    exact .join (ih p) (ih q) v

theorem Machine.Builds.codes (h : M.Builds u₁) :
    ∃ c k, ∀ n≥k, Hits (M.run n c) u₁ := by
  induction h with
  | @leaf i v h =>
    refine ⟨Nat.pair 0 i,1,?_⟩
    rintro (_|n) t
    · omega
    simpa only [run,Nat.unpair_pair] using h
  | @join i u v w _ _ h p q =>
    obtain ⟨a,k,r⟩ := p
    obtain ⟨b,l,s⟩ := q
    refine ⟨Nat.pair (i+1) (Nat.pair a b),max k l+1,?_⟩
    rintro (_|n) t
    · omega
    simp only [run,Nat.unpair_pair]
    exact (r n (by omega)).next ((s n (by omega)).next h)

theorem Machine.builds_iff : M.Builds u₁ ↔ ∃ i, Hits (M.enumerate i) u₁ := by
  constructor
  · intro h
    obtain ⟨c,k,r⟩ := h.codes
    exact ⟨Nat.pair k c,by simpa only [enumerate,Nat.unpair_pair] using r k le_rfl⟩
  rintro ⟨i,h⟩
  exact run_ok (n:=i.unpair.1) (i:=i.unpair.2) h

def Machine.tryTape (M : Machine) (P : Pat) (i : ℕ) : Trial (ℕ×ℕ) :=
  (M.enumerate i).thenDo fun v=>if v.1=P then ret v.2 else Trial.fail _

def Machine.fromTape (M : Machine) (P : Pat) := dovetail (M.tryTape P)

theorem Machine.fromTape_ok (h : Hits (M.fromTape P) ij) : M.Builds (P,ij) := by
  obtain ⟨i,w⟩ := dovetail_sound h
  obtain ⟨⟨Q,k⟩,u,v⟩ := w.split
  change Hits (if Q=P then ret k else Trial.fail _) ij at v
  split at v
  next t =>
    obtain rfl := (ret_hits _).unique v
    subst Q
    exact builds_iff.mpr ⟨i,u⟩
  exact v.impossible.elim

theorem Machine.Builds.translate (h : M.Builds (P,ij)) : ∃ j, Hits (M.fromTape P) j := by
  obtain ⟨i,v⟩ := builds_iff.mp h
  have u : Hits (M.tryTape P i) ij := v.next (by simp only [if_true];exact ret_hits _)
  exact dovetail_hits (s:=M.tryTape P) u

theorem Machine.fromTape_iff : (∃ j, Hits (M.fromTape P) j) ↔ ∃ j, M.Builds (P,j) :=
  ⟨fun ⟨_,h⟩=>⟨_,fromTape_ok h⟩,fun ⟨_,h⟩=>h.translate⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Machine.run_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Machine.Builds.codes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Machine.builds_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Machine.fromTape_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Machine.Builds.translate
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Machine.fromTape_iff
