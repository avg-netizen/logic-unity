import LogicUnity.CrossRepo.JointPinsWellorderPieceRedress

/-!
# Computing a common extension of omission words in every insertion system
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {i n k : ℕ} {w : List ℕ}

open Reindex (route)
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb finsetEmb)
variable {B : EmbeddingAlgebra.{0,v} ℕ} (b : B.A)
local notation "names" => Limit.Obj («D»:=B) b
local notation "reindex" => Limit.relabel («D»:=B) b
local notation "baseName" => Limit.anchor («D»:=B) b
local notation "omit₁" => Limit.step («D»:=B) b
local notation "functor₀" => @Limit.pred B b
variable {P₀ : Type w} (s : Insertion P₀) {j : ℕ}

def traverse : List ℕ → P₀ → P₀
  | [],a => a
  | i :: l,a => s.jump i (traverse l a)

theorem traverse_append (l r : List ℕ) (a : P₀) :
    traverse s (l ++ r) a = traverse s l (traverse s r a) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,traverse,traverse,ih]

def crossing (i : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (i,[])
  | j :: l =>
    let (a,r) := crossing i l
    if j ≤ a then (a+1,j::r) else (a,(j+1)::r)

theorem cross_eq (i : ℕ) (l : List ℕ) (p : P₀) :
    s.jump (crossing i l).1 (traverse s l p) = traverse s (crossing i l).2 (s.jump i p) := by
  induction l with
  | nil => rfl
  | cons j l h =>
    obtain ⟨a,r,e⟩ : ∃ a r, crossing i l = (a,r) := ⟨_,_,rfl⟩
    rw [e] at h
    rw [crossing,e,traverse]
    change s.jump a (traverse s l p) = traverse s r _ at h
    by_cases t : j ≤ a
    · simp only [if_pos t,traverse,s.diamond t,h]
    have q : a ≤ j := le_of_not_ge t
    simp only [if_neg t,traverse,← s.diamond q,h]

def joinWords (l : List ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([],l)
  | i :: r =>
    let (a,b) := joinWords l r
    let (j,c) := crossing i b
    (j::a,c)

theorem join_eq (l r : List ℕ) (p : P₀) :
    traverse s (joinWords l r).1 (traverse s l p) =
    traverse s (joinWords l r).2 (traverse s r p) := by
  induction r with
  | nil => rfl
  | cons i r h =>
    rw [joinWords]
    simp only [traverse,h,cross_eq]

def indices : Insertion ℕ where
  jump := skipAt
  diamond := by
    intro i j l x
    simp only [skipAt]
    split_ifs <;> omega

theorem traverse_indices (w : List ℕ) (i : ℕ) : traverse indices w i = route w i := by
  induction w with
  | nil => rfl
  | cons j w h => rw [traverse,h]; rfl

theorem join_routing (l r : List ℕ) :
    compEmb (routing (joinWords l r).1) (routing l) =
    compEmb (routing (joinWords l r).2) (routing r) := by
  ext i
  have e := join_eq indices l r i
  simp only [traverse_indices] at e
  exact e

theorem join_names (l r : List ℕ) (x : names ℕ) :
    reindex (routing (joinWords l r).1) (reindex (routing l) x) =
    reindex (routing (joinWords l r).2) (reindex (routing r) x) := by
  rw [← Limit.relabel_comp,← Limit.relabel_comp,join_routing]

theorem traverse_hole (h : i ∉ Set.range (route w)) (p : P₀) :
    s.jump i (traverse s w p) = s.jump (i+1) (traverse s w p) := by
  induction w generalizing i with
  | nil => exact (h ⟨i,rfl⟩).elim
  | cons j w ih =>
    rw [traverse]
    rcases lt_trichotomy i j with a|rfl|a
    · have t : i ∉ Set.range (route w) := by
        rintro ⟨k,e⟩
        exact h ⟨k,(congrArg (skipAt j) e).trans (if_pos a)⟩
      rw [← s.diamond a.le,← s.diamond (Nat.succ_le_of_lt a),ih t]
    · exact (s.diamond le_rfl _).symm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have l : j ≤ i := by omega
    have t : i ∉ Set.range (route w) := by
      rintro ⟨k,e⟩
      exact h ⟨k,(congrArg (skipAt j) e).trans (if_neg l.not_gt)⟩
    rw [s.diamond l,s.diamond (Nat.le_succ_of_le l),ih t]

#print axioms traverse_hole
#print axioms traverse_append
#print axioms cross_eq
#print axioms join_eq
#print axioms traverse_indices
#print axioms join_routing
#print axioms join_names

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
