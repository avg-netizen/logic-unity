-- Origin: logic-lineages, module Proofs.N61.TerminalCuts; 147 of 183 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.HigherIncoming
import Proofs.N61.RespectContinuity
import Proofs.N61.ThreeBlockReflection

/-! # TerminalCuts

20 of the 20 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`higher_source_incoming_rowTwo`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

def TerminalOne (R : Rows) (a x : Ord) : Prop := x < a ∧ ∀ y < a, x < y → R 1 x y

def TerminalTwo (R : Rows) (a x : Ord) : Prop :=
  x < a ∧ ∀ y < a, x < y → TerminalOne R a y → R 2 x y

def CofinalTerminalOne (R : Rows) (a : Ord) : Prop :=
  ∀ p < a, ∃ x < a, p < x ∧ TerminalOne R a x

theorem terminalOne_iff {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    (h1 : A 1) {a x : Ord} (hA : Order.IsSuccLimit a) :
    TerminalOne R a x ↔ x < a ∧ R 1 x a := by
  apply and_congr_right
  intro hx
  refine ⟨fun H => rowOne_right_at_limit hR h1 hx
    (fun _ hp => hA.isSuccPrelimit.lt_iff_exists_lt.mp hp) (fun d hd hD => ?_),?_⟩
  · rcases lt_or_eq_of_le hd with hd|rfl
    · exact H d hD hd
    · exact row_reflexive hR Nat.one_pos h1 _
  · exact fun h y hY hy => rowOne_between hR h1 hy.le hY.le h

theorem terminalTwo_iff {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    (h1 : A 1) (h2 : A 2) {a x : Ord} (hA : Order.IsSuccLimit a) (hC : CofinalTerminalOne R a) :
    TerminalTwo R a x ↔ x < a ∧ R 2 x a := by
  apply and_congr_right
  intro hx
  refine ⟨fun H => row_through_cofinal_previous hR h1 h2 hx (fun p hp => ?_),?_⟩
  · obtain ⟨y,hy,hYP,hT⟩ := hC p hp
    refine ⟨y,hy,hYP,((terminalOne_iff hR h1 hA).mp hT).2,fun hxy => ?_⟩
    rcases lt_or_eq_of_le hxy with h|rfl
    · exact H y hy h hT
    · exact row_reflexive hR (by decide) h2 _
  · intro h y hy hXY hY
    exact row_respects_previous hR h1 h2 hXY.le h ((terminalOne_iff hR h1 hA).mp hY).2

def pushUnit (a : Ord) (v : ℕ → Ord) : ℕ → Ord := push 1 (fun _ => a) v

def envThree (p x y : Ord) (v : ℕ → Ord) : ℕ → Ord := pushUnit y (pushUnit x (pushUnit p v))

private theorem finOne_const (f : Fin 1 → Ord) : f = fun _ => f 0 := by
  funext i
  rw [Fin.eq_zero i]

theorem sigma_three_unit {R : Rows} {A : ℕ → Prop} {b : Bool} {a : Ord} {p : Matrix} {v : ℕ → Ord} :
    sigma R A b a p [1,1,1] v ↔
      ∃ x < a, ∀ y < a, ∃ z < a, ¬p.eval R A b (envThree x y z v) := by
  rw [sigma_three]
  constructor
  · rintro ⟨w,hw,H⟩
    refine ⟨w 0,hw 0,fun y hy => ?_⟩
    obtain ⟨t,ht,H'⟩ := H (fun _ => y) (fun _ => hy)
    rw [finOne_const w,finOne_const t] at H'
    exact ⟨t 0,ht 0,H'⟩
  · rintro ⟨x,hx,H⟩
    refine ⟨fun _ => x,fun _ => hx,fun u hu => ?_⟩
    obtain ⟨z,hz,H'⟩ := H (u 0) (hu 0)
    rw [finOne_const u]
    exact ⟨fun _ => z,fun _ => hz,H'⟩

def disjoin (p q : Matrix) : Matrix := .neg (.conj (.neg p) (.neg q))

def outerTerminalOne : Matrix :=
  .conj (.neg (.le 1 2)) (disjoin (.le 0 1) (.row 1 1 0))

theorem outerTerminalOne_scope : outerTerminalOne.inScope ([1,1,1].sum+0) := by
  simp [outerTerminalOne,disjoin,Matrix.inScope]

theorem outerTerminalOne_eval {R : Rows} {A : ℕ → Prop} {b : Bool} (h1 : A 1)
    (p x y : Ord) (v : ℕ → Ord) :
    outerTerminalOne.eval R A b (envThree p x y v) ↔ p < x ∧ (x < y → R 1 x y) := by
  simp [outerTerminalOne,disjoin,envThree,pushUnit,push,Matrix.eval,h1,not_le]

theorem cofinalTerminalOne_iff_not_sigma {R : Rows} {A : ℕ → Prop} {b : Bool} (h1 : A 1)
    (a : Ord) (v : ℕ → Ord) :
    CofinalTerminalOne R a ↔ ¬ sigma R A b a outerTerminalOne [1,1,1] v := by
  rw [sigma_three_unit]
  simp only [outerTerminalOne_eval h1]
  constructor
  · intro H h
    obtain ⟨p,hp,hF⟩ := h
    obtain ⟨x,hx,hP,_,hT⟩ := H p hp
    obtain ⟨y,hy,hn⟩ := hF x hx
    exact hn ⟨hP,hT y hy⟩
  · intro H p hp
    by_contra hNone
    apply H
    refine ⟨p,hp,fun x hx => ?_⟩
    by_cases hP : p < x
    · have hT : ¬ TerminalOne R a x := fun h => hNone ⟨x,hx,hP,h⟩
      obtain ⟨y,hy,hXY,hF⟩ : ∃ y < a, x < y ∧ ¬ R 1 x y := by
        by_contra! he
        exact hT ⟨hx,he⟩
      exact ⟨y,hy,fun h => hF (h.2 hXY)⟩
    · exact ⟨x,hx,fun h => hP h.1⟩

def terminalTwoMatrix : Matrix :=
  .conj (.neg (.le 2 3))
    (disjoin (.le 1 2) (disjoin (.conj (.neg (.le 0 1)) (.neg (.row 1 1 0))) (.row 2 2 1)))

theorem terminalTwoMatrix_scope : (.neg terminalTwoMatrix : Matrix).inScope ([1,1,1].sum+1) := by
  simp [terminalTwoMatrix,disjoin,Matrix.inScope]

theorem terminalTwoMatrix_eval {R : Rows} {A : ℕ → Prop} {b : Bool} (h1 : A 1) (h2 : A 2)
    (p x y z : Ord) :
    terminalTwoMatrix.eval R A b (envThree x y z (fun _ => p)) ↔
      p < x ∧ (y ≤ x ∨ (y < z ∧ ¬R 1 y z) ∨ R 2 x y) := by
  simp [terminalTwoMatrix,disjoin,envThree,pushUnit,push,Matrix.eval,h1,h2,not_le,← not_lt] <;> tauto

theorem terminalTwo_witness_sigma {R : Rows} {A : ℕ → Prop} {b : Bool} (h1 : A 1) (h2 : A 2)
    (a p : Ord) :
    sigma R A b a (.neg terminalTwoMatrix) [1,1,1] (fun _ => p) ↔
      ∃ x < a, p < x ∧ TerminalTwo R a x := by
  rw [sigma_three_unit]
  simp only [Matrix.eval,not_not,terminalTwoMatrix_eval h1 h2]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨z,_,hp, _⟩ := h x hx
    refine ⟨x,hx,hp,hx,fun y hy hXY hY => ?_⟩
    obtain ⟨w,hw,_,hR⟩ := h y hy
    rcases hR with hR|⟨hA,hF⟩|hR
    · exact False.elim (hXY.not_ge hR)
    · exact False.elim (hF (hY.2 w hw hA))
    · exact hR
  · rintro ⟨x,hx,hp,_,h⟩
    refine ⟨x,hx,fun y hy => ?_⟩
    by_cases hY : y ≤ x
    · exact ⟨x,hx,hp,Or.inl hY⟩
    · by_cases hT : TerminalOne R a y
      · exact ⟨x,hx,hp,Or.inr (Or.inr (h y hy (lt_of_not_ge hY) hT))⟩
      · obtain ⟨z,hz,hL,hF⟩ : ∃ z < a, y < z ∧ ¬ R 1 y z := by
          by_contra! hn
          exact hT ⟨hy,hn⟩
        exact ⟨z,hz,hp,Or.inr (Or.inl ⟨hL,hF⟩)⟩

theorem higher_endpoints_cofinal_terminalOne {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) (h2 : A 2) {j : ℕ} (hj : 3 ≤ j) (hJ : A j)
    {a c : Ord} (hac : a < c) (h : R j a c) :
    CofinalTerminalOne R a ∧ CofinalTerminalOne R c := by
  have hL := strict_row_source_isLimit hR (Nat.zero_lt_of_lt hj) hJ hac h
  have h₂ : R 2 a c := presented_row_down hR h2 hJ ((by decide : 2 ≤ 3).trans hj) h
  have hC : CofinalTerminalOne R a := by
    intro p hp
    obtain ⟨x,hx,hp,hX⟩ := strict_higher_incoming_rowOne hR h1 le_rfl h2 hac h₂ p hp
    exact ⟨x,hx,hp,(terminalOne_iff hR h1 hL).mpr ⟨hx,hX⟩⟩
  refine ⟨hC,?_⟩
  let v : ℕ → Ord := fun _ => 0
  have hh := presented_row_formula hR hJ h [1,1,1] (by simpa using hj) 0 outerTerminalOne
    outerTerminalOne_scope v (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  exact (cofinalTerminalOne_iff_not_sigma h1 c v).mpr (hh.not.mp
    ((cofinalTerminalOne_iff_not_sigma h1 a v).mp hC))

theorem higher_source_incoming_rowTwo {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) (h2 : A 2) {j : ℕ} (hj : 3 ≤ j) (hJ : A j)
    {a c : Ord} (hac : a < c) (h : R j a c) :
    ∀ p < a, ∃ x < a, p < x ∧ R 2 x a := by
  intro p hp
  obtain ⟨hA,hC⟩ := higher_endpoints_cofinal_terminalOne hR h1 h2 hj hJ hac h
  have ha := strict_row_source_isLimit hR (Nat.zero_lt_of_lt hj) hJ hac h
  have hc := strict_higher_row_target_isLimit hR ((by decide : 2 ≤ 3).trans hj) hJ hac h
  have h₂ : R 2 a c := presented_row_down hR h2 hJ ((by decide : 2 ≤ 3).trans hj) h
  have hT : TerminalTwo R c a := (terminalTwo_iff hR h1 h2 hc hC).mpr ⟨hac,h₂⟩
  have hS : sigma R A b c (.neg terminalTwoMatrix) [1,1,1] (fun _ => p) :=
    (terminalTwo_witness_sigma h1 h2 c p).mpr ⟨a,hac,hp,hT⟩
  have hRep := presented_row_formula hR hJ h [1,1,1] (by simpa using hj) 1 (.neg terminalTwoMatrix)
    terminalTwoMatrix_scope (fun _ => p) (fun _ _ => hp)
  obtain ⟨x,hx,hp',hX⟩ := (terminalTwo_witness_sigma h1 h2 a p).mp (hRep.mpr hS)
  exact ⟨x,hx,hp',((terminalTwo_iff hR h1 h2 ha hA).mp hX).2⟩

end Proofs.N61
