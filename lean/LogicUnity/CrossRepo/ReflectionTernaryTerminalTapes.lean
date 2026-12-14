import LogicUnity.CrossRepo.ReflectionTernaryMarkedLadder

/-! A canonical certificate for a class of Clean tapes whose active
triples may overlap arbitrarily in their heads and middles. The only
role separation is that a roof is never reused as either lower pin.
No disjoint support windows or global pair clique are assumed. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawMacroLeaves LogicUnity.CrossRepo.RawAffineTransient
open LogicUnity.CrossRepo.RawOrderedCopy LogicUnity.Lanes.AstraA8
open Ordinal Cardinal Set Order

def Demand (P : Pat) (a b c : ℕ) : Prop :=
  (3 ≤ a ∧ ([a,b,c],1) ∈ P) ∨ ([0,1,2,a,b,c],3) ∈ P

def RoofOf (P : Pat) (c : ℕ) : Prop := ∃ a b, Demand P a b c

/-- No demands of higher active step, and active roofs do not reenter
as first or second pins. Other overlaps are unconstrained. -/
structure TerminalTriples (P : Pat) : Prop where
  high : ∀ r∈P, 3≤hd r → ∃ a b c, r=([a,b,c],1)
  noReuse : ∀ {a b c}, Demand P a b c → ¬ RoofOf P a ∧ ¬ RoofOf P b

private theorem demand_shape {P : Pat} (v : Valid P) {a b c : ℕ} (h : Demand P a b c) :
    a<b ∧ c=b+1 := by
  rcases h with ⟨_,hm⟩ | hm
  · obtain ⟨i,row⟩ := row_mem v hm
    have inc := row.increasing
    have ab : a<b := (List.pairwise_cons.mp inc).1 b (by simp)
    have own : b=i := by simpa [fromEnd] using row.own
    have next : c=i+1 := by simpa [fromEnd] using row.next
    exact ⟨ab,own.symm ▸ next⟩
  · obtain ⟨i,row⟩ := row_mem v hm
    have inc := row.increasing
    have pair := (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp inc).2).2).2
    have ab : a<b := (List.pairwise_cons.mp pair).1 b (by simp)
    have own : b=i := by simpa [fromEnd] using row.own
    have next : c=i+1 := by simpa [fromEnd] using row.next
    exact ⟨ab,own.symm ▸ next⟩

theorem terminalTriples_cert {P : Pat} (v : Valid P) (t : TerminalTriples P) :
    ∃ θ : ℕ → RegPoint (ℵ_ (0+1)), CleanRows.Cert system P θ := by
  classical
  let d : Cardinal.{0} := ℵ_ (0+1)
  have unc : ℵ₀<d := by simp [d]
  let q : RegPoint d := ⟨0,ord_pos.mpr (zero_le.trans_lt unc)⟩
  obtain ⟨X,_,inc,step,_,edges⟩ := countable_marked_ladder q
  let θ (i : ℕ) := if RoofOf P i then regSucc unc (X (i-1)) else X i
  have low (i : ℕ) (hi : ¬RoofOf P i) : θ i = X i := if_neg hi
  have roof (i : ℕ) (hi : RoofOf P i) : θ i = regSucc unc (X (i-1)) := if_pos hi
  have posRoof (i : ℕ) (hi : RoofOf P i) : 0 < i := by
    obtain ⟨a,b,h⟩ := hi
    have e := (demand_shape v h).2
    omega
  have pair (a b c : ℕ) (H : Demand P a b c) :
      system.Act [θ a,θ b,θ c] 1 := by
    have sh := demand_shape v H
    have nr := t.noReuse H
    rw [low _ nr.1,low _ nr.2,roof _ ⟨a,b,H⟩,sh.2,Nat.add_sub_cancel]
    exact (act_triple ..).2 (top_down (edges _ _ sh.1)
      (point_lt_succ unc _) (point_lt_succ unc _))
  refine ⟨θ,⟨?_,?_⟩⟩
  · intro i j ij _
    have left (k : ℕ) : θ k ≤ X k := by
      by_cases hk : RoofOf P k
      · rw [roof _ hk]
        have e : k-1+1=k := by have := posRoof _ hk; omega
        exact (e ▸ step (k-1)).le
      · rw [low _ hk]
    by_cases hj : RoofOf P j
    · rw [roof _ hj]
      exact ((left _).trans (inc.monotone (by omega))).trans_lt (point_lt_succ unc _)
    · rw [low _ hj]
      exact (left _).trans_lt (inc ij)
  · intro r hr
    refine ⟨?_ ,?_⟩
    · intro h
      obtain ⟨a,b,c,rfl⟩ := t.high _ hr h
      exact pair a b c (Or.inl ⟨h,hr⟩)
    · rintro p i j rfl
      exact pair p i j (Or.inr hr)

theorem ranked_of_terminalTriples {P : Pat} (v : Valid P) (c : Clean P) (t : TerminalTriples P) :
    Ranked P := by
  obtain ⟨θ,h⟩ := terminalTriples_cert v t
  exact CleanRows.clean_ranked_of_cert system v c h

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.terminalTriples_cert
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.ranked_of_terminalTriples
