import LogicUnity.CrossRepo.HeightWilkenTraceJumpCall

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal
open ConeBuchholzNCardinal hiding O
open O6Gain2 (E ep plus pow)
open ConeDownUniformLower (psiN_mono)
open DotBuchholzWilken (Principal)

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

variable {q : Trace}

/-!
# The replacement cannot pass an upper word with small parameters

A terminal call can hide many predecessors. Replacing it by the first
letter of the next rank keeps the sum below any upper word built
using only strictly smaller calls of its original rank.
-/

theorem jump_base (v : Legal N i t) (g : Low N j (call N j q) t)
    (e : atom N j q ≤ mass N t) :
    atom N j q < mass N t ∧ atom N (j+1) .nil ≤ mass N t := by
  obtain ⟨k, a, r, w, p, E⟩ := peel (atom_principal ..) e
  have va := (w.legal v).parts.2.2.1
  have jk : j < k := by
    rcases (rank_le p).eq_or_lt with rfl|l
    · exact (((w.low g) a (.here ..)).not_ge (va.index_le p)).elim
    · exact l
  rw [E]
  refine ⟨(atom_separate _ jk _ _).trans_le le_self_add, le_trans ?_ le_self_add⟩
  rcases (show j+1 ≤ k from jk).eq_or_lt with e|l
  · subst k
    apply atom_mono
    rw [call_nil]
    exact call_one_le ..
  · exact (atom_separate _ l _ _).le

theorem jump_bound (N j : ℕ) (q : Trace) (n : ℕ) : JumpBound N j q n := by
  induction n with
  | zero => exact fun h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro s z t i l h D vs vt g e
    cases D with
    | here =>
      rw [mass_single] at e
      rw [mass_single, mass_single]
      exact jump_base vt g e
    | inner jk D =>
      rw [mass_single] at e
      rw [mass_single, mass_single]
      exact jump_head ih jk h D vs.parts.2.2.1 vt g e
    | @rest k p r w D =>
      rw [mass_cons] at e
      rw [mass_cons, mass_cons]
      obtain ⟨a, f, u, v⟩ := split_left (atom_principal ..) e
      have b := f.budget
      have l : width r + width a < n := by rw [width] at h; omega
      obtain ⟨m, c⟩ := ih l D vs.parts.2.2.2 (f.legal vt) (f.low g) u
      exact ⟨((add_lt_add_iff_left _).mpr m).trans_le v, (add_le_add le_rfl c).trans v⟩

theorem Jump.compare (D : Jump j q s z) (vs : Legal N l s) (vt : Legal N i t)
    (g : Low N j (call N j q) t) (e : mass N s ≤ mass N t) :
    mass N s < mass N t ∧ mass N z ≤ mass N t :=
  jump_bound N j q _ (Nat.lt_succ_self _) D vs vt g e

theorem Jump.prepare (D : Jump j q s z) (vs : Legal N (j+1) s) (vt : Legal N (j+1) t)
    (g : Low N j (call N j t) t) (e : call N j s = call N j t) (l : call N j t = call N j q) :
    Legal N (j+1) z ∧ mass N z ≤ mass N t := by
  have h : mass N s ≤ mass N t := Low.mass_of_le (e.symm ▸ g) e.le
  have p : Low N j (call N j q) t := l ▸ g
  exact ⟨D.legal vs le_rfl (D.can_raise vt p h), (D.compare vs vt p h).2⟩

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.jump_bound
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Jump.compare
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Jump.prepare

