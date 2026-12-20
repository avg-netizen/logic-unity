import LogicUnity.CrossRepo.HeightWilkenTraceSuffix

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

/-!
# Comparing a changed higher call

An upper argument contains only small rank j occurrences. If a
higher call in it already dominates the lower call, compare there.
Otherwise the argument itself must increase. The last occurrences
inside the lower call are handled independently by the same induction.
-/

variable {p q w : Trace}

def JumpBound (N j : ℕ) (q : Trace) (n : ℕ) : Prop :=
  ∀ {s z t : Trace} {i l : ℕ}, width s + width t < n → Jump j q s z →
    Legal N l s → Legal N i t → Low N j (call N j q) t → mass N s ≤ mass N t →
      mass N s < mass N t ∧ mass N z ≤ mass N t

theorem jump_call (H : JumpBound N j q n) (jk : j < k)
    (h : width s + width t < n) (D : Jump j q s z)
    (vs : Legal N (k+1) s) (v : Legal N (k+1) t) (g : Low N j (call N j q) t) (e : call N k s ≤ call N k t) :
    call N k s < call N k t ∧ call N k z ≤ call N k t := by
  induction m : width s + width t using Nat.strong_induction_on generalizing s t z with
  | h r ih =>
    by_cases u : Low N k (call N k s) t
    · obtain ⟨l, l'⟩ := H h D vs v g (u.mass_of_le e)
      have smaller {a b : Trace} (ga : Occ k a true s) (E : Jump j q a b) :
          call N k a < call N k t ∧ call N k b ≤ call N k t := by
        have w := ga.short
        exact ih (width a + width t) (by omega) (by omega) E (ga.legal vs).2 v g ((ga.le_call N).trans e) rfl
      constructor
      · have b := (previous_lt N k s).trans_le e
        refine max_lt (call_suffix_lt b l) (peak_lt (call_pos ..) ?_)
        intro a ga
        obtain ⟨b, _, t⟩ := D.last_old jk ga
        exact (smaller ga t).1
      · have b : peak N k false z < call N k t :=
          peak_lt (call_pos ..) fun _ gz => ((D.prior jk gz).lt_call N).trans_le e
        refine max_le (call_suffix b l') (peak_le ?_)
        intro a ga
        rcases D.last_new jk ga with rfl|⟨b, gb, B⟩
        · rw [call_nil]
          exact call_one_le ..
        · exact (smaller gb B).2
    · unfold Low at u
      push Not at u
      obtain ⟨a, ⟨_, ga⟩, p⟩ := u
      have w := ga.short
      obtain ⟨l, m⟩ := ih (width s + width a) (by omega) (by omega) D vs
        (ga.legal v).2 (g.inside ga jk.le) p rfl
      exact ⟨l.trans_le (ga.le_call N), m.trans (ga.le_call N)⟩

theorem jump_head (H : JumpBound N j q n) (jk : j < k)
    (h : width (single k s) + width t < n + 1) (D : Jump j q s z)
    (vs : Legal N (k+1) s) (v : Legal N i t) (g : Low N j (call N j q) t) (e : atom N k s ≤ mass N t) :
    atom N k s < mass N t ∧ atom N k z ≤ mass N t := by
  obtain ⟨l, a, r, w, p, E⟩ := peel (atom_principal ..) e
  have va := (w.legal v).parts.2.2.1
  have ub := w.budget
  rw [E]
  rcases (rank_le p).eq_or_lt with rfl|kl
  · have f := (w.low g).inner jk.le
    have b : width s + width a < n := by
      simp only [single, width] at ub h
      omega
    obtain ⟨m, q⟩ := jump_call H jk b D vs va f (va.index_le p)
    exact ⟨(vs.strict m).trans_le le_self_add,
      (atom_mono q).trans le_self_add⟩
  · exact ⟨(atom_separate _ kl _ _).trans_le le_self_add,
      (atom_separate _ kl _ _).le.trans le_self_add⟩

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.jump_call
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.jump_head

