import LogicUnity.CrossRepo.HeightWilkenTraceTop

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
# Recovering the prefix of a collapse index

The last exponent determines a least prefix. A positive such prefix
is itself the index of an exposed earlier letter. Keeping only that
prefix removes the ambiguity caused by absorbed summands.
-/

structure Split (u x y : O) : Prop where
  eq : y = u + ω ^ x
  least : ∀ d < u, d + ω ^ x ≤ u

theorem Split.lt (P : Split u x y) : u < y :=
  (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_eq P.eq.symm

theorem Split.zero (x : O) : Split 0 x (0 + ω ^ x) :=
  ⟨rfl, fun _ l => (l.not_ge zero_le).elim⟩

theorem Split.unique (P : Split u x y) (Q : Split v b y) : x = b ∧ u = v := by
  have e : x = b := by
    rcases lt_trichotomy x b with l|e|l
    · exact ((ConeWilkenCompare.suffix_lt (P.lt.trans_eq Q.eq) l).ne
        (P.eq.symm.trans Q.eq)).elim
    · exact e
    · exact ((ConeWilkenCompare.suffix_lt (Q.lt.trans_eq P.eq) l).ne
        (Q.eq.symm.trans P.eq)).elim
  subst b
  exact ⟨rfl, le_antisymm (le_of_not_gt fun l => P.lt.not_ge (Q.eq.trans_le (P.least _ l)))
    (le_of_not_gt fun l => Q.lt.not_ge (P.eq.trans_le (Q.least _ l)))⟩

theorem index_part (N j : ℕ) (x : O) (t : Trace) :
    ∃ u, Split u x (call N j t + ω ^ x) ∧
      (u = 0 ∨ u = call N j t ∨ ∃ a, Exposed j a t ∧ u = call N j a) := by
  induction m : width t using Nat.strong_induction_on generalizing t with
  | h n ih =>
    have lower (a : Trace) (g : Exposed j a t)
        (e : call N j t + ω ^ x = call N j a + ω ^ x) :
        ∃ u, Split u x (call N j t + ω ^ x) ∧
          (u = 0 ∨ u = call N j t ∨ ∃ b, Exposed j b t ∧ u = call N j b) := by
      obtain ⟨u, p, q⟩ := ih _ (g.short.trans_eq m) a rfl
      refine ⟨u, e.symm ▸ p, ?_⟩
      rcases q with l|l|⟨b, h, l⟩
      · exact .inl l
      · exact .inr (.inr ⟨a, g, l⟩)
      · exact .inr (.inr ⟨b, g.compose h le_rfl, l⟩)
    rcases le_or_gt x (mass N t) with l|l
    · exact ⟨_, ⟨rfl, fun _ p => call_suffix p l⟩, .inr (.inl rfl)⟩
    rcases low_or_last N j t with p|⟨a, g, e⟩
    · have e : call N j t + ω ^ x = peak N j false t + ω ^ x := by
        rw [p.eq, add_assoc, (isPrincipal_add_omega0_opow x).add_eq_right
          ((isNormal_opow one_lt_omega0).strictMono l)]
      rcases peak_mem N j false t with h|⟨a, g, h⟩
      · rw [h] at e
        exact ⟨0, e.symm ▸ Split.zero x, .inl rfl⟩
      · rw [h] at e
        exact lower _ g.exposed e
    · exact lower _ g.exposed (congrArg (· + ω ^ x) e)

theorem prefix_exists (g : Low N j (call N j t) t) :
    ∃ u, Split u (mass N t) (call N j t) ∧ (u = 0 ∨ ∃ a, Exposed j a t ∧ u = call N j a) := by
  have l := g.eq
  rcases peak_mem N j false t with h|⟨a, p, h⟩
  · rw [h] at l
    exact ⟨0, l.symm ▸ Split.zero _, .inl rfl⟩
  · rw [h] at l
    obtain ⟨u, P, Q⟩ := index_part N j (mass N t) a
    refine ⟨_, l.symm ▸ P, ?_⟩
    rcases Q with e|e|⟨b, h, e⟩
    · exact .inl e
    · exact .inr ⟨_, p.exposed, e⟩
    · exact .inr ⟨_, p.exposed.compose h le_rfl, e⟩

theorem Split.top (v : Legal (j+1) i t) (p : Split u (mass (j+1) t) (call (j+1) j t)) :
    u = 0 := by
  have q := Split.zero (mass (j+1) t)
  rw [zero_add, ← top_call v] at q
  exact (p.unique q).2

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Split.unique
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.index_part
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.prefix_exists
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Split.top

