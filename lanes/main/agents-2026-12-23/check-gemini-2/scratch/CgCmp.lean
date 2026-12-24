import LogicUnity.CrossRepo.PointerCoverExactCompare

/-! check-gemini-2, module 3: what the comparison of A-R2285 says, in terms of raw tapes and their ranks. -/

namespace CheckGemini2
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above.Words
set_option autoImplicit false
variable {T : ℕ → Pat} {F : K → K}

/-- Two legal terms print valid tapes, each with exactly one raw rank, and `cmp` tells how the ranks compare. -/
theorem cmp_tapes (g : Jumps T F) {u v : Mixed} (hu : u.legal) (hv : v.legal) :
    Valid (u.tape T) ∧ Valid (v.tape T) ∧ ∃ α β : K, (∀ x, HasRankRaw (u.tape T) x ↔ x = α) ∧ (∀ x, HasRankRaw (v.tape T) x ↔ x = β) ∧
      (u.cmp v = .lt ↔ α < β) ∧ (u.cmp v = .eq ↔ α = β) ∧ (u.cmp v = .gt ↔ β < α) := by
  have a := Mixed.literal g u hu
  have b := Mixed.literal g v hv
  exact ⟨a.1, b.1, u.rank F, v.rank F, fun x => ⟨fun h => hasRankRaw_unique h a.2, fun h => h ▸ a.2⟩,
    fun x => ⟨fun h => hasRankRaw_unique h b.2, fun h => h ▸ b.2⟩, Mixed.cmp_lt_iff g u v, Mixed.cmp_eq_iff g u v, Mixed.cmp_gt_iff g u v⟩

/-- The hypothesis on the base is met by the epsilon base. -/
example : Jumps epsStep (fun x => Ordinal.epsilon x) := epsilon_jump

/-- Two of the module's own examples are not legal: they print no recognized tape, and `raw_cmp_spec` says nothing on them. -/
theorem not_legal : ¬ Mixed.g1b.legal ∧ ¬ Mixed.g2gt.legal := by
  constructor
  all_goals
    rintro ⟨_, _, _, h⟩
    rcases h 0 (by simp [lower]) with h | ⟨_, h⟩ <;> simp [lower, low] at h

/-- Legal terms in their place, with one child. -/
def one : Mixed := .move .seed .seed 1 (fun _ => .seed) [0]
def two : Mixed := .move .seed Mixed.g2raise 1 (fun _ => .seed) [0]

theorem nil_ok : Allowed (lower 0 []) := fun j h => absurd h (by simp [lower])
theorem one_ok : Allowed (lower 1 [0]) := fun j h => by
  have : lower 1 [0] = [0] := by decide
  simp only [this] at h ⊢
  have : j = 0 := by simp at h; omega
  subst this; exact Or.inl rfl
theorem a_ok : Mixed.g1a.legal := ⟨trivial, trivial, fun i => i.elim0, nil_ok⟩

/-- Neither case is empty on legal terms: different ranks and equal ranks occur within one grade. -/
theorem legal_examples :
    (Mixed.g1a.legal ∧ one.legal ∧ Mixed.g1a.grade = one.grade ∧ Mixed.g1a.cmp one = .lt) ∧
    (Mixed.g2raise.legal ∧ two.legal ∧ Mixed.g2raise.grade = two.grade ∧ Mixed.g2raise.cmp two = .lt) ∧
    (Mixed.g1eq1.legal ∧ Mixed.g1eq2.legal ∧ Mixed.g1eq1.cmp Mixed.g1eq2 = .eq ∧ Mixed.g1eq1 ≠ Mixed.g1eq2) :=
  have e1 : Mixed.g1eq1.legal := ⟨a_ok, trivial, fun i => i.elim0, nil_ok⟩
  ⟨⟨a_ok, ⟨trivial, trivial, fun _ => trivial, one_ok⟩, by decide, by decide⟩,
   ⟨a_ok, ⟨trivial, a_ok, fun _ => trivial, one_ok⟩, by decide, by decide⟩,
   ⟨e1, ⟨trivial, e1, fun i => i.elim0, nil_ok⟩, by decide, by simp [Mixed.g1eq1, Mixed.g1eq2, Mixed.g1a]⟩⟩

#print axioms cmp_tapes
#print axioms not_legal
#print axioms legal_examples
end CheckGemini2
