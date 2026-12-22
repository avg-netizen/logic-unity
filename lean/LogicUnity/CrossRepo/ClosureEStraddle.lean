import LogicUnity.CrossRepo.JointPinsOpusRestart

/-! Exact form of `S_E = C_E`: for each finite set, ONE positive copy below `S_E` whose upper
part can be pasted onto the untouched lower part. Only rows straddling `S_E` have to be tested. -/

namespace LogicUnity.CrossRepo.ClosureEStraddle

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsStageOne

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The identity below `s`, and `h` from `s` on. -/
def paste (s : Ω) (h : Ω → Ω) (p : Ω) : Ω := if p < s then p else h p

theorem paste_lo {s p : Ω} {h : Ω → Ω} (l : p < s) : paste s h p = p := if_pos l
theorem paste_hi {s p : Ω} {h : Ω → Ω} (l : s ≤ p) : paste s h p = h p := if_neg (not_lt.mpr l)

/-- `h` copies `F` below `s`, puts the upper part above the lower part, and keeps the rows of `F`
that start below `s` and end at or above it, when the lower part is left where it is. -/
structure Straddle (s : Ω) (F : Finset Ω) (h : Ω → Ω) : Prop where
  mono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q
  bound : ∀ p ∈ F, h p < s
  keep : ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → E m (h ∘ u) (h ∘ v)
  above : ∀ p ∈ F, p < s → ∀ q ∈ F, s ≤ q → p < h q
  mixed : ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → u 0 < s → s ≤ u m →
    E m (paste s h ∘ u) (paste s h ∘ v)

theorem core_of_straddle {s : Ω} (nc : NoCross s) (H : ∀ F : Finset Ω, ∃ h, Straddle s F h) :
    Core s := by
  intro c sc
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => sc.le⟩, fun F low => ?_⟩
  obtain ⟨h, r⟩ := H F
  refine ⟨paste s h, ?_, fun p _ l => paste_lo l, fun _ _ hy => absurd (low _ hy) (lt_irrefl _),
    ?_, ?_⟩
  · intro p hp q hq pq
    rcases lt_or_ge q s with l | l
    · rwa [paste_lo l, paste_lo (pq.trans l)]
    · rcases lt_or_ge p s with k | k
      · rw [paste_lo k, paste_hi l]; exact r.above p hp k q hq l
      · rw [paste_hi k, paste_hi l]; exact r.mono p hp q hq pq
  · intro p hp
    rcases lt_or_ge p s with k | k
    · rwa [paste_lo k]
    · rw [paste_hi k]; exact r.bound p hp
  · intro m u v e inF
    rcases lt_or_ge (u m) s with k | k
    · -- the whole row is below `s`, because no row crosses `s`
      have ul (i) (hi : i ≤ m) : u i < s := by
        rcases hi.eq_or_lt with rfl | l
        exacts [k, (e.shape.left i m l le_rfl).trans k]
      exact e.congr (fun i hi => (paste_lo (ul i hi)).symm)
        (fun i hi => (paste_lo (nc m u v e i hi (ul i hi))).symm)
    · rcases lt_or_ge (u 0) s with l | l
      · exact r.mixed m u v e inF l k
      · have uh (i) (hi : i ≤ m) : s ≤ u i := by
          rcases Nat.eq_zero_or_pos i with rfl | j
          exacts [l, l.trans (e.shape.left 0 i j hi).le]
        exact (r.keep m u v e inF).congr (fun i hi => (paste_hi (uh i hi)).symm)
          (fun i hi => (paste_hi ((uh i hi).trans (e.shape.le i hi))).symm)

theorem straddle_of_core [NoMaxOrder Ω] {s : Ω} (core : Core s) (F : Finset Ω) :
    ∃ h, Straddle s F h := by
  obtain ⟨h, mono, fix, bound, keep⟩ := core.reflect F
  have eq (p) (hp : p ∈ F) : paste s h p = h p := by
    rcases lt_or_ge p s with k | k
    · rw [paste_lo k, fix p hp k]
    · exact paste_hi k
  refine ⟨h, mono, bound, keep, fun p hp l q hq k => ?_, fun m u v e inF _ _ => ?_⟩
  · have := mono p hp q hq (l.trans_le k)
    rwa [fix p hp l] at this
  · exact (keep m u v e inF).congr (fun i hi => (eq _ (inF i hi).1).symm)
      (fun i hi => (eq _ (inF i hi).2).symm)

/-- **Exact criterion.** -/
theorem stageOne_eq_coreLimit_iff_straddle (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔
      ∀ F : Finset Ω, ∃ h, Straddle (iterCore hreg 1).1 F h := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  constructor
  · intro e
    exact straddle_of_core (e ▸ coreLimit_isCore hreg)
  · intro H
    have core := core_of_straddle (noCross_stageOne hreg) H
    refine (stageOne_eq_coreLimit_iff_param_closed hreg).mpr fun k q t ht => ?_
    exact core_iff_param_demands.mp core k q t ht

end LogicUnity.CrossRepo.ClosureEStraddle

#print axioms LogicUnity.CrossRepo.ClosureEStraddle.core_of_straddle
#print axioms LogicUnity.CrossRepo.ClosureEStraddle.straddle_of_core
#print axioms LogicUnity.CrossRepo.ClosureEStraddle.stageOne_eq_coreLimit_iff_straddle
