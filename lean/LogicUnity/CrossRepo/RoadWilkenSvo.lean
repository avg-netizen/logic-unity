import LogicUnity.CrossRepo.RoadWilkenSvoRepaired
import LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalComplete
import LogicUnity.CrossRepo.FiniteArityVeblenSurj
import LogicUnity.CrossRepo.HeightRichTowerBands

/-!
# Agreement at all indices below the small Veblen ordinal

`complete_below_svo`: for every presentation `R` of the two rows, the component starts and the
walls agree with the repaired functions at every index below the small Veblen ordinal, and all
four functions agree at every epsilon number there.
-/

namespace LogicUnity.CrossRepo.RoadWilkenSvo
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily cube_family_normal)
open DotWilkenQuaternaryIntervalComplete (all_lower_arity_wall_step)
open RnTernaryVeblen (F F_normal F_pos)
open FiniteArityVeblen (V V_pad V_zeros V_nil lt_of_lex LexLt svoStep lt_svo_iff)
open FiniteArityVeblenSurj (exists_nf strip_zeros not_fixedAt_of_lt_svoStep)
open WilkenInterval (CompleteBelow assemble)
open WilkenLocation (Agreement ExactWall)
open RoadWilkenSvoRepaired
noncomputable section
set_option maxHeartbeats 4000000

theorem svo_lt_chain : smallVeblenOrdinal < nativeChainIndex 1 :=
  HeightRichTowerBands.theta_opow_omega_le_answer_le_coreBound.2.2.2.1.trans_eq
    HeightChainUpper.host.symm

/-- An epsilon number below the small Veblen ordinal is a finite-arity Veblen value with
positive first coordinate and all coordinates and the index below it. -/
theorem eps_coordinates {a : O} (E : IsEps a) (H : a < smallVeblenOrdinal) :
    ∃ (k : O) (l : List O) (i : O), 0 < k ∧ V F (k :: l) i = a ∧
      (∀ x ∈ k :: l, x < a) ∧ i < a := by
  obtain ⟨d, hd⟩ := lt_svo_iff.1 H
  obtain ⟨l, i, _, hv, hl, hi⟩ := exists_nf (d + 1) F_normal F_pos a ⟨a, E⟩
    (not_fixedAt_of_lt_svoStep (one_lt_of_eps E) hd)
  rw [hv] at hl hi
  have ne : ∃ c ∈ l, c ≠ 0 := by
    by_contra! h
    rw [List.eq_replicate_iff.2 ⟨rfl, h⟩, V_zeros F_normal F_pos] at hv
    exact (F_normal.strictMono hi).ne (hv.trans E.symm)
  obtain ⟨j, k, l', k0, rfl⟩ := strip_zeros l ne
  rw [V_pad F_normal F_pos] at hv
  exact ⟨k, l', i, pos_iff_ne_zero.2 k0, hv,
    fun x hx => hl x (List.mem_append_right _ hx), hi⟩

/-- With at most two coordinates before the index, the value is not in the range of
`φ(1,0,0,·)`, hence the lower-arity step applies. -/
theorem not_cube {k a i : O} {l : List O} (Hl : l.length ≤ 1) (Ea : V F (k :: l) i = a)
    (HC : ∀ x ∈ k :: l, x < a) (I : i < a) : a ∉ Set.range cubeFamily := by
  rintro ⟨x, hx⟩
  change V F [1, 0, 0] x = a at hx
  let p := List.replicate (3 - (k :: l).length) (0 : O) ++ (k :: l)
  have hp : V F p i = a := (congrFun (V_pad F_normal F_pos _ _) i).trans Ea
  have ap : 0 < a := zero_le.trans_lt I
  have lt : V F p i < V F [1, 0, 0] x := by
    apply lt_of_lex F_normal F_pos
    · simp only [p, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega
    · obtain ⟨m, hm⟩ : ∃ m, 3 - (k :: l).length = m + 1 :=
        ⟨1 - l.length, by simp only [List.length_cons]; omega⟩
      simp only [p, hm, List.replicate_succ, List.cons_append]
      exact Or.inl zero_lt_one
    · rw [hx]
      intro c hc
      rcases List.mem_append.1 hc with h | h
      · rw [List.eq_of_mem_replicate h]; exact ap
      · exact HC c h
    · rwa [hx]
  exact lt.ne (hp.trans hx.symm)

/-- One step: agreement at an epsilon number below the small Veblen ordinal from exact walls
at all smaller ordinals. -/
theorem svo_step {R : Rows} (hR : presents (· ≤ 2) false R) {a : O}
    (H : a < smallVeblenOrdinal) (E : IsEps a) (Earlier : ∀ b < a, ExactWall b) :
    Agreement R a := by
  have B := H.trans svo_lt_chain
  obtain ⟨k, l, i, KP, Ea, HC, I⟩ := eps_coordinates E H
  rcases Nat.lt_or_ge 1 l.length with Hl | Hl
  · have ne : l ≠ [] := by rintro rfl; simp at Hl
    have sp : l.dropLast ++ [l.getLast ne] = l := List.dropLast_append_getLast ne
    refine list_agreement_of_earlier hR (rest := l.dropLast) (δ := l.getLast ne) (i := i) KP
      (by rw [List.length_dropLast]; omega) (by rw [List.cons_append, sp]; exact Ea) B ?_
      (HC _ (List.mem_cons_of_mem _ (List.getLast_mem ne))) I Earlier
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact HC _ List.mem_cons_self
    · exact HC x (List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hx))
  · refine all_lower_arity_wall_step hR B E (fun M => ?_) Earlier
    exact not_cube Hl Ea HC I ⟨a, (mem_range_deriv cube_family_normal).1 M⟩

/-- **Agreement below the small Veblen ordinal**: `kappaVal R x = fixedOps.kappa [] x` and
`lhVal x = (trackingPair [] x).total` for every `x` below it, and full agreement of the four
functions at every epsilon number below it. -/
theorem complete_below_svo {R : Rows} (hR : presents (· ≤ 2) false R) :
    CompleteBelow R smallVeblenOrdinal :=
  assemble hR svo_lt_chain.le fun _ H E Earlier => svo_step hR H E Earlier

/-- The same with the definitions of `CompleteBelow`, `ExactWall` and `Agreement` written out. -/
theorem below_svo_unfolded {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ x < smallVeblenOrdinal,
      kappaVal R x = Wilken2021W98RecursiveEmptyScopeKappa.fixedOps.kappa [] x ∧
      lhVal x = (Wilken2021W98RecursiveEmptyScopeKappa.trackingPair [] x).total ∧
      (IsEps x → muVal R x = muBase 1 x ∧ ∀ j ≤ muVal R x,
        nuVal R x j = Wilken2021W98RecursiveEmptyScopeKappa.fixedOps.nu [x] j) := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := complete_below_svo hR x hx
  exact ⟨h1, h2, fun E => ⟨(h3 E).2.1, (h3 E).2.2.1⟩⟩

end
end LogicUnity.CrossRepo.RoadWilkenSvo
