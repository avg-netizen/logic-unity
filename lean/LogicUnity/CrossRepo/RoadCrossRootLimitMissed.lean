import LogicUnity.CrossRepo.RoadCrossRootLimit
import LogicUnity.CrossRepo.RoadCrossRootCutCriterion

/-!
# CROSS-ROOT: a valid limit tape below the height that `transFirst` misses

`missed epsStep` is outside `CompositeInput`. Each clause of the definition is excluded by
one lemma about the concrete tape.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RawCallOrder RawLiteralReach RawFrozenSuffixCopy RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The Mixed tape `move seed seed` at the epsilon base, followed by its own inscribed step
and the closing row over that step. -/
abbrev M0 : Pat := missed epsStep

/-! ## Facts about the concrete tape, by kernel evaluation -/

set_option maxRecDepth 100000 in
theorem m0_not_recognized : recognized epsStep M0 = false := by decide

set_option maxRecDepth 100000 in
theorem m0_len : M0.length = 41 := by decide

set_option maxRecDepth 100000 in
theorem m0_case : Raw.case M0 = .limit := by decide

set_option maxRecDepth 100000 in
theorem m0_not_pure : ¬ RawNodeProjection.Pure M0 := by
  unfold RawNodeProjection.Pure
  decide

set_option maxRecDepth 100000 in
theorem m0_pointer : (M0.getLast?.map fun r => r.1.getD 3 0) = some 25 := by decide

set_option maxRecDepth 100000 in
/-- Every row after the third points back to an earlier row at or after row 3. -/
theorem m0_back : ∀ n < 41, 3 ≤ n → ∃ y ∈ (M0.getD n ([],0)).1, 3 ≤ y ∧ y ≤ n := by decide

/-! ## One lemma for each clause -/

theorem omega_ne (D : Pat) : omegaPointer D ≠ M0 := by
  intro h
  have e := congrArg (fun P : Pat => P.getLast?.map fun r => r.1.getD 3 0) h
  simp only [omegaPointer,List.getLast?_concat,Option.map_some] at e
  rw [m0_pointer] at e
  simp [nodeRow] at e

theorem unary_ne {Q : Pat} : ¬ Unary M0 Q := by
  intro w
  rcases w with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩ <;> rw [m0_case] at c <;> cases c

theorem lift_zero' (D : Pat) : Lift 0 D = D := by
  have id' : sh 3 0 = id := by
    funext x
    simp [sh]
  unfold Lift
  conv_rhs => rw [← List.map_id D]
  refine List.map_congr_left fun r _ => ?_
  change (List.map (sh 3 0) r.1, r.2) = r
  rw [id']
  simp

theorem valid_peel {V : Pat} (v : Valid V) : base ++ V.drop 2 = V := by
  obtain ⟨D,e⟩ := v.starts
  rw [← e]
  simp [base]

/-- An isolated sum equal to the tape has a trivial summand. -/
theorem inflate_cases {U D : Pat} (vU : Valid U) (h : inflate U D = M0) :
    U = M0 ∨ (U = base ∧ base ++ D = M0) := by
  rcases D with _|⟨d0,D'⟩
  · left
    simpa [inflate,Lift] using h
  right
  have two : base.length ≤ U.length := vU.starts.length_le
  have b2 : base.length = 2 := rfl
  by_cases n2 : U.length = 2
  · have ub : base = U := vU.starts.eq_of_length_le (by rw [n2,b2])
    subst ub
    refine ⟨rfl,?_⟩
    rw [inflate,show base.length - 2 = 0 from rfl,lift_zero'] at h
    exact h
  · exfalso
    have len : U.length < 41 := by
      have x := congrArg List.length h
      rw [inflate,List.length_append,Lift,List.length_map,List.length_cons,m0_len] at x
      omega
    obtain ⟨y,hy,y3,yn⟩ := m0_back U.length len (by omega)
    have row : M0.getD U.length ([],0) = mapRow (sh 3 (U.length - 2)) d0 := by
      rw [← h,inflate,Lift,List.map_cons,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
      rfl
    rw [row] at hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    unfold sh at y3 yn
    split_ifs at y3 yn <;> omega

theorem power_lt_core : powerLimit < coreBound := by
  have w : (ω:O) < coreBound := (omega0_lt_epsilon 0).trans Series.core_large
  have p : (ω:O)^(ω:O) < coreBound := by
    have x := (isNormal_opow one_lt_omega0).strictMono w
    rwa [core_power] at x
  have x := base_step.normal.strictMono p
  rw [core_epsilon] at x
  exact x

theorem block_ne {U : Pat} {x : O} (p : Assembled U x) : stem ++ U ≠ M0 := by
  intro h
  have r : HasRankRaw M0 x := h ▸ p.block.rank
  have e := hasRankRaw_unique r (missed_block epsilon_jump).rank
  have ge : coreBound ≤ x := by
    rw [e]
    exact reach_coeff base_step.normal epsilon_jump.eps ⟨_,rfl⟩
  exact absurd (p.bound.trans power_lt_core) (not_lt.mpr ge)

/-- The earlier closure (Mixed tapes, chain walks, sums, ω-pointers, backward calls). -/
theorem covered_ne : ∀ (a : Recipe) {P : Pat}, a.replay epsStep = some P → P ≠ M0
  | .mixed Q, P, l => by
    rw [Recipe.replay] at l
    by_cases r : recognized epsStep Q = true
    · rw [if_pos r] at l
      obtain rfl := Option.some.inj l
      intro e
      rw [e,m0_not_recognized] at r
      cases r
    · rw [if_neg r] at l
      cases l
  | .path n ys, P, l => by
    rw [Recipe.replay] at l
    exact missed_absent epsilon_jump l
  | .add u v, P, l => by
    rw [Recipe.replay] at l
    obtain ⟨U,hu,l⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨V,hv,l⟩ := Option.bind_eq_some_iff.mp l
    by_cases c : (stableOK U && isolatedOK (V.drop 2)) = true
    · rw [if_pos c] at l
      obtain rfl := Option.some.inj l
      intro e
      have vU := (Recipe.correct epsilon_jump hu).1
      have vV := (Recipe.correct epsilon_jump hv).1
      rcases inflate_cases vU e with h|⟨_,h⟩
      · exact covered_ne u hu h
      · rw [valid_peel vV] at h
        exact covered_ne v hv h
    · rw [if_neg c] at l
      cases l
  | .times v, P, l => by
    rw [Recipe.replay] at l
    obtain ⟨V,hv,l⟩ := Option.bind_eq_some_iff.mp l
    by_cases c : (stableOK V && isolatedOK (V.drop 2) && decide (0<(V.drop 2).length)) = true
    · rw [if_pos c] at l
      obtain rfl := Option.some.inj l
      exact omega_ne _
    · rw [if_neg c] at l
      cases l
  | .back Q v, P, l => by
    rw [Recipe.replay] at l
    obtain ⟨V,hv,l⟩ := Option.bind_eq_some_iff.mp l
    by_cases c : (OmegaLinedSeeds.patternSyntax Q && decide (Unary Q V)) = true
    · rw [if_pos c] at l
      obtain rfl := Option.some.inj l
      intro e
      have w : Unary Q V := of_decide_eq_true ((Bool.and_eq_true _ _).mp c).2
      rw [e] at w
      exact unary_ne w
    · rw [if_neg c] at l
      cases l

/-- **`transFirst` misses a valid limit tape below the height.** -/
theorem missed_outside : ¬ CompositeInput M0 := by
  suffices h : ∀ P, CompositeInput P → P ≠ M0 from fun c => h _ c rfl
  intro P c
  induction c with
  | old c =>
    obtain ⟨a,w⟩ := c
    exact covered_ne a w
  | pure v q =>
    intro e
    rw [e] at q
    exact m0_not_pure q
  | block p => exact block_ne p
  | add u v s h ihu ihv =>
    intro e
    rcases inflate_cases u.ranked.1 e with h1|⟨_,h2⟩
    · exact ihu h1
    · exact ihv h2
  | times u s h l ih => exact omega_ne _
  | back q v w ih =>
    intro e
    rw [e] at w
    exact unary_ne w

/-- The tape is a target of the full question: valid, ranked, below the chain height. -/
theorem missed_target : ∃ x, Target M0 x := by
  obtain ⟨c,x,r,_,nm⟩ := missed_named epsilon_jump
  exact ⟨x,(missed_block epsilon_jump).root.valid,r,(spectrum epsilon_jump x).mp ⟨_,nm⟩⟩

/-- So the search never succeeds on it, at any fuel. -/
theorem transFirst_missed (fuel : ℕ) : transFirst fuel M0 = none := by
  cases h : transFirst fuel M0 with
  | none => rfl
  | some i =>
    obtain ⟨k,t,_⟩ := Option.bind_eq_some_iff.mp h
    exact absurd (transComposite_domain.mp ⟨fuel,k,t⟩) missed_outside

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inflate_cases
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.block_ne
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.covered_ne
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.missed_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.missed_target
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transFirst_missed
