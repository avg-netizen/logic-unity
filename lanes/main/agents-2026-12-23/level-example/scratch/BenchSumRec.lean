import LogicUnity.CrossRepo.RoadCrossRootMainBenchSum

/-!
# Order and addition of one measure do not recover the shifts

`raiseP` sends the point with exponent δ to the point with exponent ω·δ (`MainMeasSum.raise`). It keeps the order, sums, 1, the
closed points and every seed; it also reflects them (`raiseP_facts`). So it carries copies to copies, but it is not a shift.

`sums_not_recover`: between index orders w, w' with an increasing map w → w', `Recover` fails. If there is no increasing map there is
no shift either, and nothing is said about maps that carry copies.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat

set_option autoImplicit false

universe u

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I J : Type} [LinearOrder I] [LinearOrder J]

/-- The map of `raise_map`. -/
noncomputable def raiseP : (plus r h).Iter I → (plus r h).Iter I := tmap r h raise

theorem raiseP_strict : StrictMono (raiseP r h : (plus r h).Iter I → _) := tmap_strict r h raise_nlt

/-- The points with a name without exponent do not move. -/
theorem raiseP_fix {L : MainMeasSum.Tm I} (hL : ∀ t ∈ L, t.2 = []) : raiseP r h (pt r h L) = pt r h L := by
  rw [raiseP, tmap_pt r h raise_nlt]
  have : L.map MainMeasSum.raise = L := by
    conv_rhs => rw [← List.map_id L]
    refine List.map_congr_left fun t ht => ?_
    have e := hL t ht
    obtain ⟨o, l⟩ := t
    obtain rfl : l = [] := e
    rfl
  rw [this]

/-- **The map keeps and reflects every fact.** -/
theorem raiseP_facts {n : ℕ} (x : Fin n → (plus r h).Iter I) (f : Ft n) : holds r h (raiseP r h ∘ x) f ↔ holds r h x f := by
  have inj := (raiseP_strict r h (I := I)).injective
  rcases f with ⟨a, b⟩ | ⟨a, b, c⟩ | a | a
  · exact (raiseP_strict r h).lt_iff_lt
  · show iadd r h (raiseP r h (x a)) (raiseP r h (x b)) = raiseP r h (x c) ↔ _
    rw [raiseP, ← tmap_add r h raise_nlt]
    exact inj.eq_iff
  · constructor
    · intro c
      show Closed r h (x a)
      rcases closed_cases r h c with e | ⟨o, e⟩
      · have : x a = pt r h [] := inj (e.trans (raiseP_fix r h (by simp)).symm)
        rw [this]; exact closed_zero r h
      · have : x a = pt r h [(o, [])] := inj (e.trans (raiseP_fix r h (by simp)).symm)
        rw [this]; exact closed_base r h o
    · intro c
      show Closed r h (raiseP r h (x a))
      have c : Closed r h (x a) := c
      rcases closed_cases r h c with e | ⟨o, e⟩ <;> rw [e, raiseP_fix r h (by simp), ← e] <;> exact c
  · show raiseP r h (x a) = _ ↔ x a = _
    exact ⟨fun e => inj (e.trans (raiseP_fix r h (by simp)).symm), fun e => by rw [e, raiseP_fix r h (by simp)]⟩

theorem raiseP_moves : raiseP r h (pt r h [((none, [0]) : MainMeasCalc.Nm I)]) ≠ pt r h [(none, [0])] := by
  intro e
  rw [raiseP, tmap_pt r h raise_nlt] at e
  have e : nrm ([((none, [0]) : MainMeasCalc.Nm I)].map MainMeasSum.raise) = nrm [(none, [0])] := (pt_eq_iff r h _ _).mp e
  have e : [((none, MainMeasCalc.norm [1]) : MainMeasCalc.Nm I)] = [(none, MainMeasCalc.norm [0])] := e
  have e : MainMeasCalc.norm [1] = MainMeasCalc.norm [0] := congrArg Prod.snd (List.singleton_injective e)
  exact absurd e (by decide)

/-- **`Recover` fails for the patterns with order and sums**, wherever there is a shift at all. -/
theorem sums_not_recover (w w' : Idx) (σ : w.I → w'.I) (hσ : StrictMono σ) : ¬ (sums r h).Recover w w' := by
  intro H
  let g : (plus r h).Iter w.I → (plus r h).Iter w'.I := fun p => (plus r h).ext hσ (raiseP r h p)
  have car : (sums r h).Carries w w' g := fun D x hx => copy_same r h (same_ext r h hσ _)
    (fun f hf => (raiseP_facts r h x f.1).trans (hx f hf))
  obtain ⟨τ, hτ, e⟩ := (H g).mp car
  have st : τ = σ := by
    funext i
    have := congrFun e ((plus r h).seed i)
    have fx : raiseP r h ((plus r h).seed i) = (plus r h).seed i := by rw [← pt_seed]; exact raiseP_fix r h (by simp)
    simp only [g, fx, (plus r h).ext_seed] at this
    exact ((plus r h).seed_strict.injective this).symm
  subst st
  exact raiseP_moves r h ((plus r h).ext_strict hσ |>.injective (congrFun e (pt r h [(none, [0])])))

/-- In particular from every index order to itself. -/
theorem sums_not_recover_self (w : Idx) : ¬ (sums r h).Recover w w := sums_not_recover r h w w id strictMono_id

end

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.raiseP_facts
#print axioms LogicUnity.CrossRepo.MainBench.sums_not_recover
#print axioms LogicUnity.CrossRepo.MainBench.sums_not_recover_self
