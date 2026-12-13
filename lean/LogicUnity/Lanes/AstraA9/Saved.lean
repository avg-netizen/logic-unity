import LogicUnity.Lanes.AstraA9.Fusion

/-! All Six patterns under the floor are ranked. A failure away
from the initial limit must retain the second bare prefix. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}
open RawStablePrefixAccess
open AstraA8 (Six Nice)

theorem saved_two (a : Under Floor.F P) : P=Floor.F ∨ Ranked P ∨ Floor.bare 2 <+: P := by
  have base : Floor.F.dropLast <+: Floor.bare 2 := ⟨AstraA.Named.pair 5,rfl⟩
  have take {X} (g : G X) (p : X <+: Floor.bare 2) := ranked_pre g p Examples.ranked_two
  induction a with
  | self => exact .inl rfl
  | @pre Y Z u sub b ih =>
    have g := (under_floor _ u).pre sub b
    rcases ih with rfl|r|p
    · by_cases l : Floor.F.length≤Z.length
      · exact .inl (sub.eq_of_length_le l)
      have z := List.prefix_of_prefix_length_le sub (List.dropLast_prefix _)
        (by rw [List.length_dropLast];omega)
      exact .inr (.inl (take g (z.trans base)))
    · exact .inr (.inl (ranked_pre g sub r))
    rcases le_total Z.length (Floor.bare 2).length with le|le
    · exact .inr (.inl (take g (List.prefix_of_prefix_length_le sub p le)))
    exact .inr (.inr (List.prefix_of_prefix_length_le p sub le))
  | @step Y Z u step ih =>
    have g := under_floor _ u
    have pay (r : Ranked Y) := (under_ranked g.valid g.stable r Z (.step .self step)).2.2
    rcases ih with rfl|r|p
    · obtain ⟨m,e⟩ := step
      erw [rawStep,show Raw.case Floor.F=.limit by decide,AstraA7.Floor.spread] at e
      obtain rfl := Option.some.inj e
      have up (k : ℕ) (l : 2≤k) : Floor.bare 2 <+: Floor.bare k := by
        induction l with
        | refl => exact List.prefix_rfl
        | step _ ih =>
          apply ih.trans
          unfold Floor.bare
          rw [AstraA.Named.pairs,←List.append_assoc]
          exact List.prefix_append ..
      exact .inr (.inr (up _ (by rw [pow_succ]; have := Nat.two_pow_pos m;omega)))
    · exact .inr (.inl (pay r))
    by_cases l : Y.length≤(Floor.bare 2).length
    · exact .inr (.inl (pay (take g (p.eq_of_length_le l ▸ List.prefix_rfl))))
    have q := List.prefix_of_prefix_length_le p (List.dropLast_prefix _)
      (by rw [List.length_dropLast];omega)
    exact .inr (.inr (q.trans (stable_step_prefix g.valid g.stable step)))

theorem floor_six_ranked (a : Under Floor.F P) (s : Six P) : Ranked P := by
  have no : w4 2 3 4 ∉ P := by
    intro m
    have bad := s.2.1 _ m (show 3≤4 by decide)
    simp [Nice,w4,AstraA8.hd] at bad
  rcases saved_two a with e|r|p
  · exact (no (by rw [e];decide)).elim
  · exact r
  exact (no (p.subset (by decide))).elim

theorem saved_child (a : Under Floor.F (P++[r])) (c : Raw.case (P++[r])=.M)
    (m : M (P++[r])=some Q) (short : ¬ Floor.bare 2 <+: P) : Ranked Q := by
  apply (ranked_iff_child (under_floor _ a).valid c m).mp
  rcases saved_two a with e|v|p
  · rw [e,show Raw.case Floor.F=.limit by decide] at c
    contradiction
  · exact v
  by_cases l : (P++[r]).length≤(Floor.bare 2).length
  · rw [←p.eq_of_length_le l];exact Examples.ranked_two
  exact (short (List.prefix_of_prefix_length_le p (List.prefix_append ..)
    (by simp only [List.length_append,List.length_singleton] at l;omega))).elim

#print axioms saved_two
#print axioms floor_six_ranked
#print axioms saved_child
end LogicUnity.Lanes.AstraA9
