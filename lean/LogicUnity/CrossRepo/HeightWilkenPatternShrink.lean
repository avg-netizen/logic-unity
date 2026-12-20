import LogicUnity.CrossRepo.HeightWilkenPatternSmaller

namespace LogicUnity.CrossRepo.HeightWilkenPattern

open Ordinal Wilken2021 ConeWilkenCompare
open DotBuchholzWilken (Principal sumL_lt_of head_le_sumL)
open scoped Ordinal

variable {F : Frame} {N i j k n m : ℕ} {x y b : O}
variable {t s r a z : Trace} {xs ys : List Letter}
open OriginalProblems.Patterns
open RnSigmaBackAndForth (FinIso)
variable {R : Rows} {A B : ℕ → O} {u v c d e : O}

variable (hR : presents (· ≤ 2) false R)

/-!
# Shrinking a pattern to any smaller prepared Wilken word

With the same first letter, reuse its entire realization and shorten
the tail. Otherwise realize every requested letter below the first
marker. At rank zero all words are prepared automatically.
-/

include hR

theorem shorter (F : Frame) (N m : ℕ) : Shorter R F N m := by
  induction m with
  | zero => exact fun {_ _ _ _ _ _} h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    intro A i t s u y ht o vt vs pl lt rdy
    cases pl with
    | nil h => exact (not_lt_of_ge zero_le lt).elim
    | @cons _ _ k a r _ c e d _ ki uc p arg ed row rest =>
      have cy := (arg.le.trans_lt ed).trans_le rest.le
      have wa : width a < m := by rw [width] at ht; omega
      have wr : width r < m := by rw [width] at ht; omega
      cases s with
      | nil => exact ⟨u, uc.trans cy, .nil le_rfl⟩
      | cons j b z =>
        rcases head_cases vs vt lt with l|⟨rfl, rfl, l⟩
        · obtain ⟨hk, va, _⟩ := vt.parts
          have need : ∀ j' x, Outer j' x (.cons j b z) →
              j' ≤ i ∧ Cof R A j' x c := by
            intro j' x g
            have h := (g.le_head vs).trans_lt l
            have v := g.visible.good vs
            have jk := head_rank_le v.parts.1 hk va h
            refine ⟨jk.trans ki, ?_⟩
            rcases jk.eq_or_lt with q|jk
            · subst j'
              exact smaller_letter hR ih (o.lower ki) wa va p arg ed row v
                (rdy.inner ki g.visible) h
            · exact rdy.lift_lower hR o jk ki p g
          obtain ⟨w, wc, q⟩ := play_of_cofinal need uc
          exact ⟨w, wc.trans cy, q⟩
        · obtain ⟨w, wy, q⟩ := ih wr o vt.parts.2.2.2.1 vs.parts.2.2.2.1 rest l rdy.rest
          exact ⟨w, wy, .cons ki uc p arg ed row q⟩

theorem shrink (o : Ordered A i) (vt : Good F N t) (vs : Good F N s)
    (pl : Play R A i t u y) (lt : value F N s < value F N t) (rdy : Ready R A i s) :
    ∃ z < y, Play R A i s u z :=
  shorter hR F N (width t + 1) (Nat.lt_succ_self _) o vt vs pl lt rdy

theorem shrink_zero (hN : 0 < N) (vt : Good F N t) (low : value F N t < F.Ω 1)
    (pl : Play R A 0 t u y) (l : x < value F N t) :
    ∃ s z, Good F N s ∧ value F N s = x ∧ z < y ∧ Play R A 0 s u z := by
  have h := (T_iff_lt_thetaSup F.ladder hN low).mp vt.in_T
  obtain ⟨s, vs, rfl⟩ := below_threshold F hN (l.trans h)
  obtain ⟨z, zy, q⟩ := shrink hR (fun _ h => (Nat.not_lt_zero _ h).elim) vt vs pl l (Ready.zero R A s)
  exact ⟨s, z, vs, rfl, zy, q⟩

theorem value_le_end (hN : 0 < N) (vt : Good F N t) (low : value F N t < F.Ω 1)
    (pl : Play R A 0 t u y) : value F N t ≤ y := by
  induction x : value F N t using WellFoundedLT.induction generalizing t y with
  | ind b ih =>
    apply le_of_forall_lt
    intro a ab
    have l := ab.trans_eq x.symm
    obtain ⟨s, z, vs, rfl, zy, q⟩ := shrink_zero hR hN vt low pl l
    exact (ih _ ab vs (l.trans low) q rfl).trans_lt zy

end LogicUnity.CrossRepo.HeightWilkenPattern

#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.shorter
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.shrink
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.shrink_zero
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.value_le_end

