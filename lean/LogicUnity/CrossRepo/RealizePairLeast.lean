import LogicUnity.CrossRepo.RealizePairSpacing

/-!
# The pointwise least comparison and least compatible maps

The orbit starts 0, 1, 2, 4, 6, 8 for the first two equations.
Additional application equations can force larger distances.
-/

namespace LogicUnity.CrossRepo.RealizePair

variable {p j k r : ℕ → ℕ}

theorem displacement {f : ℕ → ℕ} (m : StrictMono f) {a b : ℕ} (l : a ≤ b) :
    f a - a ≤ f b - b := by
  have x := stretch m l
  have y : a ≤ f a := m.le_apply
  have z := m.monotone l
  omega

namespace Plan
variable (h : Plan p j k r)
include h

theorem first_le : first p ≤ j := by
  intro i
  have l : offset p i ≤ j i - i := Finset.sup_le fun n a => by
    have g := displacement h.strictJ (Finset.mem_filter.mp a).2
    rw [h.next] at g
    exact g
  have b : i ≤ j i := h.strictJ.le_apply
  exact (Nat.le_sub_iff_add_le' b).mp l

theorem second_le : second p ≤ k := by
  intro i
  rcases lt_or_ge i (p 1) with z|z
  · rw [second,if_pos z,h.fixK _ z]
  have l : offset p i ≤ k i - i := Finset.sup_le fun n a => by
    cases n with
    | zero =>
      have v := displacement h.strictK z
      rw [h.k_succ 0] at v
      exact (h.spacing.growth (show 0 ≤ 1 by decide)).trans v
    | succ n =>
      have g := displacement h.strictK (Finset.mem_filter.mp a).2
      rw [h.k_succ n] at g
      exact g
  have b : i ≤ k i := h.strictK.le_apply
  rw [second,if_neg z.not_gt,first]
  exact (Nat.le_sub_iff_add_le' b).mp l

theorem third_le : third p ≤ r := by
  intro i
  rcases lt_or_ge i (p 0) with z|z
  · rw [third,if_pos z,h.fixR _ z]
  have w := displacement h.strictR z
  rw [h.r_zero] at w
  have l : offset p i ≤ r i - i := Finset.sup_le fun n a => by
    rcases n with _|_|n
    · exact (Nat.sub_le_sub_right (h.mono.monotone (show 1 ≤ 2 by decide)) _).trans w
    · exact (Nat.sub_le_sub_left (h.mono.monotone (show 0 ≤ 1 by decide)) _).trans w
    have g := displacement h.strictR (Finset.mem_filter.mp a).2
    rw [h.r_succ n] at g
    exact g
  have b : i ≤ r i := h.strictR.le_apply
  rw [third,if_neg z.not_gt]
  exact (Nat.le_sub_iff_add_le' b).mp (max_le w l)

theorem least : IsLeast {v : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) | Plan p v.1 v.2.1 v.2.2}
    (first p,second p,third p) :=
  ⟨h.spacing.canonical,fun _ a => ⟨a.first_le,a.second_le,a.third_le⟩⟩

end Plan

def thin : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => 2*n+2

theorem thin_spacing : Spacing thin := by
  refine ⟨strictMono_nat_of_lt_succ ?_,monotone_nat_of_le_succ ?_,by decide⟩
  · rintro (_|_|n) <;> simp [thin]
  · rintro (_|_|n) <;> simp [delta,thin]
    omega

theorem Spacing.thin_le (h : Spacing p) : thin ≤ p := by
  rintro (_|_|n)
  · exact Nat.zero_le _
  · exact h.mono.le_apply
  have d : 2 ≤ p 2 - p 0 := by
    have a := h.mono (show 0 < 1 by decide)
    have b := h.mono (show 1 < 2 by decide)
    omega
  rw [thin]
  induction n with
  | zero => simp;omega
  | succ n ih =>
    have g : 2 ≤ p (n+2+1) - p (n+2) :=
      (d.trans h.room).trans (h.growth (show 2 ≤ n+2 by omega))
    rw [show n.succ + 2 = n+2+1 by omega]
    have ge := h.mono.monotone (show n+2 ≤ n+2+1 by omega)
    calc
      _ = 2*n + 2 + 2 := by omega
      _ ≤ p (n+2) + 2 := Nat.add_le_add_right ih 2
      _ ≤ _ := (Nat.le_sub_iff_add_le' ge).mp g

theorem thin_least : IsLeast {q | ∃ j k r, Plan q j k r} thin :=
  ⟨(spacing_iff _).mpr thin_spacing,fun _ a => ((spacing_iff _).mp a).thin_le⟩

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.Plan.least
#print axioms LogicUnity.CrossRepo.RealizePair.thin_spacing
#print axioms LogicUnity.CrossRepo.RealizePair.thin_least
