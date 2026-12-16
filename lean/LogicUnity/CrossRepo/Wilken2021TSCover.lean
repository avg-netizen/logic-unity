import LogicUnity.CrossRepo.Wilken2021TSExt

open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
local notation "O" => TSOrd
local notation "S" => List TSOrd

/-- The local localization implication needed for increasing edges. -/
def MuEdgeLoc (a : O) := ∀ x y, a < x → IsEps x → x < y → IsAddPrincipal y →
  y < infOp a → y ≤ muBase a x → x ∈ locList a y

private theorem start {a b : O} (h : IsE1 a) (p : IsAddPrincipal b) (l : a < b)
    (u : b < infOp a) : [a, b].Sublist (locList a b) := by
  have A := isTheta0_of_lt_oneInf (baseLadder h) p.1 (by rw [baseΩ_zero]; exact l.le) u
  have k : 0 < locLen (baseΩ a) b := by
    by_contra! e
    have F := loc_locLen (baseLadder h) A
    rw [Nat.eq_zero_of_le_zero e, loc_zero, baseΩ_zero] at F
    exact l.ne F
  have H := locList_step h A k
  rw [loc_zero, baseΩ_zero] at H
  have Z : locList a a = [a] := by
    have E : locLen (baseΩ a) a = 0 := locLen_Omega0 (Ω := baseΩ a)
    simp [locList, E, List.range_succ, loc_zero, baseΩ_zero]
  rwa [Z] at H

private theorem extend {a x b : O} {s : S} (h : IsE1 a) (E : MuEdgeLoc a)
    (p : IsAddPrincipal b) (u : b < infOp a) (r : RefEnd a s x)
    (l : x < b) (c : b ≤ muBase a x) (q : (a :: s).Sublist (locList a x)) :
    (a :: (s ++ [b])).Sublist (locList a b) := by
  have D : a < x ∧ IsEps x := by
    clear q c l
    induction r with
    | first d e _ => exact ⟨d, e⟩
    | step _ d e _ _ ih => exact ⟨ih.1.trans d, e⟩
  have A := isTheta0_of_lt_oneInf (baseLadder h) p.1
    (by rw [baseΩ_zero]; exact (D.1.trans l).le) u
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp (E x b D.1 D.2 l p u c)
  have k := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have ne : i ≠ locLen (baseΩ a) b := by
    intro F
    rw [F, loc_locLen (baseLadder h) A] at eq
    exact l.ne eq.symm
  have H := locList_step h A (k.lt_of_ne ne)
  rw [eq] at H
  exact (q.append (List.Sublist.refl [b])).trans H

private theorem ref_loc {a x : O} {s : S} (h : IsE1 a) (E : MuEdgeLoc a)
    (r : RefEnd a s x) : (a :: s).Sublist (locList a x) := by
  induction r with
  | first d e u => exact start h ⟨principal_of_eps e, (zero_lt_one.trans (one_lt_of_eps e)).ne'⟩ d u
  | step r d e u c ih =>
    exact extend h E ⟨principal_of_eps e, (zero_lt_one.trans (one_lt_of_eps e)).ne'⟩ u r d c ih

private theorem tail_loc {a b : O} {s : S} (h : IsE1 a) (E : MuEdgeLoc a)
    (q : Tracking a s) (f : s.getLast? = some b) (w : (a :: s).Pairwise (· < ·)) :
    (a :: s).Sublist (locList a b) := by
  cases q with
  | single p _ u =>
    simp at f
    subst b
    exact start h p (List.pairwise_cons.mp w |>.1 _ (by simp)) u
  | @more s x y r p _ u c =>
    simp at f
    subst b
    have m : x ∈ s := by cases r <;> simp
    have l := (List.pairwise_append.mp (List.pairwise_cons.mp w).2).2.2 x m y (by simp)
    exact extend h E p u r l c (ref_loc h E r)

/-- The last step cannot descend or repeat. This direction needs no μ laws. -/
theorem IsMuCover.increasing_of_subseq {t a b : O} {s : S} (q : IsMuCover t a b s)
    (h : s.Sublist (locList a b)) : s.Pairwise (· < ·) := by
  obtain ⟨_, e, _, _, p, l, u, _⟩ := q
  have L := baseLadder (τ := a) (.inr e)
  have A := isTheta0_of_lt_oneInf L p.1 (by rw [baseΩ_zero]; exact l) u
  apply List.Pairwise.sublist h
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_range.imp_of_mem fun _ hj lt =>
    loc_strictMono L A lt (Nat.le_of_lt_succ (List.mem_range.mp hj))

theorem isMuCover_subseq_loc_iff {t a b : O} {s : S} (q : IsMuCover t a b s)
    (E : MuEdgeLoc a) : s.Sublist (locList a b) ↔ s.Pairwise (· < ·) := by
  refine ⟨q.increasing_of_subseq, fun w => ?_⟩
  obtain ⟨_, e, _, _, _, _, _, h⟩ := q
  rcases h with ⟨rfl, rfl⟩ | ⟨c, r, rfl, f, k, _⟩
  · have Z : locLen (baseΩ a) a = 0 := locLen_Omega0 (Ω := baseΩ a)
    simp [locList, Z, List.range_succ, loc_zero, baseΩ_zero]
  · rw [IsTS, max_eq_left (one_lt_of_eps e).le] at k
    exact tail_loc (.inr e) E k f w

/-- A two-edge obstruction schema for the literal Def. 3.25. -/
theorem muCover_repeat_obstruction {t a x : O} (ht : IsE1 t) (e : IsEps a)
    (d : t < a) (u : a < infOp t) (f : IsEps x) (l : a < x) (v : x < infOp a)
    (c : x ≤ muBase t a) (k : a ≤ muBase a x) :
    IsMuCover t a a [a, x, a] ∧ ¬ [a, x, a].Sublist (locList a a) := by
  have g := one_lt_of_eps e
  have p : IsAddPrincipal a := ⟨principal_of_eps e, (zero_lt_one.trans g).ne'⟩
  have q : IsMuCover t a a [a, x, a] := by
    refine ⟨ht, e, d, u, p, le_rfl, l.trans v, .inr ⟨x, [a], rfl, rfl, ?_, l, c⟩⟩
    rw [IsTS, max_eq_left g.le]
    exact Tracking.more (.first l f v) p g (l.trans v) k
  exact ⟨q, fun h => lt_irrefl a ((List.pairwise_cons.mp (q.increasing_of_subseq h)).1 a (by simp))⟩

#print axioms IsMuCover.increasing_of_subseq
#print axioms isMuCover_subseq_loc_iff
#print axioms muCover_repeat_obstruction
end LogicUnity.CrossRepo.Wilken2021
