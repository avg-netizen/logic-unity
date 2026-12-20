import LogicUnity.CrossRepo.ConeWilkenCompareNormal

namespace LogicUnity.CrossRepo.ConeWilkenCompare
open Ordinal Wilken2021 ConeBuchholzNCardinal
open O6Gain2 (E ep plus pow)
open ConeDownUniformLower (psiN_mono)
open ConeDownJointStack (nestN nestN_of_lt nestN_of_ge nestN_bounds)
open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem
  parts_injective parts_ex head_le_sumL sumL_lt_of)
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {N i j k n m : ℕ} {a b d x y : O}

variable {F : Frame}
variable {p q : Letter} {xs ys : List Letter}

/-! Passing from a Wilken parameter hull to the earlier codes.

Below the next cardinal only parameters survive. At higher principal
letters one recovers the unique argument of the operation. Descending
principal sums ensure that adding letters never hides a summand. -/

abbrev Param (F : Frame) (N i : ℕ) (b : O) := C F.Ω N i 0 b

theorem param_parts (h : Param F N i b x) :
    ∃ l : List O, sumL l = x ∧ Desc l ∧ Heads l ∧ ∀ a ∈ l, Param F N i b a := by
  induction h with
  | @lowΩ x e =>
    obtain ⟨l, he, hd, hp⟩ := parts_ex x
    exact ⟨l, he, hd, hp, fun a ha => .lowΩ (((head_le_sumL ha).trans_eq he).trans_lt e)⟩
  | @lowβ x e =>
    obtain ⟨l, he, hd, hp⟩ := parts_ex x
    exact ⟨l, he, hd, hp, fun a ha => .lowβ (((head_le_sumL ha).trans_eq he).trans_lt e)⟩
  | add _ _ u v =>
    obtain ⟨l, el, dl, pl, ul⟩ := u
    obtain ⟨r, er, dr, pr, ur⟩ := v
    refine ⟨merge l r, by rw [merge_sum dl pr, el, er], merge_desc dl dr, ?_, ?_⟩
    · exact fun a ha => (merge_mem ha).elim (pl a) (pr a)
    · exact fun a ha => (merge_mem ha).elim (ul a) (ur a)
  | @high j z ij hj e h _ =>
    refine ⟨[theta F.Ω N j z], by simp [sumL], by simp, ?_, ?_⟩
    · intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨(F.ladder.pos _).trans_le (Omega_le_theta hj F.ladder), theta_principal hj F.ladder⟩
    · intro a ha
      rw [List.mem_singleton.mp ha]
      exact .high ij hj e h
  | self e _ _ => exact (not_lt_of_ge zero_le e).elim

theorem Word.param_letters (w : Word F N n xs) (h : Param F N i b (source xs)) :
    ∀ p ∈ xs, Param F N i b p.src := by
  obtain ⟨l, he, hd, hp, hl⟩ := param_parts h
  have e := parts_injective hd w.1 hp w.heads he
  exact fun p m => hl _ (e.symm ▸ List.mem_map_of_mem m)

theorem separate (e : j < k) (hk : k < N) (t : theta F.Ω N j x < F.Ω (j+1)) :
    theta F.Ω N j x < theta F.Ω N k y :=
  (t.trans_le (F.ladder.strictMono.monotone e)).trans_le (Omega_le_theta hk F.ladder)

theorem theta_unique (hj : j < N) (hk : k < N)
    (u : theta F.Ω N j x < F.Ω (j+1)) (v : theta F.Ω N k y < F.Ω (k+1))
    (h : theta F.Ω N j x = theta F.Ω N k y) : j = k ∧ x = y := by
  rcases lt_trichotomy j k with e|rfl|e
  · exact ((separate e hk u).ne h).elim
  · exact ⟨rfl, theta_injective hj u v h⟩
  · exact ((separate e hj v).ne h.symm).elim

theorem param_invert (ij : i ≤ j) (hj : j < N) (hb : b ≤ F.Ω (i+1))
    (t : theta F.Ω N j x < F.Ω (j+1)) (h : Param F N i b (theta F.Ω N j x)) :
    theta F.Ω N j x < b ∨ (i < j ∧ Param F N i b x) := by
  rcases h.principal_cases (theta_principal hj F.ladder) with u|u|⟨k, y, ik, hk, _, v, u⟩|⟨_, u, _⟩
  · exact (u.not_ge ((F.ladder.strictMono.monotone ij).trans (Omega_le_theta hj F.ladder))).elim
  · exact Or.inl u
  · have q := theta_lt_of_Tp F.ladder hk (Wilken2021.lift F.ladder ik.le hk hb v)
    obtain ⟨rfl, rfl⟩ := theta_unique hj hk t q u
    exact Or.inr ⟨ik, v⟩
  · exact (not_lt_of_ge zero_le u).elim

theorem Word.small (w : Word F N n xs) (hb : b ≤ F.Ω (i+1)) (hd : 0 < d)
    (compare : ∀ p, LetterOK F N n p → p.src < b → p.dst < psiN N i d)
    (h : Param F N i b (source xs)) : peak i xs < d := by
  induction n generalizing xs with
  | zero => exact peak_lt hd fun p hp => False.elim (w.2 p hp)
  | succ n ih =>
    apply peak_lt hd
    intro p hp
    have u := w.param_letters h p hp
    have c := compare p (w.2 p hp)
    obtain ⟨j, ys, hj, hy, _, rfl⟩ := (w.2 p hp).unfold
    rcases lt_trichotomy i j with ij|e|ji
    · rw [prior_higher ij]
      have z := param_invert ij.le hj hb (hy.collapses hj) u
      have l := hb.trans (Omega_succ_le_theta_high F.ladder ij hj (source ys))
      exact ih hy (fun q hq => compare q (hq.mono (Nat.le_succ _)))
        (z.resolve_left (not_lt_of_ge l)).2
    · subst j
      rw [prior_same]
      have z := param_invert le_rfl hj hb (hy.collapses hj) u
      have dlt := c (z.resolve_right (fun t => lt_irrefl _ t.1))
      exact lt_of_not_ge (fun ge => dlt.not_ge (psiN_mono _ _ ge))
    · rw [prior_lower ji]
      exact hd

theorem Word.obstruction (w : Word F N n xs) (hb : F.Ω i ≤ b)
    (h : ¬ Param F N i b (source xs)) (hd : peak i xs < d) :
    ∃ p, LetterOK F N n p ∧ b ≤ p.src ∧ p.dst < psiN N i d := by
  induction n generalizing xs with
  | zero =>
    exact (h (from_letters (Hull.zero_mem F.ladder) (fun _ _ => Hull.add)
      fun p hp => False.elim (w.2 p hp))).elim
  | succ n ih =>
    have z : ∃ p ∈ xs, ¬ Param F N i b p.src := by
      by_contra! e
      exact h (from_letters (Hull.zero_mem F.ladder) (fun _ _ => Hull.add) e)
    obtain ⟨p, hp, np⟩ := z
    have small := (prior_le_peak i hp).trans_lt hd
    have ok := w.2 p hp
    obtain ⟨j, ys, hj, hy, bnd, rfl⟩ := (w.2 p hp).unfold
    rcases lt_trichotomy i j with ij|e|ji
    · rw [prior_higher ij] at small
      obtain ⟨q, hq, l, u⟩ := ih hy (fun m => np (.high ij hj bnd m)) small
      exact ⟨q, hq.mono (Nat.le_succ _), l, u⟩
    · subst j
      rw [prior_same] at small
      exact ⟨_, ok, le_of_not_gt fun m => np (.lowβ m), hy.strict small⟩
    · exact (np (.lowβ (((hy.collapses hj).trans_le (F.ladder.strictMono.monotone ji)).trans_le hb))).elim

end LogicUnity.CrossRepo.ConeWilkenCompare

#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.param_invert
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.Word.small
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.Word.obstruction

