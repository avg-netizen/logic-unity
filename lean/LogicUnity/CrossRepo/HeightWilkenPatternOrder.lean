import LogicUnity.CrossRepo.HeightWilkenPatternOccurrences

namespace LogicUnity.CrossRepo.HeightWilkenPattern

open Ordinal Wilken2021 ConeWilkenCompare
open DotBuchholzWilken (Principal sumL_lt_of head_le_sumL)
open scoped Ordinal

variable {F : Frame} {N i j k n m : ℕ} {x y b : O}
variable {t s r a z : Trace} {xs ys : List Letter}

/-! The comparison of two letters with the same rank. The increasing
argument case bounds every visible occurrence. In the decreasing case
one visible letter of the larger term dominates the smaller term. -/

theorem Good.param_split (v : Good F N (.cons j a r))
    (h : Param F N i b (value F N (.cons j a r))) :
    Param F N i b (headV F N j a) ∧ Param F N i b (value F N r) := by
  obtain ⟨_, w⟩ := v.word
  have q := w.param_letters h
  exact ⟨q _ List.mem_cons_self,
    from_letters (Hull.zero_mem F.ladder) (fun _ _ => Hull.add)
      (fun p hp => q p (List.mem_cons_of_mem _ hp))⟩

theorem Visible.lt (g : Visible i s t) (v : Good F N t) (hb : b ≤ F.Ω (i+1))
    (h : Param F N i b (value F N t)) : headV F N i s < b := by
  induction g with
  | here =>
    have u := v.parts
    exact (param_invert le_rfl u.1 hb (u.2.1.upper u.1)
      (v.param_split h).1).resolve_right fun p => lt_irrefl _ p.1
  | rest _ ih => exact ih v.parts.2.2.2.1 (v.param_split h).2
  | @inside j a r ij _ ih =>
    have u := v.parts
    have q := param_invert ij.le u.1 hb (u.2.1.upper u.1) (v.param_split h).1
    have l := hb.trans (Omega_succ_le_theta_high F.ladder ij u.1 (value F N a))
    exact ih u.2.1 (q.resolve_left l.not_gt).2

theorem Good.param (v : Good F N t) (hb : F.Ω i ≤ b)
    (h : ∀ s, Visible i s t → headV F N i s < b) :
    Param F N i b (value F N t) := by
  induction t with
  | nil => exact Hull.zero_mem F.ladder
  | cons j a r iha ihr =>
    obtain ⟨hj, va, q, vr, _⟩ := v.parts
    refine Hull.add ?_ (ihr vr fun s g => h s (.rest g))
    rcases lt_trichotomy i j with ij|rfl|ji
    · exact Hull.high ij hj q (iha va fun s g => h s (.inside ij g))
    · exact Hull.lowβ (h a .here)
    · exact Hull.lowβ (((va.upper hj).trans_le (F.ladder.strictMono.monotone ji)).trans_le hb)

theorem visible_lt_of_lt (hi : i < N) (v : Good F N s) (w : Good F N t)
    (l : value F N s < value F N t) (e : headV F N i s < headV F N i t)
    (g : Visible i a s) : headV F N i a < headV F N i t := by
  have u := v.upper hi
  have q := w.upper hi
  exact g.lt v q.le (mem_param_hull hi F.ladder le_rfl q.le (theta_spec hi q).2.1
    ((theta_lt_theta_iff hi l u q).mp e))

theorem visible_ge_of_gt (hi : i < N) (v : Good F N s) (w : Good F N t)
    (l : value F N t < value F N s) (e : headV F N i s < headV F N i t) :
    ∃ a, Visible i a t ∧ headV F N i s ≤ headV F N i a := by
  by_contra! h
  have p := w.param (Omega_le_theta hi F.ladder) h
  exact lt_asymm e (theta_lt_theta hi l (v.upper hi) (p.mono zero_le le_rfl) (w.upper hi))

theorem head_rank_le (vi : i < N) (vj : j < N) (v : Good F N t)
    (l : headV F N i s < headV F N j t) : i ≤ j :=
  le_of_not_gt (fun ji => lt_asymm l (separate ji vi (v.upper vj)))

end LogicUnity.CrossRepo.HeightWilkenPattern

#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.Visible.lt
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.Good.param
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.visible_lt_of_lt
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.visible_ge_of_gt

