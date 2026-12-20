import LogicUnity.CrossRepo.HeightWilkenTraceShiftOrder

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal
open ConeBuchholzNCardinal hiding O
open O6Gain2 (E ep plus pow)
open ConeDownUniformLower (psiN_mono)
open DotBuchholzWilken (Principal)
open ConeDownJointStack (nestN nestN_of_lt nestN_bounds nestN_lt_of_hull
  genHull_natMul_baseN genHull_nestN bound_cap)
open ConeWilkenCompare (Seen)

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

theorem ceiling_mono (i : ℕ) (jk : j ≤ k) (h : k ≤ N) :
    ceiling N i j ≤ ceiling N i k := by
  rcases jk.eq_or_lt with rfl|l
  · exact le_rfl
  · have p := nestN_bounds (Nat.lt_succ_of_le (l.le.trans h)) (baseN (N+1) * (i : O))
    exact ((p.2.1.trans_le (baseN_mono l)).trans (nestN_bounds (Nat.lt_succ_of_le h) _).1).le

variable (L : Scale N i)

theorem weigh_bound (v : Legal N l t) (h : l ≤ N) :
    weigh L t < ceiling N (i+1) (l-i) := by
  induction m : width t using Nat.strong_induction_on generalizing l t with
  | h n ih =>
    have hp := ceiling_E ((Nat.sub_le l i).trans h) (i+1)
    cases t with
    | nil =>
      rw [weigh_nil]
      exact ep hp
    | cons j p r =>
      rw [weigh_cons]
      rw [width] at m
      obtain ⟨jl, jN, vp, vr⟩ := v.parts
      refine plus hp ?_ (ih (width r) (by omega) vr h rfl)
      rcases lt_or_ge j i with ji|ij
      · rw [shifted_low L ji]
        exact ((L.bound ji vp).trans (ceiling_step ..)).trans_le
          (ceiling_mono _ (Nat.zero_le _) (by omega))
      have bound (a : Trace) (va : Legal N (j+1) a) (w : width a ≤ width p) :
          argument L j a < ceiling N (i+1) (j-i+1) := by
        have pe := ceiling_E (N := N) (k := j-i+1) (by omega) (i+1)
        refine plus pe (ceiling_step ..) (powers_lt pe ?_)
        intro s g
        have e := (component g).budget
        rw [show j-i+1 = j+1-i by omega]
        exact ih (width s) (by omega) ((component g).legal va) jN rfl
      apply lt_of_lt_of_le _ (ceiling_mono _ (show j-i ≤ l-i by omega) (by omega))
      rw [ceiling_eq (show j-i ≤ N by omega)]
      exact shifted_lt L ij vp (fun _ g => bound _ (g.legal vp).2 g.short.le) (bound _ vp le_rfl)

noncomputable def Scale.push (hi : i < N) : Scale N (i+1) where
  read := shifted L
  bound := by
    intro j t hj vt
    have b := weigh_bound L (vt.single (hj.trans_le hi)) (hj.le.trans hi)
    rw [single, weigh_cons, weigh_nil, add_zero, Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ hj)] at b
    exact b
  principal := fun _ v => shifted_principal L v
  align := fun _ _ p q => shift_compare L p q

noncomputable def scale (N i : ℕ) (h : i ≤ N) : Scale N i := by
  induction i with
  | zero => exact Scale.empty N
  | succ i ih => exact (ih (Nat.le_of_succ_le h)).push h

noncomputable def measured (N : ℕ) (s : Trace) : O := weigh (scale N N le_rfl) s

noncomputable def bound (N : ℕ) : O := ceiling N (N+1) 0

theorem bound_lt (N : ℕ) : bound N < Wilken2021.oneInf Wilken2021.stdΩ := ceiling_small ..

theorem measured_lt (v : Legal N i t) (hi : i ≤ N) : measured N t < bound N := by
  have b := weigh_bound (scale N N le_rfl) v hi
  rw [Nat.sub_eq_zero_of_le hi] at b
  exact b

theorem measured_align (p : Legal N i s) (q : Legal N j t) :
    Align (mass N s) (mass N t) (measured N s) (measured N t) :=
  weigh_compare _ p q

theorem mass_le_of_measured (p : Legal N i s) (q : Legal N j t)
    (h : measured N s ≤ measured N t) : mass N s ≤ mass N t :=
  le_of_not_gt fun g => h.not_gt ((measured_align p q).gt g)

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.weigh_bound
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Scale.push
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.bound_lt
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.measured_lt
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.measured_align
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.mass_le_of_measured

