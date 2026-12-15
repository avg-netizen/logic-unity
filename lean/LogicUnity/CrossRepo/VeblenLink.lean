import LogicUnity.CrossRepo.FiniteArityVeblenSurj
import LogicUnity.Lanes.AstraA6.FiniteArityComparison

/-! # The copy-head stems `B d` in finitary Veblen form (step 1 of the S lower bound)

`OpusA4.General` calibrates the copy-head stems against the transformers `Sd d`
(`Good (Sd d) (B (d+1))`); `AstraA6.FiniteArityComparison` (A-R47) identifies the
transfinite `Sd d`-hierarchy with the range hierarchy of `higherDerivative d`; and
`AstraA6.FiniteVeblenCoordinates` identifies that range hierarchy with the
finitary Veblen sections. This file composes the three and states the result in the
language of `FiniteArityVeblen` (`Sec`, `V`) used by the notation `FiniteArityVeblenCode`:

* `Lv_limit_eq_Sec`: at a limit `l`, `Lv (Sd d) f l = Sec (d+1) f l = φ_f(l,0,…,0,·)`;
* `Sd_succ_eq_V`: `Sd (d+1) f a = V f (ω·a :: 0^(d+1)) 0`; `Sd_zero_eq_V`: `Sd 0 f a = V f [a] 0`;
* `Sec_deriv`: base change, `Sec (d+1) (deriv h) a = Sec (d+1) h a` for `a ≠ 0`;
* `it_B_limit`: over a calibrated pair `(f, g)`, the `α`-fold iterate (`α` a limit) of the
  stem `B (d+1)` returns the next value of `Sec (d+1) f α` above its argument;
* `B_next_Sec`: `B (d+1) g s` is the next value of `Sec d f (ω^ω^s)` above `s` (all `d`);
* `hier_it_succ`: after a successor number of iterations, the next calibrated fixed point
  is the next value of `Sec (d+1) f (β+1)`.

So the closed forms for the copy-head stems needed in A-R1001 §5 (a) were already
available in the repository (A-R47); here they are put into the coordinates of the
code notation. -/
namespace LogicUnity.CrossRepo.VeblenLink

open Ordinal Order LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.CrossRepo.FiniteArityVeblen
open LogicUnity.Lanes.AstraA5 (NextRange not_limit_succ)
open LogicUnity.TrackA (Hier)
open LogicUnity.CrossRepo.FiniteArityVeblenSurj (lead_eq)

variable {f g : O → O}

theorem Sec_eq_rh (hn : IsNormal f) (hp : 0 < f 0) (d : ℕ) (a : O) :
    Sec (d+1) f a = rangeHierarchy (higherDerivative d) f a :=
  finiteVeblen_eq_rangeHierarchy d hn hp a

theorem epsilonBase_of_cal (c : Calibrates f g) : EpsilonBase f :=
  ⟨c.normal, c.positive, c.epsilon⟩

/-- At a limit, the `Sd d`-hierarchy is the finitary section with `d+1` further zeros. -/
theorem Lv_limit_eq_Sec (d : ℕ) (hf : EpsilonBase f) {l : O} (hl : IsSuccLimit l) :
    Lv (Sd d) f l = Sec (d+1) f l := by
  rw [Lv_eq_rangeHierarchy_limit d hf hl, Sec_eq_rh hf.normal hf.positive]

theorem Sd_zero_eq_V (a : O) : Sd 0 f a = V f [a] 0 := rfl

/-- **Link.** `Sd (d+1) f a = φ_f(ω·a, 0, …, 0, 0)` with `d+1` zero coordinates. -/
theorem Sd_succ_eq_V (d : ℕ) (hf : EpsilonBase f) (a : O) :
    Sd (d+1) f a = V f (ω * a :: List.replicate (d+1) 0) 0 := by
  rw [Sd_succ_eq_rangeHierarchy d hf a, lead_eq hf.normal hf.positive,
    Sec_eq_rh hf.normal hf.positive]

/-- **Base change.** A section of positive arity over `h` does not see the difference
between `h` and the enumeration of its fixed points. -/
theorem Sec_deriv (d : ℕ) {h : O → O} (hh : EpsilonBase h) {a : O} (ha : a ≠ 0) :
    Sec (d+1) (deriv h) a = Sec (d+1) h a := by
  have hd : IsNormal (deriv h) := isNormal_deriv h
  have hdp : 0 < deriv h 0 := by
    rw [← veblenWith_one hh.normal]; exact veblenWith_pos hh.normal hh.positive
  rw [Sec_eq_rh hd hdp, Sec_eq_rh hh.normal hh.positive]
  exact higherDerivative_stages_absorption d hh.normal hh.positive hh.epsilon a
    (pos_iff_ne_zero.2 ha)

/-- The `α`-fold iterate of `B (d+1)` (`α` a limit) over a calibrated pair steps in the
range of `Sec (d+1) f α`. -/
theorem it_B_limit (d : ℕ) (c : Calibrates f g) {α : O} (hα : IsSuccLimit α) :
    NextRange (Sec (d+1) f α) (it (B (d+1)) α g) := by
  have h := (calibrationG (good_all d) c α).2.1 hα
  rwa [Lv_limit_eq_Sec d (epsilonBase_of_cal c) hα] at h

theorem points_iff (hn : IsNormal f) {o : O} (ho : o ≠ 0) (t z : O) :
    z ∈ Relative.Points f o t ↔ t < z ∧ z ∈ Set.range (Sec 0 f o) := by
  rw [Relative.Points, Set.mem_setOf_eq, sec_zero_len, mem_range_veblenWith hn ho]

/-- **The stem `B (d+1)` in finitary form.** `B (d+1) g s` is the least value of
`Sec d f (ω^ω^s) = φ_f(ω^ω^s, 0, …, 0, ·)` above `s`. -/
theorem B_next_Sec (c : Calibrates f g) (s : O) :
    ∀ d : ℕ, IsLeast {z | s < z ∧ z ∈ Set.range (Sec d f (ω ^ ω ^ s))} (B (d+1) g s)
  | 0 => by
    have H := push_value c s
    have e : ∀ z, z ∈ Relative.Points f (ω ^ ω ^ s) s ↔
        z ∈ {z | s < z ∧ z ∈ Set.range (Sec 0 f (ω ^ ω ^ s))} :=
      fun z => points_iff c.normal (opow_pos _ omega0_pos).ne' s z
    rw [one_eq]
    exact ⟨(e _).1 H.1, fun z hz => H.2 ((e z).2 hz)⟩
  | d+1 => by
    change IsLeast _ (it (B (d+1)) (ω ^ ω ^ s) g s)
    exact it_B_limit d c (opow_limit s) s

/-- A successor number of iterations calibrates the successor stage; its next fixed
point is the next value of `Sec (d+1) f (β+1)`. -/
theorem hier_it_succ (d : ℕ) (c : Calibrates f g) (β s : O) :
    IsLeast {z | s < z ∧ z ∈ Set.range (Sec (d+1) f (β+1))} (Hier (it (B (d+1)) (β+1) g) 1 s) := by
  have hf := epsilonBase_of_cal c
  have cal := (calibrationG (good_all d) c (β+1)).1
  have w : wrkG (B (d+1)) g (β+1) = it (B (d+1)) (β+1) g := by
    unfold wrkG; rw [if_neg (not_limit_succ β)]
  rw [w] at cal
  have nf := cal.nextFixed s
  have hl := epsilonBase_Lv d hf (β+1)
  have e : ∀ z, Lv (Sd d) f (β+1) z = z ↔ z ∈ Set.range (Sec (d+1) f (β+1)) := by
    intro z
    rw [← (mem_range_deriv hl.normal), deriv_Lv_succ d hf β, Sec_eq_rh hf.normal hf.positive]
  exact ⟨⟨nf.1.1, (e _).1 nf.1.2⟩, fun z hz => nf.2 ⟨hz.1, (e z).2 hz.2⟩⟩

/-- `B (d+1)` over `action 0` at `0` is `φ(ω, 0, …, 0)` with `d` zeros (A-R47 (10)). -/
theorem B_action_zero (d : ℕ) :
    B (d+1) (action 0) 0 = V (fun x : O => ω ^ x) (ω :: List.replicate d 0) 0 := by
  rw [P_eq_finiteVeblen d]
  show Sec d (scale 0) ω 0 = V (scale 0) (ω :: List.replicate d 0) 0
  rw [lead_eq (calibrates 0).normal (calibrates 0).positive]

end LogicUnity.CrossRepo.VeblenLink

#print axioms LogicUnity.CrossRepo.VeblenLink.Lv_limit_eq_Sec
#print axioms LogicUnity.CrossRepo.VeblenLink.Sd_succ_eq_V
#print axioms LogicUnity.CrossRepo.VeblenLink.Sec_deriv
#print axioms LogicUnity.CrossRepo.VeblenLink.it_B_limit
#print axioms LogicUnity.CrossRepo.VeblenLink.B_next_Sec
#print axioms LogicUnity.CrossRepo.VeblenLink.hier_it_succ
#print axioms LogicUnity.CrossRepo.VeblenLink.B_action_zero
