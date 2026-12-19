import LogicUnity.CrossRepo.RealizeFirstSeeds

/-!
# Extending an increasing slot map to the first fixed point

The leading gap inserts seed steps. Apply the residual map recursively
to the finite support after unrolling. All approximations are order
embeddings. Below the nth mark they stabilize at depth n, uniformly in
the increasing map.
-/

namespace LogicUnity.CrossRepo.RealizeFirstAction
open MixedIter SubtleOmega FactLogic Filter ImageMover
open RnDilatorIteratedCollapse
variable {Ω : Type} [LinearOrder Ω] (U : NormalMeasure Ω)

local notation "X" => First U
local notation "D" => uniform U (First U)
local notation "e" => firstRoll U

abbrev Shift := ℕ ↪o ℕ

def beyond (f : Shift) (k : ℕ) : Shift :=
  OrderEmbedding.ofStrictMono (fun i => f (k+1+i) - (f k+1)) (by
    intro i j h
    exact Nat.sub_lt_sub_right (f.strictMono (show k < k+1+i by omega))
      (f.strictMono (Nat.add_lt_add_left h _)))

def tail (f : Shift) := beyond f 0

theorem beyond_value (f : Shift) (k i : ℕ) :
    f k + 1 + beyond f k i = f (k+1+i) :=
  Nat.add_sub_of_le (f.strictMono (show k < k+1+i by omega))

theorem tail_value (f : Shift) (i : ℕ) : f 0 + 1 + tail f i = f (i+1) := by
  rw [tail,beyond_value,show 0+1+i = i+1 by omega]

theorem beyond_tail (f : Shift) (k : ℕ) : beyond (tail f) k = beyond f (k+1) := by
  ext i
  have a := beyond_value (tail f) k i
  have b := tail_value f (k+1+i)
  have c := tail_value f k
  have d := beyond_value f (k+1) i
  rw [show k+1+i+1 = k+1+1+i by omega] at b
  omega

theorem tail_trans (f g : Shift) : tail (f.trans g) = (tail f).trans (beyond g (f 0)) := by
  ext i
  have b := beyond_value g (f 0) (tail f i)
  rw [tail_value] at b
  have a := tail_value (f.trans g) i
  simp only [RelEmbedding.trans_apply] at a ⊢
  omega

noncomputable def approx : ℕ → Shift → X ↪o X
  | 0, _ => RelEmbedding.refl _
  | n+1, f => (lift U (approx n (tail f))).trans
      (OrderEmbedding.ofStrictMono _ ((next_mono U).iterate (f 0)))

theorem approx_succ (n : ℕ) (f : Shift) (x : X) :
    approx U (n+1) f x = (next U)^[f 0] (lift U (approx U n (tail f)) x) := rfl

variable [WellFoundedLT Ω]

theorem stable {n m : ℕ} (b : n ≤ m) (f : Shift) {x : X} (h : x < mark U n) :
    approx U m f x = approx U n f x := by
  induction n generalizing m f x with
  | zero => exact ((least_le U _).not_gt h).elim
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [mark_next,below] at h
      rw [approx_succ,approx_succ]
      exact congrArg _ ((lift_agree U _ _ x).mpr fun z hz =>
        ih (Nat.le_of_succ_le_succ b) _ (h z hz))

noncomputable def value (f : Shift) (x : X) := approx U (covers U x).choose f x

theorem at_bound (f : Shift) {n : ℕ} {x : X} (h : x < mark U n) :
    value U f x = approx U n f x := by
  let j := (covers U x).choose
  exact (stable U (le_max_left j n) f (covers U x).choose_spec).symm.trans
    (stable U (le_max_right j n) f h)

theorem value_mono (f : Shift) : StrictMono (value U f) := by
  intro x y h
  obtain ⟨n,b⟩ := covers U y
  rw [at_bound U f (h.trans b),at_bound U f b]
  exact (approx U n f).strictMono h

noncomputable def extend (f : Shift) : X ↪o X := OrderEmbedding.ofStrictMono _ (value_mono U f)

theorem extend_eq (f : Shift) (x : X) :
    extend U f x = (next U)^[f 0] (lift U (extend U (tail f)) x) := by
  obtain ⟨n,h⟩ := covers U x
  have a := h.trans (mark_mono U (Nat.lt_succ_self _))
  change value U _ _ = _
  rw [at_bound U f a,approx_succ]
  apply congrArg
  apply (lift_agree U _ _ x).mpr
  rw [mark_next,below] at a
  exact fun z hz => (at_bound U _ (a z hz)).symm

theorem finite_read (n : ℕ) {f g : Shift} (h : ∀ i < n, f i = g i)
    {x : X} (a : x < mark U n) : extend U f x = extend U g x := by
  induction n generalizing f g x with
  | zero => exact ((least_le U x).not_gt a).elim
  | succ n ih =>
    rw [mark_next,below] at a
    rw [extend_eq U f,extend_eq U g,h 0 (by omega)]
    apply congrArg
    apply (lift_agree U _ _ x).mpr
    refine fun z hz => ih ?_ (a z hz)
    intro i l
    have b := tail_value f i
    have c := tail_value g i
    rw [h 0 (by omega),h _ (by omega)] at b
    omega

end LogicUnity.CrossRepo.RealizeFirstAction

#print axioms LogicUnity.CrossRepo.RealizeFirstAction.beyond_tail
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.tail_trans
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.stable
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.at_bound
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.value_mono
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.extend_eq
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.finite_read
