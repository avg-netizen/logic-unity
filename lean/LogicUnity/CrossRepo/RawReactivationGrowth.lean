import LogicUnity.CrossRepo.RawTransientClosure
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.FixedPoint

/-! Separate the reactivation proof from the ordinal iteration.
The literal E branch supplies copies of one physical block and
a newly appended copy may inspect all preceding copies. Only
that one reactivation inequality is specific to the copied
head. Exact additive independence is not assumed. -/
namespace LogicUnity.CrossRepo.RawReactivationGrowth
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawStableCopy
open scoped Ordinal

private abbrev O := Ordinal.{0}

def repeated (H B : Pat) (n : ℕ) : Pat :=
  H++RawTransientClosure.copies (H.length+1) B n

theorem repeated_prefix (H B : Pat) {n m : ℕ} (le : n≤m) :
    repeated H B n<+:repeated H B m := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih =>
    exact ih.trans (by
      simp only [repeated,RawTransientClosure.copies,←List.append_assoc]
      exact List.prefix_append ..)

theorem repeated_state {H B : Pat} (h : base<+:H) (v : Valid (H++B)) (s : Stable (H++B))
    (n : ℕ) : Valid (repeated H B n) ∧ Stable (repeated H B n) := by
  induction n with
  | zero =>
    simp only [repeated,RawTransientClosure.copies,List.append_nil]
    have hp := List.prefix_append H B
    exact ⟨v.prefix h hp,stable_prefix v s hp⟩
  | succ n ih =>
    have a := RawTransientClosure.valid_concat ih.1 v
    have b := RawTransientClosure.stable_concat v s ih.2
    simpa only [repeated,RawTransientClosure.copies,←List.append_assoc,
      RawTransientClosure.copies_len] using And.intro a b

/-- A limit with cofinally many whole-block copies bounds
every iterate of the head's transfer function. No reason
is imposed for the transfer being monotone; it can be
nonlinear. The hypotheses mention only literal ranks,
not syntactic proof-search approximations to those ranks. -/
theorem iterate_lower {H B P : Pat} {β α : O} {F : O → O} (mon : Monotone F)
    (h : base<+:H) (v : Valid (H++B)) (s : Stable (H++B)) (r : HasRankRaw (H++B) β)
    (rank : HasRankRaw P α) (kind : Raw.case P=.limit)
    (exp : ∀ m,E P (m+1)=some (repeated H B (2^(m+1))))
    (kick : ∀ n ρ σ, HasRankRaw (repeated H B (n+1)) ρ →
      HasRankRaw (repeated H B (n+2)) σ → F ρ≤σ) :
    ∀ n,(F^[n]) β≤α := by
  have ranked (n : ℕ) : ∃ a≤α,HasRankRaw (repeated H B n) a := by
    have len := Nat.lt_two_pow_self (n:=n+1)
    have pre := repeated_prefix H B (by omega : n≤2^(n+1))
    obtain ⟨vn,sn⟩ := repeated_state h v s n
    exact Below.comp (below_prefix sn vn.base_len pre) (below_E n kind (exp n)) rank
  have lower (n : ℕ) : ∃ a≤α,HasRankRaw (repeated H B (n+1)) a ∧ (F^[n]) β≤a := by
    induction n with
    | zero =>
      obtain ⟨a,le,ra⟩ := ranked 1
      have h' : HasRankRaw (repeated H B 1) β := by simpa [repeated,RawTransientClosure.copies_one] using r
      exact ⟨a,le,ra,by simpa [hasRankRaw_unique h' ra]⟩
    | succ n ih =>
      obtain ⟨a,_,ra,lo⟩ := ih
      obtain ⟨b,le,rb⟩ := ranked (n+2)
      refine ⟨b,le,rb,?_⟩
      rw [Function.iterate_succ_apply']
      exact (mon lo).trans (kick n a b ra rb)
  intro n
  obtain ⟨a,le,_,lo⟩ := lower n
  exact lo.trans le

theorem multiplier_lower {H B P : Pat} {β α c : O} (pos : 0<c)
    (h : base<+:H) (v : Valid (H++B)) (s : Stable (H++B)) (r : HasRankRaw (H++B) β)
    (rank : HasRankRaw P α) (kind : Raw.case P=.limit)
    (exp : ∀ m,E P (m+1)=some (repeated H B (2^(m+1))))
    (kick : ∀ n ρ σ, HasRankRaw (repeated H B (n+1)) ρ →
      HasRankRaw (repeated H B (n+2)) σ → ρ*c≤σ) :
    β*c^ω≤α := by
  have mon : Monotone (fun x : O=>x*c) := fun _ _ h=>mul_le_mul_left h _
  have lower := iterate_lower mon h v s r rank kind exp kick
  have eq (n : ℕ) : ((fun x : O=>x*c)^[n]) β=β*c^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ,←mul_assoc]
  by_cases z : β=0
  · simp [z]
  have norm := Ordinal.isNormal_mul_right (lt_of_le_of_ne (zero_le : (0:O)≤β) (Ne.symm z))
  rw [←Ordinal.iSup_pow_natCast pos,norm.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun n=>eq n ▸ lower n

/-- If a literal head implements a normal transfer, the
same argument yields its next fixed point, rather than
only a constant multiplier. No particular collapsing
transfer is asserted by this abstract rule. -/
theorem fixed_point_lower {H B P : Pat} {β α : O} {F : O → O}
    (normal : Order.IsNormal F)
    (h : base<+:H) (v : Valid (H++B)) (s : Stable (H++B)) (r : HasRankRaw (H++B) β)
    (rank : HasRankRaw P α) (kind : Raw.case P=.limit)
    (exp : ∀ m,E P (m+1)=some (repeated H B (2^(m+1))))
    (kick : ∀ n ρ σ, HasRankRaw (repeated H B (n+1)) ρ →
      HasRankRaw (repeated H B (n+2)) σ → F ρ≤σ) :
    nfp F β≤α ∧ F (nfp F β)=nfp F β :=
  ⟨Ordinal.nfp_le (iterate_lower normal.monotone h v s r rank kind exp kick),Ordinal.nfp_fp normal β⟩

#print axioms iterate_lower
#print axioms multiplier_lower
#print axioms fixed_point_lower
end LogicUnity.CrossRepo.RawReactivationGrowth
