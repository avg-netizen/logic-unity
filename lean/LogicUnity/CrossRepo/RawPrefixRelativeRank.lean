import LogicUnity.CrossRepo.RawStablePrefixAccess

/-! Stop the *literal* rank recursion at a frozen prefix.
For ranked complete patterns every call above that prefix
preserves it. In the stopped recursion the prefix costs
zero rather than its inherited absolute rank. -/
namespace LogicUnity.CrossRepo.RawPrefixRelativeRank
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawCallOrder
open RawMacroLeaves RawLiteralReach RawRankBound CheckedRawCallOrder RawStablePrefixAccess
open scoped Ordinal

abbrev O := Ordinal.{0}

/-- The edge cases are literally the same operations as HasRankRaw.
There is no virtual limit or shortcut to a proper prefix. -/
inductive Relative (U : Pat) : Pat → O → Prop
  | cut : Relative U U 0
  | del {P : Pat} {a : O} :
      U ≠ P → Raw.case P=.del → Relative U P.dropLast a → Relative U P a
  | succ {P : Pat} {a : O} :
      U ≠ P → Raw.case P=.successor → Relative U P.dropLast a → Relative U P (a+1)
  | trans {P Q : Pat} {a : O} :
      U ≠ P → Raw.case P=.M → M P=some Q → Relative U Q a → Relative U P a
  | lim {P : Pat} (f : ℕ→O) (q : ℕ→Pat) :
      U ≠ P → Raw.case P=.limit → (∀ m,E P (m+1)=some (q m)) →
      (∀ m,Relative U (q m) (f m)) → Relative U P (⨆ m,f m)

variable {U P : Pat} {α β δ : O}

theorem Relative.attach (r : Relative U P δ) (baseRank : HasRankRaw U β) :
    HasRankRaw P (β+δ) := by
  induction r with
  | cut => simpa using baseRank
  | del _ c _ ih => exact .del c ih
  | succ _ c _ ih => simpa only [←add_assoc] using HasRankRaw.succ c ih
  | trans _ c e _ ih => exact .trans c e ih
  | lim f q _ c e _ ih =>
    rw [Ordinal.add_iSup]
    exact .lim _ q c e ih

theorem Relative.unique (h : HasRankRaw U β) {d e : O}
    (r : Relative U P d) (s : Relative U P e) : d=e :=
  (Ordinal.isNormal_add_right β).strictMono.injective
    (hasRankRaw_unique (r.attach h) (s.attach h))

private theorem prefix_of_step {X Y : Pat} (h : U<+:X) (diff : U≠X)
    (v : Valid X) (s : Stable X) (step : StepR rawStep Y X) : U<+:Y := by
  have shorter := lt_of_le_of_ne h.length_le (fun eq=>diff (h.eq_of_length eq))
  have cut : U<+:X.dropLast := List.prefix_of_prefix_length_le h (List.dropLast_prefix X)
    (by rw [List.length_dropLast];omega)
  exact cut.trans (stable_step_prefix v s step)

private theorem at_zero {X : Pat} (h : U<+:X) (s : 2≤U.length) (c : Raw.case X=.zero) : U=X := by
  have e : X.length=2 := by
    by_contra big
    simp only [Raw.case,if_neg big] at c
    split at c
    · contradiction
    unfold Raw.kind at c
    rw [if_neg big] at c
    split at c
    · contradiction
    · split at c <;> try contradiction
      split at c <;> contradiction
  exact h.eq_of_length (le_antisymm h.length_le (e ▸ s))

theorem exists_relative (h : HasRankRaw P α) (v : Valid P) (s : Stable P)
    (pre : U<+:P) (len : 2≤U.length) : ∃ δ,Relative U P δ := by
  classical
  induction h with
  | @zero p c =>
    obtain rfl := at_zero pre len c
    exact ⟨0,.cut⟩
  | @del p a c _ ih =>
    by_cases eq : U=p
    · obtain rfl := eq
      exact ⟨0,.cut⟩
    have call : rawStep p 0=some p.dropLast := by simp [rawStep,c]
    have st : StepR rawStep p.dropLast p := ⟨0,call⟩
    obtain ⟨d,hd⟩ := ih (raw_call_valid v call) (raw_stable v s st)
      (prefix_of_step pre eq v s st)
    exact ⟨d,.del eq c hd⟩
  | @succ p a c _ ih =>
    by_cases eq : U=p
    · obtain rfl := eq
      exact ⟨0,.cut⟩
    have call : rawStep p 0=some p.dropLast := by simp [rawStep,c]
    have st : StepR rawStep p.dropLast p := ⟨0,call⟩
    obtain ⟨d,hd⟩ := ih (raw_call_valid v call) (raw_stable v s st)
      (prefix_of_step pre eq v s st)
    exact ⟨d+1,.succ eq c hd⟩
  | @trans p q a c run _ ih =>
    by_cases eq : U=p
    · obtain rfl := eq
      exact ⟨0,.cut⟩
    have call : rawStep p 0=some q := by simp [rawStep,c,run]
    have st : StepR rawStep q p := ⟨0,call⟩
    obtain ⟨d,hd⟩ := ih (raw_call_valid v call) (raw_stable v s st)
      (prefix_of_step pre eq v s st)
    exact ⟨d,.trans eq c run hd⟩
  | @lim p f q c e _ ih =>
    by_cases eq : U=p
    · obtain rfl := eq
      exact ⟨0,.cut⟩
    have go (m : ℕ) : ∃ d,Relative U (q m) d := by
      have call : rawStep p m=some (q m) := by simpa only [rawStep,c] using e m
      have st : StepR rawStep (q m) p := ⟨m,call⟩
      exact ih m (raw_call_valid v call) (raw_stable v s st) (prefix_of_step pre eq v s st)
    choose d hd using go
    exact ⟨_,.lim d q eq c e hd⟩

theorem rank_iff_relative (u : HasRankRaw U β) (v : Valid P) (s : Stable P)
    (pre : U<+:P) (len : 2≤U.length) :
    HasRankRaw P α ↔ ∃ d,Relative U P d ∧ α=β+d := by
  constructor
  · intro h
    obtain ⟨d,r⟩ := exists_relative h v s pre len
    exact ⟨d,r,hasRankRaw_unique h (r.attach u)⟩
  · rintro ⟨d,h,rfl⟩
    exact h.attach u

/-- Composition of successive frozen cuts. The smaller cut
is not evaluated until the second relative recursion reaches
the larger one. -/
theorem Relative.splice {W : Pat} {a b : O}
    (outer : Relative U W a) (inner : Relative W P b) (sub : U<+:W)
    (v : Valid P) (s : Stable P) (pre : W<+:P) : Relative U P (a+b) := by
  have neq {X : Pat} (pre : W<+:X) (diff : W≠X) : U≠X :=
    fun eq=>diff (pre.eq_of_length (le_antisymm pre.length_le (show X <+: W from eq ▸ sub).length_le))
  induction inner with
  | cut => simpa using outer
  | @del p c diff kind _ ih =>
    have call : rawStep p 0=some p.dropLast := by simp [rawStep,kind]
    have step : StepR rawStep p.dropLast p := ⟨0,call⟩
    exact .del (neq pre diff) kind
      (ih (raw_call_valid v call) (raw_stable v s step) (prefix_of_step pre diff v s step))
  | @succ p c diff kind _ ih =>
    have call : rawStep p 0=some p.dropLast := by simp [rawStep,kind]
    have step : StepR rawStep p.dropLast p := ⟨0,call⟩
    rw [←add_assoc]
    exact .succ (neq pre diff) kind
      (ih (raw_call_valid v call) (raw_stable v s step) (prefix_of_step pre diff v s step))
  | @trans p q c diff kind run _ ih =>
    have call : rawStep p 0=some q := by simp [rawStep,kind,run]
    have step : StepR rawStep q p := ⟨0,call⟩
    exact .trans (neq pre diff) kind run
      (ih (raw_call_valid v call) (raw_stable v s step) (prefix_of_step pre diff v s step))
  | @lim p f q diff kind run _ ih =>
    rw [Ordinal.add_iSup]
    exact .lim _ q (neq pre diff) kind run fun m=>by
      have call : rawStep p m=some (q m) := by simpa only [rawStep,kind] using run m
      have step : StepR rawStep (q m) p := ⟨m,call⟩
      exact ih m (raw_call_valid v call) (raw_stable v s step) (prefix_of_step pre diff v s step)

#print axioms Relative.attach
#print axioms exists_relative
#print axioms rank_iff_relative
end LogicUnity.CrossRepo.RawPrefixRelativeRank
