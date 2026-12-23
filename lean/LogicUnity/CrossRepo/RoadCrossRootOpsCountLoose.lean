import LogicUnity.CrossRepo.RoadCrossRootOpsCountForm
/-!
# CROSS-ROOT: beginnings that are not stable, the tapes with five rows

* `completed_eq`: a stable tape is its own completed form. `stays_holds`: the wider test extends `stays`.
* **`holds_completed`**: an unstable `H` that passes the test has a completed form outside `OrdA`. So the test fails for every unstable `H` whose completed form is in `OrdA`.
* **`three_fail`**: this is what happens for the three outside beginnings with five rows over which the census found covered tapes: they are outside, not stable, a tape with
  one row more is in `OrdZ`, and their completed forms are in `OrdZ`. The test fails for them at every depth.
* **`loose_out`**: 57 unstable tapes with five rows for which the test succeeds: no longer tape over them is in `OrdA`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open Joint (JointInput)
open RawBLPWellFormed RawCompletionPrefix
namespace Count
open Wide (OrdA)
variable {P Q H U D X Y : Pat} {n k i : ℕ}

/-- **A stable tape is its own completed form.** -/
theorem completed_eq (s : Stable H) : completed H = H := by
  have one : ∀ j, j < H.length → suitable (H.getD j ([],0)).1 = true → fullcomp H (j+1) = H := fun j l a => by
    rw [List.getD_eq_getElem _ _ l] at a
    have t := s [] H[j] (List.getElem_mem l) a
    rw [List.append_nil] at t
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem l]
    change comp H (j+1) (inserted H (RawBLPWellFormed.gapLo H[j]) (RawBLPWellFormed.gapHi H[j])) = H
    rw [show inserted H (RawBLPWellFormed.gapLo H[j]) (RawBLPWellFormed.gapHi H[j]) = [] from t]
    rfl
  have all : ∀ is : List ℕ, (∀ j ∈ is, j < H.length ∧ suitable (H.getD j ([],0)).1 = true) → is.foldl (fun X j => fullcomp X (j+1)) H = H := by
    intro is
    induction is with
    | nil => exact fun _ => rfl
    | cons j is ih =>
      intro h
      obtain ⟨l,a⟩ := h j (List.mem_cons_self ..)
      rw [List.foldl_cons,one j l a]
      exact ih fun m hm => h m (List.mem_cons_of_mem _ hm)
  exact all _ fun j hj => ⟨List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp hj).1),(List.mem_filter.mp hj).2⟩

/-- The wider test extends the test `stays`. -/
theorem stays_holds : ∀ (n : ℕ) {H : Pat}, stays k n H = true → holds k n H = true
  | 0, _, h => by cases h
  | n+1, H, h => by
    rw [stays] at h
    rw [holds]
    simp only [Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨p,s⟩,l⟩,a⟩,b⟩,c⟩ := h
    exact ⟨⟨⟨⟨⟨p,.inl s⟩,l⟩,a⟩,b⟩,fun x hx => (c x hx).imp id (Or.imp id (stays_holds n))⟩

/-- **The condition on the completed form.** -/
theorem holds_completed (h : holds k n H = true) (s : ¬ Stable H) : ¬ OrdA (completed H) := by
  cases n with
  | zero => cases h
  | succ n =>
    rw [holds] at h
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨p,q⟩,_⟩,_⟩,_⟩,_⟩ := h
    rcases q with q|q
    · exact absurd ((stableOK_iff (valid_iff_syntax.mpr p)).mp q) s
    · exact stays_out n q List.prefix_rfl

/-! ## The three beginnings with covered longer tapes -/

/-- Each beginning with a last row for a covered tape. -/
def three : List (Pat × (List ℕ × ℕ)) := [
  (base ++ [([0,2,3,4],1),([0,1,2,3,4,5],3),([0,1,3,5,6],2)],([1,2,3,4,5,6,7],3)),
  (base ++ [([0,2,3,4],1),([0,1,2,3,4,5],3),([0,1,4,5,6],2)],([0,1,2,3,4,5,6,7],3)),
  (base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([2,3,5,6],1)],([1,2,3,4,5,6,7],3))]

theorem three_spec : ∀ x ∈ three, (Valid x.1 ∧ ¬ OrdA x.1 ∧ ¬ Stable x.1) ∧ OrdZ (x.1 ++ [x.2]) ∧ OrdZ (completed x.1) := by
  have a : three.all (fun x => OmegaLinedSeeds.patternSyntax x.1 && !stableOK x.1 && decide (askB leafAS 12 x.1 = some false)) = true := by decide +kernel
  have b : three.all (fun x => ((Tool.wide 20 (x.1 ++ [x.2])).bind id).isSome) = true := by decide +kernel
  have c : three.all (fun x => ((Tool.wide 20 (completed x.1)).bind id).isSome) = true := by decide +kernel
  intro x hx
  have a := List.all_eq_true.mp a x hx
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at a
  obtain ⟨⟨p,s⟩,o⟩ := a
  have v := valid_iff_syntax.mpr p
  exact ⟨⟨v,inA_no o,fun t => by rw [(stableOK_iff v).mpr t] at s; cases s⟩,in_wide 20 (List.all_eq_true.mp b x hx),in_wide 20 (List.all_eq_true.mp c x hx)⟩

/-- **The test fails for the three at every depth**, since their completed forms are in the classes; and it has to fail, since a longer tape is in the classes. -/
theorem three_fail (x) (hx : x ∈ three) (k n : ℕ) : holds k n x.1 = false :=
  Bool.eq_false_iff.mpr fun h => holds_completed h (three_spec x hx).1.2.2 (Wide.OrdC.toA (three_spec x hx).2.2.toK.toC)

/-! ## Unstable tapes that pass -/

/-- Unstable tapes with five rows that pass at depth 6. -/
def loose6 : List Pat := [
  base ++ [([0,1,3,4],1),([0,1,2,3,4,5],3),([0,2,4,5,6],2)],
  base ++ [([0,1,3,4],1),([0,1,2,3,4,5],3),([1,2,4,5,6],2)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,5,6],3)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,2,4,5,6],3)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([3,4,5,6],1)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([3,5,6],1)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([4,5,6],1)],
  base ++ [([1,2,3,4],1),([0,1,2,3,4,5],3),([0,1,3,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,2,3,4,5],3),([0,2,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,5,6],3)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,2,4,5,6],3)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([1,2,3,4,5,6],3)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([1,2,3,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([2,3,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([3,5,6],1)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([4,5,6],1)],
  base ++ [([1,3,4],1),([0,1,2,3,4,5],3),([0,2,4,5,6],2)],
  base ++ [([1,3,4],1),([0,1,2,3,4,5],3),([1,2,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,2,3,4,5],3),([0,1,3,5,6],2)],
  base ++ [([2,3,4],1),([0,1,2,3,4,5],3),([0,2,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,5,6],3)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,2,4,5,6],3)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,2,3,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([1,2,3,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([1,2,3,4,5,6],3)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([1,2,3,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([2,3,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([3,5,6],1)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([4,5,6],1)]]
/-- Unstable tapes with five rows that pass at depth 10. -/
def loose10 : List Pat := [
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,4,5,6],3)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,3,4,5,6],3)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,2,3,4,5,6],2)],
  base ++ [([0,3,4],1),([0,1,2,3,4,5],3),([0,1,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,2,3,4,5],3),([0,1,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,2,3,4,5],3),([1,2,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,2,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,3,4,5,6],3)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([3,4,5,6],1)],
  base ++ [([2,3,4],1),([0,1,2,3,4,5],3),([1,2,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,2,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,3,4,5,6],3)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([3,4,5,6],1)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,4,5,6],3)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([1,2,3,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([1,2,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,4,5,6],3)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([1,2,4,5,6],2)]]
/-- Unstable tapes with five rows that pass at depth 17. -/
def loose17 : List Pat := [
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([1,2,5,6],1)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([1,2,5,6],1)],
  base ++ [([1,3,4],1),([0,1,2,3,4,5],3),([0,1,4,5,6],2)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,3,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,3,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([2,3,5,6],1)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,3,5,6],2)]]

/-- **57 unstable tapes over which every tape is outside.** -/
theorem loose_out : ∀ H ∈ loose6 ++ loose10 ++ loose17, (Valid H ∧ ¬ Stable H) ∧ ∀ {P : Pat}, H <+: P → ¬ OrdA P := by
  have a : (loose6 ++ loose10 ++ loose17).all (fun H => OmegaLinedSeeds.patternSyntax H && !stableOK H) = true := by decide +kernel
  have b6 : loose6.all (holds 6 3) = true := by decide +kernel
  have b10 : loose10.all (holds 10 3) = true := by decide +kernel
  have b17 : loose17.all (holds 17 3) = true := by decide +kernel
  intro H m
  have a := List.all_eq_true.mp a H m
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at a
  have v := valid_iff_syntax.mpr a.1
  refine ⟨⟨v,fun t => by rw [(stableOK_iff v).mpr t] at a; cases a.2⟩,fun {P} pre => ?_⟩
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · exact holds_out 3 (List.all_eq_true.mp b6 H m) pre
    · exact holds_out 3 (List.all_eq_true.mp b10 H m) pre
  · exact holds_out 3 (List.all_eq_true.mp b17 H m) pre

theorem loose_count : (loose6 ++ loose10 ++ loose17).length = 57 ∧ (loose6 ++ loose10 ++ loose17).Nodup ∧ ∀ H ∈ loose6 ++ loose10 ++ loose17, H.length = 5 := by decide +kernel

end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
