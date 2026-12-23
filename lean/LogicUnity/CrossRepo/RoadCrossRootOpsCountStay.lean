import LogicUnity.CrossRepo.RoadCrossRootOpsCountFour
/-!
# CROSS-ROOT: beginnings that keep a tape outside all classes

If the first rows of a tape are `H`, when does this alone say that the tape is not in `OrdA`?
* `leaf_kind`: a leaf of `OrdA` is clear, or in a chain cone, or the stem followed by linked rows.
* `OrdA.begin`: a valid beginning (two or more rows) of a clear tape or of a tape in a chain cone is in `OrdA`.
* `kept`: a unary call keeps the first rows `H` of a longer tape, if no completion changes `H` (`Stable H`).
* `stays`: a test on `H` alone. **`stays_out`**: if it says yes, no tape that begins with `H` is in `OrdA`; so none is in `OrdZ`, `OrdP`, `OrdK`, `OrdC`, `OrdW`.
* **`four_stay`**: the test says yes for the four tapes in `out4`. `outFour_out`: so a look at the first four rows is enough.
* `loose_spec`: a beginning outside `OrdA` that is not stable, with a longer tape in `OrdZ`.

This is a statement on membership. It says nothing on ranks. The test is sufficient; it is not claimed that every beginning without a tape in `OrdA` passes it.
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
namespace Count
open Wide (OrdA)
variable {P Q H U D : Pat} {n k : ℕ}

/-! ## The leaves -/

theorem blk_linked (h : Wide.BlkA U) : Linked U := h.block.choose_spec.1.linked

/-- The three kinds of leaves. -/
def Kind (P : Pat) : Prop := Clear P ∨ (∃ n, Reaches (family epsStep n) P) ∨ ∃ U, P = stem++U ∧ Linked U

theorem kind_c (h : LeafC U) : Kind (stem++U) := .inr (.inr ⟨U,rfl,blk_linked (.leaf (.inl h))⟩)

theorem kind_wide (h : WideK P) : Kind P := by
  rcases h with ⟨U,rfl,h⟩|h|⟨e,h⟩
  · exact kind_c (.tree h)
  · exact .inl h
  · rw [e]; exact kind_c (.gap h)

theorem leaf_kind : (recognized epsStep P = true → Kind P) ∧ (Valid P → RawNodeProjection.Pure P → Kind P) ∧
    (∀ {U x}, Assembled U x → Kind (stem++U)) ∧ (Wide.WideA P → Kind P) := by
  refine ⟨fun h => kind_wide (.inl (mixed_tree h)),fun v h => .inl (pure_clear v h),fun h => kind_c (.asm h),?_⟩
  rintro (h|⟨U,rfl,h⟩)
  · exact kind_wide h
  · exact .inr (.inr ⟨U,rfl,blk_linked h⟩)

/-- A beginning of a leaf is in `OrdA`, or it is the stem followed by linked rows. -/
theorem OrdA.begin (v : Valid P) (h : Kind P) (pre : H <+: P) (vH : Valid H) : OrdA H ∨ H.length < 3 ∨ (stem <+: H ∧ Linked (H.drop 3)) := by
  have two : 2 ≤ H.length := vH.base_len
  rcases h with h|⟨n,h⟩|⟨U,rfl,h⟩
  · refine .inl (.extra vH (.inl (.inr (.inl fun Q r => ?_))))
    exact h Q ((DotCrossRootJunkWord.clear_prefix_reaches v h pre two).trans r)
  · have r : Root P := (rootAt epsilon_jump n).1.reached h
    exact .inl (.path (h.trans (reach_pre r pre two)))
  · by_cases l : H.length < 3
    · exact .inr (.inl l)
    have s : stem <+: H := List.prefix_of_prefix_length_le (List.prefix_append ..) pre (by simpa using l)
    refine .inr (.inr ⟨s,?_⟩)
    obtain ⟨V,rfl⟩ := s
    have q : V <+: U := (List.prefix_append_right_inj stem).mp pre
    intro r m
    exact h r (q.subset m)

/-! ## Calls -/

/-- A unary call keeps the first rows of a longer tape, if no completion changes them. -/
theorem kept (s : Stable H) (pre : H <+: P) (l : H.length < P.length) (w : Unary P Q) : H <+: Q := by
  have d : H <+: P.dropLast := List.prefix_of_prefix_length_le pre (List.dropLast_prefix P) (by rw [List.length_dropLast]; omega)
  rcases w with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
  · exact e ▸ d
  · unfold M at e
    obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp e
    have keep : H <+: C := d.trans (RawPersistentPrefix.copied_preserves cp)
    refine RawStablePrefixAccess.protected_fold_prefix s keep _ ?_
    intro j mem inside
    have c := (List.mem_filter.mp mem).2
    have jd : j < C.length := inside.trans_le keep.length_le
    rw [List.getD_eq_getElem _ _ jd] at c
    rw [List.getD_eq_getElem _ _ inside,keep.getElem inside]
    exact c
  · exact e ▸ d

/-! ## The test -/

/-- `H` is read as an isolated sum at the cut `c`. -/
def cutAtB (H : Pat) (c : ℕ) : Bool :=
  decide (2 < c ∧ H = inflate (H.take c) (unLift (c-2) (H.drop c))) && (stableOK (H.take c) && isolatedOK (unLift (c-2) (H.drop c)))

/-- **The test**: `H` is a valid tape outside `OrdA` (by a finished search to depth `k`), no completion changes it, it is not the stem with linked rows, and at each
isolated cut the left part is outside or the right part passes the test. -/
def stays (k : ℕ) : ℕ → Pat → Bool
  | 0, _ => false
  | n+1, H => (OmegaLinedSeeds.patternSyntax H && stableOK H && decide (3 ≤ H.length)) && !(decide (H.take 3 = stem) && (H.drop 3).all formOK) &&
      decide (askB leafAS k H = some false) &&
      (List.range H.length).all fun c => !cutAtB H c || (decide (askB leafAS k (H.take c) = some false) || stays k n (base ++ unLift (c-2) (H.drop c)))

/-- **A beginning that passes the test keeps every longer tape outside `OrdA`.** -/
theorem stays_out : ∀ (n : ℕ) {H : Pat}, stays k n H = true → ∀ {P : Pat}, H <+: P → ¬ OrdA P
  | 0, _, h, _, _ => by cases h
  | n+1, H, h, P, pre => by
    have ih := @stays_out n
    rw [stays,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨v,s⟩,l3⟩,ns⟩,no⟩,cuts⟩ := h
    have v := valid_iff_syntax.mpr v
    have s := (stableOK_iff v).mp s
    have l3 := of_decide_eq_true l3
    have no : ¬ OrdA H := inA_no (of_decide_eq_true no)
    have ns : ¬ (stem <+: H ∧ Linked (H.drop 3)) := by
      rintro ⟨a,b⟩
      have e : H.take 3 = stem := (List.prefix_iff_eq_take.mp a).symm
      have f : (H.drop 3).all formOK = true := List.all_eq_true.mpr fun r m => formOK_iff.mpr (b r m)
      rw [e,f] at ns
      simp at ns
    have cuts := List.all_eq_true.mp cuts
    have leaf : ∀ {P : Pat}, Valid P → Kind P → H <+: P → False := fun v' q pre => by
      rcases OrdA.begin v' q pre v with a|a|a
      · exact no a
      · omega
      · exact ns a
    intro o
    induction o with
    | mixed r => exact leaf (JointInput.mixed (K:=Wide.WideA) r).valid (leaf_kind.1 r) pre
    | path r => exact leaf (JointInput.path (K:=Wide.WideA) r).valid (.inr (.inl ⟨_,r⟩)) pre
    | pure v' q => exact leaf v' (leaf_kind.2.1 v' q) pre
    | block p => exact leaf (JointInput.block (K:=Wide.WideA) p).valid (leaf_kind (P:=[]).2.2.1 p) pre
    | extra v' q => exact leaf v' (leaf_kind.2.2.2 q) pre
    | @add U D u w sU iD iu iw =>
      by_cases l : H.length ≤ U.length
      · exact iu (List.prefix_of_prefix_length_le pre (List.prefix_append ..) l)
      have l := not_le.mp l
      have two := u.valid.base_len
      have eU : H.take U.length = U := by
        have q : U <+: H := List.prefix_of_prefix_length_le (List.prefix_append ..) pre l.le
        exact (List.prefix_iff_eq_take.mp q).symm
      have eD : H.drop U.length = Lift (U.length-2) (D.take (H.length-U.length)) := by
        refine (congrArg (List.drop U.length) (List.prefix_iff_eq_take.mp pre)).trans ?_
        rw [List.drop_take]
        unfold inflate Lift
        rw [List.drop_left,List.map_take]
      by_cases c : U.length = 2
      · have b : U = base := (u.valid.starts.eq_of_length (by rw [c]; rfl)).symm
        refine iw ?_
        subst b
        have z : Lift 0 D = D := by
          have := unLift_lift 0 D
          have e : ∀ X : Pat, unLift 0 X = X := fun X => by
            unfold unLift
            refine (List.map_congr_left fun r _ => ?_).trans (List.map_id X)
            simp [mapRow]
          rwa [e] at this
        have g : inflate base D = base ++ D := congrArg (base ++ ·) z
        exact g ▸ pre
      · have t := cuts U.length (List.mem_range.mpr l)
        have pD : D.take (H.length-U.length) <+: D := List.take_prefix ..
        have at' : cutAtB H U.length = true := by
          unfold cutAtB
          rw [eU,eD,unLift_lift,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
          refine ⟨⟨by omega,?_⟩,(stableOK_iff u.valid).mpr sU,isolatedOK_iff.mpr fun r m => iD r (pD.subset m)⟩
          conv_lhs => rw [← List.take_append_drop U.length H,eU,eD]
          rfl
        rw [at',eU,eD,unLift_lift,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at t
        rcases t with t|t
        · exact inA_no t u
        · exact ih t ((List.prefix_append_right_inj base).mpr pD) w
    | @times D u sD iD l iu =>
      rcases pre.length_le.lt_or_eq with lt|eq
      · refine iu (List.prefix_of_prefix_length_le pre (List.prefix_append ..) ?_)
        have : (omegaPointer D).length = (base++D).length+1 := by simp [omegaPointer]; omega
        omega
      · exact no (pre.eq_of_length eq ▸ .times u sD iD l)
    | @back P Q q v' w iq =>
      rcases pre.length_le.lt_or_eq with lt|eq
      · exact iq (kept s pre lt w)
      · exact no (pre.eq_of_length eq ▸ .back q v' w)

/-- **A tape that begins with one of the four tapes of `out4` is in none of the classes.** -/
theorem four_stay (h : H ∈ out4) (pre : H <+: P) : ¬ OrdA P :=
  stays_out (k:=3) 2 (List.all_eq_true.mp (by decide +kernel : out4.all (stays 3 2) = true) H h) pre

/-- The same for a cut of `P`: the test on its first `m` rows. -/
theorem stays_take (m : ℕ) (h : stays k n (P.take m) = true) : ¬ OrdA P := stays_out n h (List.take_prefix m P)

/-- **The test on the first four rows.** -/
def outFour (P : Pat) : Bool := decide (P.take 4 ∈ out4)
theorem outFour_out (h : outFour P = true) : ¬ OrdA P := four_stay (of_decide_eq_true h) (List.take_prefix 4 P)

/-- **The four beginnings, written out.** -/
theorem begin_134 : ¬ OrdA (base ++ [([1,3,4],1),([0,1,2,3,4,5],3)] ++ D) := four_stay (by decide) (List.prefix_append ..)
theorem begin_0134 : ¬ OrdA (base ++ [([0,1,3,4],1),([0,1,2,3,4,5],3)] ++ D) := four_stay (by decide) (List.prefix_append ..)
theorem begin_234 : ¬ OrdA (base ++ [([2,3,4],1),([0,1,2,3,4,5],3)] ++ D) := four_stay (by decide) (List.prefix_append ..)
theorem begin_1234 : ¬ OrdA (base ++ [([1,2,3,4],1),([0,1,2,3,4,5],3)] ++ D) := four_stay (by decide) (List.prefix_append ..)

/-! ## A beginning that does not stay outside -/

/-- Its last row is suitable and not completed. -/
def loose : Pat := base ++ [([0,2,3,4],1),([0,1,2,3,4,5],3),([0,1,3,5,6],2)]
/-- One row more. -/
def looseP : Pat := loose ++ [([1,2,3,5,6,7],3)]

/-- **Stability cannot be dropped**: `loose` is outside `OrdA`, it is not the stem with linked rows and has no isolated cut, but it is not stable, and a longer tape is in `OrdZ`.
The first call of the longer tape completes the last row of `loose`, so its target does not begin with `loose`. -/
theorem loose_spec : (Valid loose ∧ ¬ OrdA loose ∧ ¬ Stable loose ∧ ¬ stem <+: loose ∧ ∀ c, cutAtB loose c = false) ∧
    loose <+: looseP ∧ OrdZ looseP ∧ ∃ Q, childOf looseP = some Q ∧ ¬ loose <+: Q := by
  have v : Valid loose := valid_iff_syntax.mpr (by decide +kernel)
  refine ⟨⟨v,inA_no (k:=12) (by decide +kernel),fun s => ?_,by decide +kernel,fun c => ?_⟩,List.prefix_append ..,in_wide 12 (by decide +kernel),?_⟩
  · have := (stableOK_iff v).mpr s
    exact absurd this (by decide +kernel)
  · by_cases l : c < 5
    · have q := List.all_eq_true.mp (by decide +kernel : (List.range 5).all (fun c => !cutAtB loose c) = true) c (List.mem_range.mpr l)
      simpa using q
    · unfold cutAtB
      have t : loose.take c = loose := List.take_of_length_le (by have : loose.length = 5 := rfl; omega)
      have d : loose.drop c = [] := List.drop_eq_nil_of_le (by have : loose.length = 5 := rfl; omega)
      have z : stableOK loose = false := by decide +kernel
      rw [t,z]; simp
  · refine ⟨(childOf looseP).getD [],?_,?_⟩ <;> decide +kernel

end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
