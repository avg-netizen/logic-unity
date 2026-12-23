import LogicUnity.CrossRepo.RoadCrossRootComposeRName
import LogicUnity.CrossRepo.RoadCrossRootIncSplit
/-!
# The parts of a ranked tape, and recursion on them

* `sum_parts`, `omega_part`, `unary_part`: the summands of an isolated sum, the body of an
  ω-pointer tape and the child of a unary call are ranked, with rank at most that of the tape.
* `parts_induction`: recursion on parts terminates. The measure is the height of the tree of
  calls, then the length: the right summand can have the height of the whole sum.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q U D : Pat} {x y : O}

theorem step_base {m : ℕ} (e : rawStep P m = some Q) (r : Reaches Q base) : Reaches P base :=
  r.tail ⟨_,e⟩

/-- Every valid ranked tape reaches the empty tape. -/
theorem to_base (h : HasRankRaw P x) (v : Valid P) : Reaches P base := by
  induction h with
  | @zero p c =>
    have l : p.length = 2 := by
      by_contra ne
      simp only [Raw.case,if_neg ne] at c
      split at c
      · contradiction
      unfold Raw.kind at c
      rw [if_neg ne] at c
      split at c
      · contradiction
      · split at c <;> try contradiction
        split at c <;> contradiction
    rw [show p = base from (v.starts.eq_of_length (by rw [l]; rfl)).symm]
    exact .refl _
  | @del p _ c _ ih =>
    have e : rawStep p 0 = some p.dropLast := by simp only [rawStep,c]; rfl
    exact step_base e (ih (raw_call_valid v e))
  | @succ p _ c _ ih =>
    have e : rawStep p 0 = some p.dropLast := by simp only [rawStep,c]; rfl
    exact step_base e (ih (raw_call_valid v e))
  | @trans p q _ c m _ ih =>
    have e : rawStep p 0 = some q := by simp only [rawStep,c]; exact m
    exact step_base e (ih (raw_call_valid v e))
  | @lim p f q c m _ ih =>
    have e : rawStep p 0 = some (q 0) := by simp only [rawStep,c]; exact m 0
    exact step_base e (ih 0 (raw_call_valid v e))

/-- Calls of a summand lift through the sum. -/
theorem lift_reach_sum (u : Valid U) (s : Stable U) (h : Reaches (base++D) Q)
    (v : Valid (base++D)) (d : Isolated D) :
    ∃ Z, Q = base++Z ∧ Reaches (inflate U D) (inflate U Z) ∧ Valid (base++Z) ∧ Isolated Z := by
  unfold Reaches at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨D,rfl,.refl _,v,d⟩
  | head st _ ih =>
    obtain ⟨m,e⟩ := st
    obtain ⟨Z,rfl,r,v',d'⟩ := ih
    obtain ⟨Y,rfl,e',d''⟩ := lift_call u s v' d' e
    exact ⟨Y,rfl,r.head ⟨m,e'⟩,raw_call_valid v' e,d''⟩

theorem reach_ranked (h : Reaches P Q) (v : Valid P) (r : Ranked P) : Valid Q ∧ Ranked Q := by
  unfold Reaches at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨v,r⟩
  | head st _ ih =>
    obtain ⟨m,e⟩ := st
    have v' := raw_call_valid ih.1 e
    exact ⟨v',(ranked_iff_acc v').mpr (((ranked_iff_acc ih.1).mp ih.2).inv ⟨m,e⟩)⟩

/-- A sum of a stable tape and an isolated one runs down to the left summand. -/
theorem sum_reach (u : Valid U) (s : Stable U) (v : Valid (base++D)) (d : Isolated D)
    (r : Ranked (inflate U D)) : Reaches (inflate U D) U := by
  obtain ⟨y,ry⟩ := erase_ranked u s v d r
  obtain ⟨Z,e,h,_,_⟩ := lift_reach_sum u s (to_base ry v) v d
  obtain rfl : Z = [] := by
    have := congrArg List.length e
    rw [List.length_append] at this
    exact List.length_eq_zero_iff.mp (by omega)
  simpa [inflate,Lift] using h

/-- **The summands of a ranked sum are ranked, and the ranks add up.** -/
theorem sum_parts (u : Valid U) (s : Stable U) (v : Valid (base++D)) (d : Isolated D)
    (r : HasRankRaw (inflate U D) x) :
    ∃ a b, HasRankRaw U a ∧ HasRankRaw (base++D) b ∧ x = a+b := by
  obtain ⟨b,rb⟩ := erase_ranked u s v d ⟨_,r⟩
  obtain ⟨_,a,ra⟩ := reach_ranked (sum_reach u s v d ⟨_,r⟩) (inflate_valid u v) ⟨_,r⟩
  exact ⟨a,b,ra,rb,hasRankRaw_unique r (add_isolated u s v d ra rb)⟩

theorem omega_reach (v : Valid (base++D)) (s : Stable (base++D)) (d : Isolated D)
    (l : 0 < D.length) (r : Ranked (omegaPointer D)) :
    ∃ Q m, rawStep (omegaPointer D) m = some Q ∧ Reaches Q (base++D) := by
  have e : rawStep (omegaPointer D) 0 =
      some (base++RawTransientClosure.copies 3 D (2^(0+1))) := by
    simp only [rawStep,show Raw.case (omegaPointer D) = .limit from case_node D 3 _]
    exact omega_children l v 0
  have two : base++RawTransientClosure.copies 3 D (2^(0+1)) = inflate (base++D) D := by
    have one : RawTransientClosure.copies 3 D 1 = D := by
      simp only [RawTransientClosure.copies,List.nil_append,Nat.mul_zero]
      exact Walk.lift_zero D
    rw [show 2^(0+1) = 1+1 from rfl,RawTransientClosure.copies,one]
    simp only [inflate,List.length_append,Nat.mul_one,show base.length = 2 from rfl,
      Nat.add_sub_cancel_left,List.append_assoc]
    rfl
  rw [two] at e
  have vo := omega_valid v l
  have q := raw_call_valid vo e
  refine ⟨_,0,e,sum_reach v s v d ?_⟩
  exact (ranked_iff_acc q).mpr (((ranked_iff_acc vo).mp r).inv ⟨0,e⟩)

/-- **The body of a ranked ω-pointer tape is ranked.** -/
theorem omega_part (v : Valid (base++D)) (s : Stable (base++D)) (d : Isolated D)
    (l : 0 < D.length) (r : HasRankRaw (omegaPointer D) x) :
    ∃ a, HasRankRaw (base++D) a ∧ x = a*ω := by
  obtain ⟨Q,m,e,h⟩ := omega_reach v s d l ⟨_,r⟩
  have vo := omega_valid v l
  have q := raw_call_valid vo e
  obtain ⟨_,a,ra⟩ := reach_ranked h q
    ((ranked_iff_acc q).mpr (((ranked_iff_acc vo).mp ⟨_,r⟩).inv ⟨m,e⟩))
  exact ⟨a,ra,hasRankRaw_unique r (omega_pointer_rank l v s d ra)⟩

theorem unary_step (w : Unary P Q) : rawStep P 0 = some Q := by
  rcases w with ⟨c,e⟩|⟨c,e⟩|⟨c,e⟩ <;> simp only [rawStep,c] <;> simp [e]

theorem unary_part (w : Unary P Q) (r : HasRankRaw P x) :
    ∃ a, HasRankRaw Q a ∧ a ≤ x := by
  rcases w with ⟨c,e⟩|⟨c,e⟩|⟨c,e⟩ <;> cases r <;> simp_all
  · exact ⟨_,by assumption,le_rfl⟩
  · exact ⟨_,by assumption,le_rfl⟩
  · exact ⟨_,by assumption,le_self_add⟩

/-! ## The measure -/

/-- The height of the tree of calls. -/
noncomputable def tall (h : Acc (StepR rawStep) P) : O := h.rank

theorem tall_reach (h : Acc (StepR rawStep) P) (r : Reaches P Q) :
    ∃ k : Acc (StepR rawStep) Q, tall k ≤ tall h := by
  unfold Reaches at r
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨h,le_rfl⟩
  | head st _ ih =>
    obtain ⟨k,l⟩ := ih
    exact ⟨k.inv st,(Acc.rank_lt_of_rel k st).le.trans l⟩

theorem tall_child {m : ℕ} (h : Acc (StepR rawStep) P) (e : rawStep P m = some U)
    (r : Reaches U Q) : ∃ k : Acc (StepR rawStep) Q, tall k < tall h := by
  obtain ⟨k,l⟩ := tall_reach (h.inv ⟨m,e⟩) r
  exact ⟨k,l.trans_lt (Acc.rank_lt_of_rel h ⟨m,e⟩)⟩

/-- The right summand is no taller than the sum. -/
theorem tall_right (u : Valid U) (s : Stable U) (k : Acc (StepR rawStep) (base++D)) :
    ∀ (_ : Valid (base++D)) (_ : Isolated D) (h : Acc (StepR rawStep) (inflate U D)),
      tall k ≤ tall h := by
  generalize eP : base++D = P at k
  induction k generalizing D with
  | intro P hP ih =>
    subst eP
    intro v d h
    unfold tall
    rw [Acc.rank_eq (Acc.intro _ hP)]
    refine Ordinal.iSup_le ?_
    rintro ⟨Q,m,e⟩
    obtain ⟨Z,rfl,e',d'⟩ := lift_call u s v d e
    exact Order.succ_le_of_lt ((ih _ ⟨m,e⟩ rfl (raw_call_valid v e) d' (h.inv ⟨m,e'⟩)).trans_lt
      (Acc.rank_lt_of_rel h ⟨m,e'⟩))

theorem sum_strict (dn : D ≠ []) (r : Reaches (inflate U D) U) :
    ∃ Q m, rawStep (inflate U D) m = some Q ∧ Reaches Q U := by
  rcases reaches_head r with e|⟨m,Q,e,h⟩
  · exfalso
    have := congrArg List.length e
    simp only [inflate,Lift,List.length_append,List.length_map] at this
    exact dn (List.length_eq_zero_iff.mp (by omega))
  · exact ⟨Q,m,e,h⟩

/-- **Recursion on parts.** To prove `C` for every ranked valid tape it is enough to prove it
from its values at the child of a unary call, at both summands of every isolated sum with two
proper summands, and at the body of an ω-pointer tape. -/
theorem parts_induction {C : Pat → Prop}
    (step : ∀ P, Valid P → Ranked P → (∀ Q, Unary P Q → C Q) →
      (∀ U D, P = inflate U D → D ≠ [] → 2 < U.length → Valid U → Stable U →
        Valid (base++D) → Isolated D → C U ∧ C (base++D)) →
      (∀ D, P = omegaPointer D → Valid (base++D) → Stable (base++D) → Isolated D →
        0 < D.length → C (base++D)) → C P)
    (v : Valid P) (r : Ranked P) : C P := by
  suffices main : ∀ (a : O) (n : ℕ) (P : Pat) (_ : Valid P) (h : Acc (StepR rawStep) P),
      tall h = a → P.length = n → C P from
    main _ _ P v ((ranked_iff_acc v).mp r) rfl rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
  rintro P v h rfl rfl
  have rk := (ranked_iff_acc v).mpr h
  refine step P v rk ?_ ?_ ?_
  · intro Q w
    obtain ⟨k,l⟩ := tall_child h (unary_step w) (.refl _)
    exact iha _ l _ Q (raw_call_valid v (unary_step w)) k rfl rfl
  · rintro U D rfl dn two vU s vD d
    refine ⟨?_,?_⟩
    · obtain ⟨Q,m,e,q⟩ := sum_strict dn (sum_reach vU s vD d rk)
      obtain ⟨k,l⟩ := tall_child h e q
      exact iha _ l _ U vU k rfl rfl
    · have k := (ranked_iff_acc vD).mp (erase_ranked vU s vD d rk)
      rcases (tall_right vU s k vD d h).lt_or_eq with l|l
      · exact iha _ l _ _ vD k rfl rfl
      · refine ihn _ ?_ _ vD k l rfl
        simp only [inflate,Lift,List.length_append,List.length_map]
        exact Nat.add_lt_add_right two _
  · rintro D rfl vD s d l
    obtain ⟨Q,m,e,q⟩ := omega_reach vD s d l rk
    obtain ⟨k,l⟩ := tall_child h e q
    exact iha _ l _ _ vD k rfl rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.sum_parts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.omega_part
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.parts_induction
