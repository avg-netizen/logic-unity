import LogicUnity.CrossRepo.RoadCrossRootUniqBack
import LogicUnity.CrossRepo.RoadCrossRootUniqImage
import LogicUnity.CrossRepo.RoadCrossRootOpsRun
/-!
# CROSS-ROOT: tapes shorter than the recursive class, with a tape of the class at the same rank

`joint_gap` and `shorter_outside` compare a short tape with every tape of the recursive class of its rank, and do not say that there is one.
Here the class has a tape at each of the ranks used.

* **`gap_empty`**: the statement of `joint_gap` holds already for the tape `stem` of rank 1, because no tape of the class has rank 1
  (`class_not_one`). So `joint_gap` alone does not say that the saving has no bound.
* `class_eps`: every `ε_n` is the rank of a tape of the class.
* **`class_least`**: for `f < ω^ω` the tape `stem ++ tapeS (.low f)` is in the class, has rank `ε_f`, and no tape of the class of this rank is
  shorter. So the numbers in `half_nat`, `gap_unbounded`, `eps_joint`, `digit_joint` and `seed_joint` are lengths of shortest tapes of the class.
* **`shorter_both`**: for `m > 0` a tape of rank `ε_(2m)` with `2m+7` rows outside the class, and one in the class with `4m+6` rows,
  the least number there.
* **`joint_gap_both`**, `joint_gap_least`: for every `n` a rank at which both classes have tapes and one of `OrdZ` is at least `n` rows
  shorter than every (than a shortest) tape of the recursive class. So the saving has no bound.

It is not said that the short tapes are shortest among all tapes.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawFrozenSuffixCopy RawIsolatedProduct
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- No tape of the recursive class has rank 1: all its ranks are epsilon numbers. -/
theorem class_not_one {Q : Pat} (h : TreeIn Q) : ¬ HasRankRaw Q 1 := fun r => by
  obtain ⟨D,_,_,e⟩ := class_ranks.mp ⟨Q,h,r⟩
  have k := D.rank_eps
  rw [e,opow_one] at k
  exact one_lt_omega0.ne' k

/-- The statement of `joint_gap` as it stands holds already because of the tape `stem` of rank 1, for which the last clause is empty. -/
theorem gap_empty (n : ℕ) : ∃ (P : Pat) (x : O), OrdZ P ∧ Stable P ∧ HasRankRaw P x ∧
    ∀ Q, TreeIn Q → HasRankRaw Q x → P.length+n ≤ Q.length := by
  refine ⟨stem,1,?_,?_,small_ranks.1,fun Q h r => absurd r (class_not_one h)⟩
  · have h : ((askF 8 stem).bind id).isSome = true := by decide +kernel
    cases e : askF 8 stem with
    | none => rw [e] at h; exact absurd h (by simp)
    | some u => cases u with
      | none => rw [e] at h; exact absurd h (by simp)
      | some t => exact ordL_iff.mp (askF_in 8 e)
  · exact leaf_body.stable

/-- Every `ε_n` is the rank of a tape of the recursive class. -/
theorem class_eps (n : ℕ) : ∃ Q, TreeIn Q ∧ HasRankRaw Q (ε_ (n:O)) := by
  have rp : (NONote.ofNat n).repr = ((n : ℕ):O) := nat_repr _
  exact class_ranks.mpr ⟨.low (NONote.ofNat n),trivial,.inl (by rw [rp]; exact nat_low _),by change ε_ (NONote.ofNat n).repr = _; rw [rp]⟩

/-- **The short tape of a small description is a shortest tape of the class at its rank.** -/
theorem class_least {f : NONote} (l : f.repr < (ω:O)^(ω:O)) : TreeIn (stem++tapeS (.low f)) ∧
    HasRankRaw (stem++tapeS (.low f)) (ε_ f.repr) ∧
    ∀ Q, TreeIn Q → HasRankRaw Q (ε_ f.repr) → (stem++tapeS (.low f)).length ≤ Q.length := by
  obtain ⟨b,r,_⟩ := tapeS_least (D:=.low f) trivial (.inl l)
  exact ⟨⟨_,rfl,b⟩,r.block.rank,fun Q h k => class_floor l h k⟩

/-- **Tapes outside the class can be shorter**, with a tape of the class at the same rank: `2m+7` rows outside, at least `4m+6` inside,
and `4m+6` occurs. -/
theorem shorter_both {m : ℕ} (hm : 0 < m) : ∃ P Q : Pat,
    (Valid P ∧ HasRankRaw P (ε_ ((2*m : ℕ):O)) ∧ P.length = 2*m+7 ∧ ¬ TreeIn P) ∧
    (TreeIn Q ∧ HasRankRaw Q (ε_ ((2*m : ℕ):O)) ∧ Q.length = 4*m+6) ∧
    ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ ((2*m : ℕ):O)) → 4*m+6 ≤ Q'.length := by
  obtain ⟨P,v,_,r,e,o⟩ := half_not_class hm
  have rp : (NONote.ofNat (2*m)).repr = ((2*m : ℕ):O) := nat_repr _
  have c := class_least (f:=NONote.ofNat (2*m)) (by rw [rp]; exact nat_low _)
  rw [(half_nat hm).2,rp] at c
  exact ⟨P,_,⟨v,r,e,o⟩,⟨c.1,c.2.1,(half_nat hm).2⟩,c.2.2⟩

/-- **The statement meant by `joint_gap`**: at some rank both classes have tapes, and one of `OrdZ` is at least `n` rows shorter than all of
the recursive class. -/
theorem joint_gap_both (n : ℕ) : ∃ (P Q : Pat) (x : O), OrdZ P ∧ Stable P ∧ HasRankRaw P x ∧ TreeIn Q ∧ HasRankRaw Q x ∧
    ∀ Q, TreeIn Q → HasRankRaw Q x → P.length+n ≤ Q.length := by
  obtain ⟨⟨P,o,s,r,e,_⟩,f⟩ := eps_joint (n:=2*(n+1)) (m:=n+1) (Nat.succ_pos n) (by omega)
  obtain ⟨Q,q,rq⟩ := class_eps (2*(n+1))
  exact ⟨P,Q,_,o,s,r,q,rq,fun Q' h h' => by have := f Q' h h'; omega⟩

/-- The same with a shortest tape `Q` of the class. -/
theorem joint_gap_least (n : ℕ) : ∃ (P Q : Pat) (x : O), OrdZ P ∧ Stable P ∧ HasRankRaw P x ∧ ¬ TreeIn P ∧ TreeIn Q ∧ HasRankRaw Q x ∧
    (∀ Q', TreeIn Q' → HasRankRaw Q' x → Q.length ≤ Q'.length) ∧ P.length+n ≤ Q.length := by
  obtain ⟨P,Q,x,o,s,r,q,rq,f⟩ := joint_gap_both (n+1)
  classical
  have ex : ∃ k, ∃ Q, TreeIn Q ∧ HasRankRaw Q x ∧ Q.length = k := ⟨_,Q,q,rq,rfl⟩
  obtain ⟨M,m,rm,e⟩ := Nat.find_spec ex
  exact ⟨P,M,x,o,s,r,fun h => by have := f P h r; omega,m,rm,fun Q' h h' => e ▸ Nat.find_min' ex ⟨Q',h,h',rfl⟩,by have := f M m rm; omega⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
