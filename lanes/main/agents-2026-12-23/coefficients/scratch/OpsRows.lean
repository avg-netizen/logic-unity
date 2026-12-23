import LogicUnity.CrossRepo.RoadCrossRootOpsNoteRun
import LogicUnity.CrossRepo.RoadCrossRootUniqFar

/-!
# CROSS-ROOT: the least number of rows at every rank below ε_(ω^ω) in a chain cone

* **`prefix_least`**: in the cone of a root, a proper prefix `A` of the root (at least two rows) has at most as many rows as every tape of the cone whose rank is at least that of `A`.
* `rowsT t`: a number computed from a term `t`. **`rows_least`**: for `t < ε_(ω^ω)` every tape of rank `t` in the cone of a chain root `family T n` has at least `rowsT t` rows; `rows_met`: a tape of this rank with exactly `rowsT t` rows is in the cone.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Tm
variable {P Q A N : Pat} {a b x y : O} {n : ℕ} {T : ℕ → Pat} {F : O → O}

/-- **A proper prefix is no longer than any tape of the cone of at least its rank.** -/
theorem prefix_least (h : Root P) (w : Reaches P Q) (pre : A <+: P) (ne : A ≠ P) (two : 2 ≤ A.length)
    (ra : HasRankRaw A a) (rq : HasRankRaw Q x) (le : a ≤ x) : A.length ≤ Q.length := by
  rcases le.lt_or_eq with l|rfl
  · exact (keep h w pre ra rq l).length_le
  obtain ⟨xs,hx⟩ := reach_walk w
  induction xs generalizing P with
  | nil =>
    obtain rfl : P = Q := Option.some.inj hx
    exact absurd ((prefix_lt h rq ra pre two).2 ne) (lt_irrefl _)
  | cons i xs ih =>
    obtain ⟨c,e,f⟩ := Option.bind_eq_some_iff.mp hx
    have wc : Reaches c Q := walk_reach f
    have hc := h.child e
    obtain ⟨y,ry⟩ := hc.ranked
    obtain ⟨z,lz,rz⟩ := reach_rank wc ry
    obtain rfl := hasRankRaw_unique rq rz
    have dp : A <+: P.dropLast := List.prefix_of_prefix_length_le pre (List.dropLast_prefix _) (by
      have l : A.length < P.length := lt_of_le_of_ne pre.length_le fun g => ne (pre.eq_of_length g)
      rw [List.length_dropLast]; omega)
    have pc : A <+: c := dp.trans (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨_,e⟩)
    by_cases q : A = c
    · exact q ▸ flat_len wc hc ry (by subst q; exact hasRankRaw_unique ry ra ▸ rq)
    · exact ih hc wc pc q f

/-- The same for every root from which the longer tape is reached. -/
theorem prefix_floor (h : Root N) (w : Reaches N P) (pre : A <+: P) (ne : A ≠ P) (two : 2 ≤ A.length) (ra : HasRankRaw A a)
    (u : Reaches N Q) (rq : HasRankRaw Q a) : A.length ≤ Q.length := by
  have hP := h.reached w
  obtain ⟨y,ry⟩ := hP.ranked
  obtain ⟨z,rz⟩ := h.ranked
  exact prefix_least hP (cone_chain (raw_calls_accessible rz) h u w rq ry ((prefix_lt hP ry ra pre two).2 ne)) pre ne two ra rq le_rfl

/-! ## The number of rows for a rank -/

/-- **The number of rows for a term**: two, and for every term `ω^e` of the sum one more than the literal block of rank `ω^e`. -/
def rowsT : Tm → ℕ
  | .z => 2
  | .pw e r => rowsT r+1+(pTape e).length
  | .ep f r => rowsT r+1+(pTape (.ep f .z)).length

theorem sum_push (X : Pat) (ds : Digits) : (sumRows (push X ds)).length = (sumRows ds).length+1+X.length := by
  have cat : ∀ k ds, (sumRows ((X,k)::ds)).length = k*(1+X.length)+(sumRows ds).length := by
    intro k ds
    simp only [sumRows,Above.stack,List.length_append,RawTransientClosure.copies_len]; simp [Above.leaf,Nat.mul_comm,RawFrozenSuffixCopy.Lift]
  cases ds with
  | nil => rw [Tm.push,cat]; simp only [sumRows,List.length_nil]; omega
  | cons p ds =>
    obtain ⟨Y,k⟩ := p
    rw [Tm.push]
    split_ifs with e
    · subst e; rw [cat,cat,Nat.succ_mul]; omega
    · rw [cat]; omega

/-- The literal tape of a term. -/
def sumT (t : Tm) : Pat := base++sumRows (digs t)
theorem sumT_len : ∀ t, (sumT t).length = rowsT t
  | .z => rfl
  | .pw e r => by
    have := sumT_len r
    simp only [sumT,digs,rowsT,List.length_append,sum_push] at this ⊢; omega
  | .ep f r => by
    have := sumT_len r
    simp only [sumT,digs,rowsT,List.length_append,sum_push] at this ⊢; omega

variable {t : Tm}
theorem sumT_rank (h : Nf t) (l : val t < powerLimit) : HasRankRaw (sumT t) (val t) := (digs_fits h l).1.body.rank

/-- The literal tape is a proper prefix of a tape of the cone. -/
theorem sumT_room (g : Jumps T F) (n : ℕ) (h : Nf t) (l : val t < powerLimit) :
    ∃ P, Reaches (family T n) P ∧ sumT t <+: P ∧ sumT t ≠ P := by
  obtain ⟨V,r,p,s⟩ := (digs_fits h l).1.room factor_block
  refine ⟨base++V,(reach_pre (rootAt g n).1 ((List.prefix_append_right_inj _).mpr (List.prefix_append ..)) (by simp; omega)).trans r,
    (List.prefix_append_right_inj _).mpr p,fun e => ?_⟩
  rw [List.append_cancel_left e] at s; exact lt_irrefl _ s

/-- **The bound is met** in the cone of every chain root. -/
theorem rows_met (g : Jumps T F) (n : ℕ) (h : Nf t) (l : val t < powerLimit) :
    Reaches (family T n) (sumT t) ∧ HasRankRaw (sumT t) (val t) ∧ (sumT t).length = rowsT t := by
  obtain ⟨P,r,p,_⟩ := sumT_room g n h l
  exact ⟨r.trans (reach_pre ((rootAt g n).1.reached r) p (by simp [sumT,base])),sumT_rank h l,sumT_len t⟩

/-- **The least number of rows**: every tape of rank `t < ε_(ω^ω)` in a chain cone has at least `rowsT t` rows. -/
theorem rows_least (g : Jumps T F) {n : ℕ} (h : Nf t) (l : val t < powerLimit) (u : Reaches (family T n) P) (r : HasRankRaw P (val t)) :
    rowsT t ≤ P.length := by
  obtain ⟨V,w,p,ne⟩ := sumT_room g n h l
  rw [← sumT_len]
  exact prefix_floor (rootAt g n).1 w p ne (by simp [sumT,base]) (sumT_rank h l) u r
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.prefix_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rows_met
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rows_least
