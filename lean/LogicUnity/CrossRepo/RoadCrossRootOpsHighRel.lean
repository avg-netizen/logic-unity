import LogicUnity.CrossRepo.RoadCrossRootOpsHighRank
import LogicUnity.CrossRepo.RoadCrossRootOpsHighWqo
/-!
# CROSS-ROOT: a relation for all tapes below `C`, and the laws that stop at `C`

* `RelV P Q`: `P = Q`, or a map of rows without the exception `VStep`. Decidable. **`relV_rank`**: monotone for the rank below `C`, rows `V` included.
* **`relV_wqo`**: under the hypothesis `GapTop` it is a well-quasi-order on the tapes below `C`.
* `noV_step`: the pair of `noV_needed` is a case of `VStep`.
* `base_first`, `base_refs`: two laws of the tapes below `C` that fail in the chain bases at 11 and 13 rows.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open Shape (Kd NestL LiftL LiftEmb NoV dep num VStep kdAt pt)
open Nest (Lx)
variable {x y z : O} {P Q N : Pat}

/-- **The relation below `C`**, for tapes with and without rows `V`. -/
def RelV (P Q : Pat) : Prop := P = Q ∨ LiftEmb P Q ∧ ¬ VStep P Q
instance : DecidableRel RelV := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∧ ¬ _))
/-- **Monotone for the rank.** -/
theorem relV_rank (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (l : x < coreBound) (H : RelV P Q) : x ≤ z := by
  rcases H with rfl|⟨H,v⟩
  · exact (hasRankRaw_unique r r').le
  · exact lift_rank_V hP hQ r r' l H v
/-- A cone has no endless way down. -/
theorem no_way (acc : Acc (StepR rawStep) N) : ∀ f : ℕ → Pat, (∀ i, Reaches N (f i)) → (∀ i, Reaches (f i) (f (i+1)) ∧ f i ≠ f (i+1)) → False := by
  induction acc with
  | intro N _ ih =>
    intro f w H
    rcases reach_cases (w 0) with e|⟨c,e,rc⟩
    · rcases reach_cases (e ▸ (H 0).1 : Reaches N (f 1)) with e'|⟨c,e',rc⟩
      · exact (H 0).2 (e.symm.trans e')
      · have up : ∀ i, Reaches c (f (i+1)) := fun i => by
          induction i with
          | zero => exact rc
          | succ i h => exact h.trans (H (i+1)).1
        exact ih c e' (fun i => f (i+1)) up fun i => H (i+1)
    · have up : ∀ i, Reaches c (f i) := fun i => by
        induction i with
        | zero => exact rc
        | succ i h => exact h.trans (H i).1
      exact ih c e f up H
/-- In every sequence of tapes of chain cones a later one reaches an earlier one, or is equal to it. -/
theorem reach_wqo : WellQuasiOrdered fun u v : {P : Pat // InCh P} => Reaches v.1 u.1 := fun f => by
  by_contra! c
  have H : ∀ i j, i < j → Reaches (f i).1 (f j).1 := fun i j l => by
    obtain ⟨N,w,w'⟩ := CNam.cone_two (f i).2 (f j).2
    obtain ⟨hN,_⟩ := rootAt epsilon_jump N
    obtain ⟨_,rN⟩ := hN.ranked
    exact (cone_total (raw_calls_accessible rN) hN w w').resolve_right (c i j l)
  obtain ⟨N,w,_⟩ := CNam.cone_two (f 0).2 (f 0).2
  obtain ⟨hN,_⟩ := rootAt epsilon_jump N
  obtain ⟨_,rN⟩ := hN.ranked
  refine no_way (raw_calls_accessible rN) (fun i => (f i).1) (fun i => ?_) fun i => ⟨H i (i+1) (by omega),fun e => c i (i+1) (by omega) ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl|p
    · exact w
    · exact w.trans (H 0 i p)
  · beta_reduce at e; rw [e]; exact Reaches.refl _
instance : IsPreorder {P : Pat // InCh P} fun u v => Reaches v.1 u.1 where
  refl u := Reaches.refl u.1
  trans _ _ _ a b := b.trans a
/-- **A well-quasi-order below `C`**, rows `V` included, under the tree theorem for labels of type ω+2. -/
theorem relV_wqo (T2 : GapTop) (P : ℕ → Pat) (hP : ∀ i, InCh (P i)) (r : ∀ i, ∃ x < coreBound, HasRankRaw (P i) x) : ∃ i j, i < j ∧ RelV (P i) (P j) := by
  obtain ⟨s,hs⟩ := reach_wqo.exists_monotone_subseq fun i => ⟨P i,hP i⟩
  obtain ⟨i,j,ij,H⟩ := lift_wqo_V T2 (fun i => P (s i)) fun i => hP _
  refine ⟨s i,s j,s.strictMono ij,.inr ⟨H,fun v => ?_⟩⟩
  have w : Reaches (P (s j)) (P (s i)) := hs i j ij.le
  obtain ⟨x,lx,rx⟩ := r (s j)
  obtain ⟨b,y,ry,ly⟩ := cover_lt lx
  obtain ⟨h,m,e,T'⟩ := lift_of ry (hP _) rx ly
  rw [e] at w v
  obtain ⟨g,n,e',T,q⟩ := T'.reach w
  rw [e'] at v
  have q' := Shape.VSt.lx T.nest T'.nest ((Shape.vstep_iff T.nest.tame.good T'.nest.tame.good).mp v)
  rcases q with ⟨rfl,rfl⟩|q
  · obtain ⟨k,k1,kn,_,q⟩ := q'
    rcases q with q|q <;> omega
  · obtain ⟨k,k1,kn,_,q⟩ := q.trans q'
    rcases q with q|q <;> omega
/-- The pair of `noV_needed` is the exception. -/
theorem noV_step : VStep topU topV := by decide +kernel

/-! ## The bases -/

/-- A prefix of a chain base that has more than 8 rows is a tape of rank at least `C`. -/
theorem base_high {n : ℕ} (a : 8 ≤ n) : InCh (Shape.tape Shape.rootKd n) ∧ ∃ x, HasRankRaw (Shape.tape Shape.rootKd n) x ∧ coreBound ≤ x := by
  have pre : ∀ {m n}, m ≤ n → Shape.tape Shape.rootKd m <+: Shape.tape Shape.rootKd n := fun {m n} l => by
    unfold Shape.tape
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [List.range_add,List.map_append]; exact List.prefix_append _ _
  have w : Reaches (family epsStep n) (Shape.tape Shape.rootKd n) := by
    refine reach_pre (rootAt epsilon_jump n).1 ?_ (by simp; omega)
    rw [← famF_eq,Shape.famF_tape]; exact pre (by omega)
  have R := (rootAt epsilon_jump n).1.reached w
  obtain ⟨x,r⟩ := R.ranked
  obtain ⟨y,ly,ry⟩ := reach_rank (reach_pre R (pre a) (by simp)) r
  exact ⟨⟨n,w⟩,x,r,hasRankRaw_unique ry seedTape_rank ▸ ly⟩
/-- **11 rows**: rows 10 and 11 refer to row 9, and the kind of row 10 (`N`) is below that of row 11 (`F`). So the law "among the rows on one row the numbers do not grow" fails. -/
theorem base_first (W : ℕ) : pt Shape.rootKd 10 = 9 ∧ pt Shape.rootKd 11 = 9 ∧ num W Shape.rootKd 10 < num W Shape.rootKd 11 ∧ ¬ Nest.SL (dep Shape.rootKd) (num W Shape.rootKd) 11 := by
  refine ⟨by decide,by decide,Nat.lt_add_of_pos_left (n:=1) (k:=W+1) (by omega),fun H => ?_⟩
  have := H.sib 10 11 (by omega) (by omega) le_rfl (fun r a b => by omega) (by rw [Shape.dep_succ (n:=10) (by decide),Shape.dep_succ (n:=11) (by decide)]; rfl)
  have l : num W Shape.rootKd 10 < num W Shape.rootKd 11 := Nat.lt_add_of_pos_left (n:=1) (k:=W+1) (by omega)
  omega
/-- **13 rows**: row 13 refers to row 11, and row 12 between them refers to row 9. So the references are no tree in preorder. -/
theorem base_refs (W : ℕ) : pt Shape.rootKd 13 = 11 ∧ pt Shape.rootKd 12 = 9 ∧ ¬ Shape.CoreL W Shape.rootKd 13 := by
  refine ⟨by decide,by decide,fun C => ?_⟩
  exact absurd (C.refs 13 11 (by omega) le_rfl (by decide) 12 (by omega) (by omega)) (by decide)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.relV_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.relV_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.noV_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.base_high
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.base_refs
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.base_first
