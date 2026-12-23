import LogicUnity.CrossRepo.RoadCrossRootBasesTame

/-!
# The comparison at the root `limR`

* `Below`: the seven families of tapes below `limR`; `limR_below`: there are no others.
* **`below_rank`**: the rank of such a tape is the number of its rows of the forms `(0,1,2,n,n+1)/2` and `(n,n+1,n+2)/1` (`marks`).
* **`limR_compare`**: counting these rows at the two ends orders all names of `limR` as their ranks. `marks_not_rank`: this is not so for all tapes.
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
open Count
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
open Notation (pathOf number path_number number_path)
namespace Unst

variable {P Q R U V X Y H : Pat} {a b x y : O} {i j k l m n N : ℕ} {xs ys zs us vs : List ℕ}

/-! ## The root `limR`: what decides instead of the rows -/

/-- A row that counts: `(0,1,2,n,n+1)/2`, or `(n,n+1,n+2)/1` from row 3 on. -/
def markB (r : Row × ℕ) : Bool := decide (r.1.length = 5 ∧ r.1.take 3 = [0,1,2]) || decide (r.1.length = 3 ∧ 3 ≤ r.1.headD 0)
/-- The number of rows that count. -/
def marks (P : Pat) : ℕ := P.countP markB
theorem marks_append : marks (P++Q) = marks P+marks Q := List.countP_append
theorem mark_s (n : ℕ) : markB (sR n) = true := by simp [markB]
theorem mark_k (h : 3 ≤ n) : markB (kR n) = true := by simp [markB,h]
theorem mark_r (n : ℕ) : markB (rR n) = false := by simp [markB]
theorem mark_a (n : ℕ) : markB (aR n) = false := by simp [markB]
theorem mark_b (n : ℕ) : markB (bR n) = false := by simp [markB]
theorem marks_a (X : Pat) (n : ℕ) : marks (X++[aR n]) = marks X := by rw [marks_append]; simp [marks,mark_a]
theorem marks_raw : ∀ k, marks (rawT k) = 2*k
  | 0 => by decide
  | k+1 => by
    rw [rawT,marks_append,marks_raw k,marks]
    simp only [List.countP_cons,List.countP_nil,mark_s,mark_k (n:=3*k+3) (by omega),mark_r]; simp; omega
theorem marks_com : ∀ k, marks (comT k) = 2*k
  | 0 => by decide
  | k+1 => by
    rw [comT,marks_append,marks_com k,marks]
    simp only [List.countP_cons,List.countP_nil,mark_s,mark_k (n:=4*k+3) (by omega),mark_a,mark_b]; simp; omega
/-- The tapes below the root. -/
inductive Below : Pat → Prop
  | raw (k : ℕ) : Below (rawT k)
  | rawK (k : ℕ) : Below (rawT k++[sR (3*k+3)]++[kR (3*k+3)])
  | com (k : ℕ) : Below (comT k)
  | comS (k : ℕ) : Below (comT k++[sR (4*k+3)])
  | comSS (k : ℕ) : Below (comT k++[sR (4*k+3)]++[sR (4*k+4)])
  | comK (k : ℕ) : Below (comT k++[sR (4*k+3)]++[kR (4*k+3)])
  | comA (k : ℕ) : Below (comT k++[sR (4*k+3)]++[kR (4*k+3)]++[aR (4*k+3)])
theorem move_raw (k : ℕ) : Raw.case (rawT k++[sR (3*k+3)]++[kR (3*k+3)]) = .M ∧ M (rawT k++[sR (3*k+3)]++[kR (3*k+3)]) = some (comT k++[sR (4*k+3)]++[sR (4*k+4)]) := by
  have l := rawT_len k
  obtain ⟨c,q⟩ := case_kR (P:=rawT k) (n:=3*k+3) (by omega) (by omega)
  refine ⟨c,?_⟩
  unfold M
  rw [q,Option.map_some]
  have := completed_blocks k
  simp only [List.append_assoc] at this ⊢
  exact congrArg some this
theorem move_com (k : ℕ) : Raw.case (comT k++[sR (4*k+3)]++[kR (4*k+3)]) = .M ∧ M (comT k++[sR (4*k+3)]++[kR (4*k+3)]) = some (comT k++[sR (4*k+3)]++[sR (4*k+4)]) := by
  have l := comT_len k
  have st := completed_stable (rawT_two k)
  rw [completed_blocks] at st
  obtain ⟨c,q⟩ := case_kR (P:=comT k) (n:=4*k+3) (by omega) (by omega)
  refine ⟨c,?_⟩
  unfold M
  rw [q,Option.map_some]
  rw [show comT k++[sR (4*k+3)]++[sR (4*k+3+1)] = comT k++[sR (4*k+3),sR (4*k+4)] by simp]
  exact congrArg some (completed_id st) |>.trans (by simp)
/-- One call from a tape of the list: the kind and the result. -/
theorem below_call (h : Below P) : P = base ∨
    (Raw.case P = .del ∧ Below P.dropLast ∧ marks P.dropLast = marks P) ∨
    (Raw.case P = .successor ∧ Below P.dropLast ∧ marks P.dropLast+1 = marks P) ∨
    (Raw.case P = .M ∧ ∃ Q, M P = some Q ∧ Below Q ∧ marks Q = marks P) := by
  have s0 : ∀ k, marks (comT k++[sR (4*k+3)]) = 2*k+1 := fun k => by rw [marks_append,marks_com]; simp only [marks,List.countP_cons,List.countP_nil,mark_s]; simp
  have ss : ∀ k, marks (comT k++[sR (4*k+3)]++[sR (4*k+4)]) = 2*k+2 := fun k => by rw [marks_append,s0]; simp only [marks,List.countP_cons,List.countP_nil,mark_s]; simp
  have sk : ∀ k, marks (comT k++[sR (4*k+3)]++[kR (4*k+3)]) = 2*k+2 := fun k => by rw [marks_append,s0]; simp only [marks,List.countP_cons,List.countP_nil,mark_k (n:=4*k+3) (by omega)]; simp
  have rk : ∀ k, marks (rawT k++[sR (3*k+3)]++[kR (3*k+3)]) = 2*k+2 := fun k => by
    rw [marks_append,marks_append,marks_raw]; simp only [marks,List.countP_cons,List.countP_nil,mark_s,mark_k (n:=3*k+3) (by omega)]; simp
  cases h with
  | raw k =>
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      have l := rawT_len k
      have b := rawT_base k
      have e : rawT (k+1) = rawT k++[sR (3*k+3)]++[kR (3*k+3)]++[rR (3*k+3)] := by simp [rawT]
      refine .inr (.inl ⟨?_,?_,?_⟩)
      · rw [e]; exact case_rR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)
      · rw [e,List.dropLast_concat]; exact .rawK k
      · rw [marks_raw,e,List.dropLast_concat,rk]; omega
  | rawK k => exact .inr (.inr (.inr ⟨(move_raw k).1,_,(move_raw k).2,.comSS k,by rw [ss,rk]⟩))
  | com k =>
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      have l := comT_len k
      have e : comT (k+1) = comT k++[sR (4*k+3)]++[kR (4*k+3)]++[aR (4*k+3)]++[bR (4*k+3)] := by simp [comT]
      have e' : comT (k+1) = comT k++[sR (4*k+3)]++[kR (4*k+3),aR (4*k+3)]++[bR (4*k+3)] := by simp [comT]
      refine .inr (.inl ⟨?_,?_,?_⟩)
      · rw [e']; exact case_bR (by omega) (by omega)
      · rw [e,List.dropLast_concat]; exact .comA k
      · rw [marks_com,e,List.dropLast_concat,marks_a,sk]; omega
  | comS k =>
    have l := comT_len k
    exact .inr (.inr (.inl ⟨case_sR (comT_base k) (by omega),by rw [List.dropLast_concat]; exact .com k,by rw [List.dropLast_concat,marks_com,s0]⟩))
  | comSS k =>
    have l := comT_len k
    exact .inr (.inr (.inl ⟨case_sR ((comT_base k).trans (List.prefix_append ..)) (by rw [List.length_append,List.length_singleton]; omega),by rw [List.dropLast_concat]; exact .comS k,
      by rw [List.dropLast_concat,s0,ss]⟩))
  | comK k => exact .inr (.inr (.inr ⟨(move_com k).1,_,(move_com k).2,.comSS k,by rw [ss,sk]⟩))
  | comA k =>
    have l := comT_len k
    refine .inr (.inl ⟨case_aR ((comT_base k).trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega),
      by rw [List.dropLast_concat]; exact .comK k,?_⟩)
    rw [List.dropLast_concat,marks_a]
theorem Below.step (h : Below P) (e : rawStep P i = some Q) : Below Q := by
  rcases below_call h with rfl|⟨c,b,_⟩|⟨c,b,_⟩|⟨c,R,m,b,_⟩
  · simp [rawStep,show Raw.case base = .zero from rfl] at e
  · simp [rawStep,c] at e; exact e.2 ▸ b
  · simp [rawStep,c] at e; exact e.2 ▸ b
  · simp [rawStep,c,m] at e; exact e.2 ▸ b
theorem limR_below (w : Reaches limR Q) : Q = limR ∨ Below Q := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl rfl
  | head e _ ih =>
    obtain ⟨i,e⟩ := e
    rcases ih with rfl|h
    · rw [limR_call] at e; exact .inr (Option.some.inj e ▸ .raw _)
    · exact .inr (h.step e)
/-- **Below `limR` the rank is the number of rows that count**, whatever the number of rows is. -/
theorem below_rank (r : HasRankRaw P a) (h : Below P) : a = (marks P : O) := by
  induction r with
  | zero c =>
    rcases below_call h with rfl|⟨d,_⟩|⟨d,_⟩|⟨d,_⟩
    · simp [show marks base = 0 by decide]
    all_goals rw [c] at d; cases d
  | del c _ ih =>
    rcases below_call h with rfl|⟨d,b,m⟩|⟨d,_⟩|⟨d,_⟩
    · cases c
    · rw [ih b,m]
    all_goals rw [c] at d; cases d
  | succ c _ ih =>
    rcases below_call h with rfl|⟨d,_⟩|⟨d,b,m⟩|⟨d,_⟩
    · cases c
    · rw [c] at d; cases d
    · rw [ih b,← m]; push_cast; rfl
    · rw [c] at d; cases d
  | lim _ _ c _ _ _ =>
    rcases below_call h with rfl|⟨d,_⟩|⟨d,_⟩|⟨d,_⟩
    · cases c
    all_goals rw [c] at d; cases d
  | trans c m _ ih =>
    rcases below_call h with rfl|⟨d,_⟩|⟨d,_⟩|⟨_,Q,m',b,e⟩
    · cases c
    · rw [c] at d; cases d
    · rw [c] at d; cases d
    · obtain rfl := Option.some.inj (m'.symm.trans m)
      rw [ih b,e]
/-- The value of an address of `limR`: the rows that count, less the last one. -/
theorem limR_value (n : Names limR xs a) : ∃ T, RawCallOrder.walk rawStep limR xs = some T ∧ 1 ≤ marks T ∧ a = ((marks T-1 : ℕ) : O) := by
  obtain ⟨T,w,c,r⟩ := n
  refine ⟨T,w,?_⟩
  rcases limR_below (walk_reaches w) with rfl|h
  · exact absurd c (by decide +kernel)
  rcases below_call h with rfl|⟨d,_⟩|⟨_,b,m⟩|⟨d,_⟩
  · cases c
  · rw [c] at d; cases d
  · exact ⟨by omega,by rw [below_rank r b]; congr 1; omega⟩
  · rw [c] at d; cases d
/-- The comparison for `limR`: count at the two ends. -/
def countEarlier (P : Pat) (xs ys : List ℕ) : Bool := decide (marks ((RawCallOrder.walk rawStep P xs).getD []) < marks ((RawCallOrder.walk rawStep P ys).getD []))
/-- **The comparison that is right at `limR`**, where the scan of A-R2022 is wrong (`stable_needed`): the number of the rows `(0,1,2,n,n+1)/2` and `(n,n+1,n+2)/1` decides, not the number of all rows. -/
theorem limR_compare (n : Names limR xs a) (m : Names limR ys b) : countEarlier limR xs ys = true ↔ a < b := by
  obtain ⟨T,w,t1,rfl⟩ := limR_value n
  obtain ⟨U,u,u1,rfl⟩ := limR_value m
  rw [countEarlier,w,u,Option.getD_some,Option.getD_some,decide_eq_true_eq,Nat.cast_lt]
  omega
/-- It is not a comparison for all roots: `lowP` has rank 8 and another number of rows that count. -/
theorem marks_not_rank : HasRankRaw lowP ((8 : ℕ) : O) ∧ marks lowP ≠ 8 := ⟨completed_lower.2.2.1,by decide⟩

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
