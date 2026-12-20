import LogicUnity.CrossRepo.RealizeTapeCostLine

/-!
# A finite record that recovers the path key at every larger level

Besides the unlabelled tape store just the last word. Both the input
capacity and that word are checked without consulting the source table.
-/

namespace LogicUnity.CrossRepo.RealizeTapeCost
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed RawCallOrder
open Proofs.III25 AppDyadicCritical AppFiniteCriticalAction AppFiniteSourceSupply
open AppFiniteLimitTransport AppSingleLevelPathBudget RealizeFiniteOrbits
open RealizeAdmittedChart RealizeTapeRecognition RealizeTapeMinimum
open AppMixedSuffix (valid_bounded)
set_option linter.unusedSectionVars false
variable {K N c m n t x y u : ℕ} {P Q : Pat} {xs : List ℕ} {w : LTerm}

def endCheck (K : ℕ) (P : Pat) (xs : List ℕ) (w : LTerm) : Bool :=
  match P.getLast? with
  | none => false
  | some r => RealizeRowSolver.check K w (r.1.map (read xs)) r.2

theorem end_iff :
    endCheck K P xs w = true ↔
      ∃ r, P.getLast? = some r ∧ AppFiniteSourceSupply.Row K w (r.1.map (read xs)) r.2 := by
  cases h : P.getLast? with
  | none => simp [endCheck,h]
  | some r => simp [endCheck,h,RealizeRowSolver.check_iff]

def input (m : ℕ) (xs : List ℕ) :=
  testLine (read xs 0) (read xs 1) m (read xs 2)

def price (t : ℕ) (w : LTerm) := 2^t + depth t w

structure Record (m : ℕ) (P : Pat) (xs : List ℕ) (w : LTerm) : Prop where
  fits : Admitted P xs
  starts : input m xs = true
  ends : endCheck (last xs+1) P xs w = true

theorem record_of_chart (C : Chart K m P) : Record m P (listOf C) C.word := by
  have a := C.valid.base_len
  refine ⟨admitted C,?_,?_⟩
  · rw [input,read_listOf C 0 (by omega),read_listOf C 1 (by omega),
      read_listOf C 2 (by omega),line_iff (K:=K)]
    · exact C.lined
    · exact (C.good.le (by omega) le_rfl).trans_lt C.good.active
  · obtain ⟨r,e,u⟩ := C.rows.last C.last
    apply end_iff.mpr
    refine ⟨r,e,?_⟩
    have h := valid_bounded C.valid r (List.mem_of_getLast? e)
    rw [list_top,show r.1.map (read (listOf C)) = r.1.map C.theta from
      List.map_congr_left fun i hi => read_listOf C i (h i hi)]
    have lo : ∀ y ∈ r.1.map C.theta, y ≤ C.top := by
      intro y hy
      obtain ⟨i,l,rfl⟩ := List.mem_map.mp hy
      exact C.good.le (h _ l) le_rfl
    exact (row_stable (fun _ l => (lo _ l).trans_lt C.good.active)
      (fun _ l => Nat.lt_succ_of_le (lo _ l)) C.word r.2).mp u

theorem replace_last {θ : ℕ → ℕ} {ws : List LTerm} {r : Raw.Row × ℕ}
    (s : Rows K θ P ws) (e : P.getLast? = some r)
    (u : AppFiniteSourceSupply.Row K w (r.1.map θ) r.2) :
    ∃ vs, Rows K θ P vs ∧ vs.getLast? = some w := by
  obtain ⟨Y,rfl⟩ := List.getLast?_eq_some_iff.mp e
  exact ⟨_,s.split.1.append (.cons u .nil),List.getLast?_concat ..⟩

theorem Record.chart (r : Record m P xs w) (b : last xs < K) :
    ∃ C : Chart K m P, C.theta = read xs ∧ C.top = last xs ∧
      C.word = w ∧ C.key = price (last xs) w := by
  obtain ⟨D,u,v⟩ := to_chart r.fits b
  have a := D.valid.base_len
  have t : Lined K (D.theta 0) m (D.theta 1) (D.theta 2) := by
    rw [←line_iff (D.good.le (show 2 ≤ P.length+1 by omega) le_rfl |>.trans_lt D.good.active),u]
    exact r.starts
  obtain ⟨z,e,l⟩ := end_iff.mp r.ends
  rw [←u] at l
  have h := valid_bounded D.valid z (List.mem_of_getLast? e)
  have lo : ∀ y ∈ z.1.map D.theta, y ≤ last xs := by
    intro y hy
    obtain ⟨i,g,rfl⟩ := List.mem_map.mp hy
    exact (D.good.le (h _ g) le_rfl).trans_eq v
  have q := (row_stable (fun _ p => Nat.lt_succ_of_le (lo _ p))
    (fun _ p => (lo _ p).trans_lt b) w z.2).mp l
  obtain ⟨vs,bv,d⟩ := replace_last D.rows e q
  let C : Chart K m P := ⟨D.valid,D.theta,D.good,vs,bv,w,d,t⟩
  exact ⟨C,u,v,rfl,congrArg (fun n => price n w) v⟩

theorem Record.replica (r : Record m P xs w) :
    ∃ v ∈ RealizeRowSolver.choices (last xs+1),
      Record m P xs v ∧ price (last xs) w = price (last xs) v := by
  obtain ⟨v,a,e⟩ := RealizeRowSolver.replica (last xs+1) w
  refine ⟨v,a,⟨r.fits,r.starts,?_⟩,by rw [price,price,depth_eq e]⟩
  have h := r.ends
  unfold endCheck at h ⊢
  cases b : P.getLast? <;> rw [b] at h
  · exact h
  · simpa only [RealizeRowSolver.check_eq e] using h


end LogicUnity.CrossRepo.RealizeTapeCost

#print axioms LogicUnity.CrossRepo.RealizeTapeCost.end_iff
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.record_of_chart
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.replace_last
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.Record.chart
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.Record.replica

