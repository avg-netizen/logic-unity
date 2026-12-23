import LogicUnity.CrossRepo.DotWitnessReverseAnchoredGaps
import LogicUnity.CrossRepo.RealizeTapePointwiseDiagonal

namespace LogicUnity.CrossRepo.DotWitnessReverseInheritedFloor

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppFiniteCriticalAction
open RealizeTapePointwise RealizeTapeRecognition RealizeRowSolver RealizeFiniteOrbits
open RawBLPWellFormed RawStableCopy
open AppSingleLevelQiEvaluator (finite_gap)
open DotWitnessReverseWideSeam (thin_gap)

def gap (xs : List ℕ) (i : ℕ) := read xs (i+1)-read xs i

private theorem read_mono {xs : List ℕ} (S : xs.Pairwise (·<·))
    {i j : ℕ} (I : i ≤ j) (J : j < xs.length) : read xs i ≤ read xs j := by
  rcases I.eq_or_lt with rfl|L
  · exact le_rfl
  · exact (read_lt S L J).le

/-- Every wide production of an adjacent output pair uses a genuine
earlier positive-position source pair. Its action cannot shrink
that source interval. No assumptions on earlier gap shape are needed. -/
theorem wide_pair {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {j : ℕ} (J : 0 < j) (Top : j+1 < xs.length)
    (Wide : (P.getD (j-1) ([],0)).2≠1) :
    ∃ a b w, 0 < a ∧ a < b ∧ b < j ∧
      actN (read xs (j+1)+1) w (read xs a)=read xs j ∧
      actN (read xs (j+1)+1) w (read xs b)=read xs (j+1) := by
  let k := j-1
  have K : k < P.length := by have := X.length; dsimp [k];omega
  let r := P[k]'K
  have R : RowAt j r := by
    have := X.valid.rows k K
    rwa [show k+1=j by dsimp [k];omega] at this
  have W : r.2≠1 := by simpa only [←show k=j-1 by rfl,List.getD_eq_getElem _ _ K,r] using Wide
  have Width : 2 ≤ r.2 := by have := R.step_pos;omega
  have Len : r.2+3 ≤ r.1.length := by rcases R.step with h|h|h <;> omega
  let s := r.1.length-r.2-2
  let t := r.1.length-r.2-1
  have SI : s < r.1.length := by dsimp [s];omega
  have TI : t < r.1.length := by dsimp [t];omega
  have SI0 : 0 < s := by dsimp [s];omega
  have SJ : s < t := by dsimp [s,t];omega
  have PI : r.1.length-2 < r.1.length := by have := R.nontrivial;omega
  have LT : t < r.1.length-2 := by dsimp [t];have := R.step_pos;omega
  let a := r.1[s]'SI
  let b := r.1[t]'TI
  have TB := List.pairwise_iff_getElem.mp R.increasing
  have A0 : 0 < a := (Nat.zero_le _).trans_lt (TB 0 s (by omega) SI SI0)
  have AB : a < b := TB s t SI TI SJ
  have Own : r.1[r.1.length-2]'PI=j := by
    have E := R.own
    unfold fromEnd at E
    rwa [List.getD_eq_getElem _ _ PI] at E
  have BB : b < j := (TB t _ TI PI LT).trans_eq Own
  have Tail : r.1[r.1.length-1]'(by have := R.nontrivial;omega)=j+1 := by
    have E := R.next
    unfold fromEnd at E
    rwa [List.getD_eq_getElem _ _ (by have := R.nontrivial;omega)] at E
  let z := r.1.map (read xs)
  let N := read xs (j+1)+1
  have Bz : ∀ c∈z, c < N := by
    intro c C
    obtain ⟨i,I,rfl⟩ := List.mem_map.mp C
    exact (read_mono X.sorted (R.entry_le I) Top).trans_lt (Nat.lt_succ_self _)
  obtain ⟨w,_,Acts⟩ := (witness_at Bz r.2).mp (X.rows r (List.getElem_mem K))
  have A := Acts s (by simp [z];dsimp [s];omega)
  have B := Acts t (by simp [z];dsimp [t];omega)
  simp only [z,List.getElem_map] at A B
  have ES : r.1[s+r.2]'(by dsimp [s];omega) = j := by
    calc
      _ = r.1[r.1.length-2]'PI := by congr 1; dsimp [s];omega
      _ = _ := Own
  have ET : r.1[t+r.2]'(by dsimp [t];omega) = j+1 := by
    calc
      _ = r.1[r.1.length-1]'(by have := R.nontrivial;omega) := by congr 1; dsimp [t];omega
      _ = _ := Tail
  exact ⟨a,b,w,A0,AB,BB,A.trans (congrArg (read xs) ES),B.trans (congrArg (read xs) ET)⟩

theorem inherit_wide {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {j : ℕ} (J : 0 < j) (Top : j+1 < xs.length)
    (Wide : (P.getD (j-1) ([],0)).2 ≠ 1) :
    ∃ a, 0 < a ∧ a < j ∧ gap xs a ≤ gap xs j := by
  obtain ⟨a,b,w,A,B,C,S,T⟩ := wide_pair X J Top Wide
  have V : actN (read xs (j+1)+1) w (read xs b) < read xs (j+1)+1 := by rw [T];omega
  have U := finite_gap w (read_lt X.sorted B (by omega)).le V
  rw [S,T] at U
  have L := read_mono X.sorted (Nat.succ_le_of_lt B) (by omega : b < xs.length)
  change read xs (a+1) ≤ read xs b at L
  exact ⟨a,A,B.trans C,by unfold gap;omega⟩

/-- The initial positive-position gap is a lower bound on every
later adjacent gap; later contractions cannot undercut this floor. -/
theorem floor_preserved {P : Pat} {xs : List ℕ} (X : Admitted P xs) :
    ∀ j, 0 < j → j+1 < xs.length → gap xs 1 ≤ gap xs j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j IH =>
    intro J Top
    by_cases B : j=1
    · rw [B]
    · by_cases T : (P.getD (j-1) ([],0)).2=1
      · have M := thin_gap X J Top T
        have Q : j-1+1=j := by omega
        have R := IH (j-1) (by omega) (by omega) (by omega)
        refine R.trans ?_
        unfold gap
        rw [Q]
        omega
      · obtain ⟨a,A,L,F⟩ := inherit_wide X J Top T
        exact (IH a L A (by omega)).trans F

private theorem base_triple {P : Pat} {xs : List ℕ} (X : Admitted P xs) :
    Triple (read xs 0) (read xs 1) (read xs 2) := by
  have M : ([0,1,2],1)∈P := X.valid.starts.sublist.subset (by decide)
  exact X.rows _ M

/-- Every noninitial gap is at least the initial gap. If a later gap
is no larger, the first three points are the exact aligned diagonal.
This is true for arbitrary chart starts, not just zero. -/
theorem small_later_aligns_first {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {j : ℕ} (J : 0 < j) (Top : j+1 < xs.length) (L : gap xs j ≤ gap xs 0) :
    ∃ n, gap xs 0=2^n ∧ 2^(n+1) ∣ read xs 0 := by
  have F := (floor_preserved X j J Top).trans L
  have A := read_lt X.sorted (show 0 < 1 by decide) (by omega : 1 < xs.length)
  have V := read_lt X.sorted (show 1 < 2 by decide) (by omega : 2 < xs.length)
  have T := base_triple X
  have W := RealizeTapeGaps.triple A T
  let d := gap xs 0
  have D : 0 < d := by dsimp [d,gap];omega
  have E1 : read xs 1=read xs 0+d := by dsimp [d,gap];omega
  have E2 : read xs 2=read xs 0+2*d := by
    change read xs 2-read xs 1 ≤ read xs 1-read xs 0 at F
    dsimp [d,gap]
    omega
  rw [E1,E2] at T
  exact (diagonal_iff D).mp T

open DotWitnessReverseAnchoredGaps (Skipped Dense producer anchored_neighbors)

/-- At the inherited floor, every later gap actually sits on a
literal diagonal triple. In a wide producer, equality forces the
source pair to be consecutive with the same minimum gap. -/
theorem minimum_gap_diagonal {P : Pat} {xs : List ℕ} (X : Admitted P xs) :
    ∀ j, 0 < j → j+1 < xs.length → gap xs j=gap xs 0 →
      Triple (read xs j-gap xs 0) (read xs j) (read xs (j+1)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j IH =>
    intro J Top Eq
    let d := gap xs 0
    have D : 0 < d := by
      have T := read_lt X.sorted (show 0 < 1 by decide) (by omega : 1 < xs.length)
      dsimp [d,gap];omega
    have JGap : read xs (j+1)=read xs j+d := by
      have R := read_lt X.sorted (Nat.lt_succ_self j) Top
      change read xs (j+1)-read xs j=d at Eq
      omega
    have G1 : gap xs 1=d := by
      have P := floor_preserved X j J Top
      have U := read_lt X.sorted (show 0<1 by decide) (by omega : 1<xs.length)
      have V := RealizeTapeGaps.triple U (base_triple X)
      have R := read_lt X.sorted (show 1<2 by decide) (by omega : 2<xs.length)
      change read xs 2-read xs 1 ≤ read xs (j+1)-read xs j at P
      change read xs 2-read xs 1=d
      change read xs (j+1)-read xs j=d at Eq
      dsimp [d,gap] at *
      omega
    rcases eq_or_ne j 1 with rfl|DJ
    · have E : read xs 1-gap xs 0=read xs 0 := by
        have T := read_lt X.sorted (show 0 < 1 by decide) (by omega : 1 < xs.length)
        dsimp [gap]
        omega
      rw [E]
      exact base_triple X
    by_cases Thin : (P.getD (j-1) ([],0)).2=1
    · have No : ¬ Skipped P j := by
        intro S
        cases S with
        | here Bad =>
          apply Bad
          unfold DotWitnessReverseAnchoredGaps.Dense producer
          rw [if_pos Thin]
          trivial
        | earlier Bad _ => exact Bad Thin
      obtain ⟨c,C,L,T⟩ := anchored_neighbors X j J Top No
      have F := floor_preserved X (j-1) (by omega) (by omega)
      have G := RealizeTapeGaps.triple L T
      rw [G1] at F
      unfold gap at F
      rw [show j-1+1=j by omega] at F
      change d ≤ read xs j-read xs (j-1) at F
      have E : c=read xs j-d := by omega
      rwa [E] at T
    · obtain ⟨a,b,w,PA,AB,BJ,S,T⟩ := wide_pair X J Top Thin
      let N := read xs (j+1)+1
      have VB : actN N w (read xs b) < N := by rw [T]; exact Nat.lt_succ_self _
      have L := read_lt X.sorted AB (show b < xs.length by omega)
      have U := finite_gap w L.le VB
      rw [S,T,JGap] at U
      have U' : read xs b-read xs a ≤ d := by omega
      have Fa := floor_preserved X a PA (by omega)
      rw [G1] at Fa
      change d ≤ read xs (a+1)-read xs a at Fa
      have E : b=a+1 := by
        by_contra! NE
        have Flt := read_lt X.sorted (show a+1 < b by omega) (show b < xs.length by omega)
        omega
      have Ea : gap xs a=gap xs 0 := by
        rw [E] at U'
        exact le_antisymm U' Fa
      have AT := IH a (AB.trans BJ) PA (by omega) Ea
      have P := read_mono X.sorted (show 1≤a by omega) (show a < xs.length by omega)
      have Pa : d ≤ read xs a := by dsimp [d,gap];omega
      have Less : read xs a-d < read xs a := by omega
      have BN : read xs b < N := lt_trans (read_lt X.sorted (show b < j+1 by omega) Top) (Nat.lt_succ_self _)
      have AT' : Triple (read xs a-d) (read xs a) (read xs b) := by rw [E]; exact AT
      have TB := AT'.transport (f:=w) Less L BN VB
      rw [S,T] at TB
      have MA := (actN_mono N w L.le).trans_lt VB
      have R : actN N w (read xs a-d) < actN N w (read xs a) :=
        actN_strict_active Less ((actN_mono N w (Nat.sub_le _ _)).trans_lt MA)
      have C := RealizeTapeGaps.triple (R.trans_eq S) TB
      have Lower := finite_gap w (Nat.sub_le (read xs a) d) MA
      rw [S] at Lower
      have E' : actN N w (read xs a-d)=read xs j-d := by omega
      rwa [E'] at TB

#print axioms minimum_gap_diagonal
#print axioms inherit_wide
#print axioms floor_preserved
#print axioms small_later_aligns_first

end LogicUnity.CrossRepo.DotWitnessReverseInheritedFloor
