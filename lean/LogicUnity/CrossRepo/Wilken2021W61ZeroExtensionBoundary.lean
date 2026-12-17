import LogicUnity.CrossRepo.Wilken2021W52TrackingChain

namespace LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain

noncomputable section

def zeroChain : IndexChain := ⟨[[0]],by simp,by simp⟩

private theorem zero_seg : upsilonSeg (0:O)=(0,0) :=
  upsilonSeg_eq_zero_iff.2 (zero_lt_one.trans (by rw [upsilon_one]; exact lt_infOp (.inl rfl)))

theorem zero_regular : KappaNuUpsilon zeroChain := by
  refine ⟨by simp [zeroChain,NuRegularRows],?_,?_,?_⟩
  · have seg : (initialSegment zeroChain.rows).1=0 := congrArg Prod.fst zero_seg
    unfold Segmented
    dsimp only
    rw [seg,upsilon_zero,zero_add]
    simp [zeroChain,firstVal,firstRow,headVal,assoc,headSegments]
  · intro i h h' l
    have t : i=1 := by change i≤1 at h'; omega
    subst i
    exact False.elim ((show ¬ 1 < (rowAt zeroChain.rows 1).length from by decide) l)
  · intro i h h'
    change i<1 at h'
    omega

theorem zero_tracking : Tracking zeroChain := by
  refine .intro _ zero_regular ?_ ?_
  · intro q e
    obtain ⟨⟨i,j⟩,p,iEq,neq⟩ := e
    change (entryAt zeroChain.rows i j).isSome=true at p
    have I : i=0 := by
      by_contra h
      have e : zeroChain.rows[i]?=none :=
        List.getElem?_eq_none (by change 1≤ i; omega)
      simp [entryAt,e] at p
    subst i
    have J : j=0 := by
      by_contra h
      have e : ([0] : List O)[j]?=none := List.getElem?_eq_none (by simp; omega)
      change (([0] : List O)[j]?).isSome=true at p
      simp [e] at p
    subst j
    exact (neq iEq).elim
  · intro _ p h
    obtain ⟨x,y,_,hy,_⟩ := h.1.1
    cases p with
    | mk i j =>
      have ee : entryAt zeroChain.rows i (j+1)=none := by
        cases i with
        | zero =>
          change ([0] : List O)[j+1]?=none
          exact List.getElem?_eq_none (by simp)
        | succ i =>
          have e : zeroChain.rows[i+1]?=none := List.getElem?_eq_none (by simp [zeroChain])
          simp [entryAt,e]
      rw [ee] at hy
      contradiction

def zeros (n : ℕ) : Grid := List.replicate (n+1) [0]

private theorem zeros_first (n : ℕ) : firstVal (zeros n)=0 := rfl

private theorem zeros_unit (n : ℕ) (i : ℕ) : (unit (zeros n) i).value=1 := by
  have seg : (initialSegment (zeros n)).1=0 := by
    change (upsilonSeg (firstVal (zeros n))).1=0
    rw [zeros_first,zero_seg]
  have none : ¬(candidates (zeros n) i).Nonempty := by
    rintro ⟨b,h⟩
    have B : toLex (ofLex b)∈candidates (zeros n) i := h
    obtain ⟨row,rr,_,bound,_⟩ := candidate_exact.1 B
    have ee : row=[0] := (List.eq_of_mem_replicate (List.mem_of_getElem? rr))
    rw [ee] at bound
    simp only [List.length_singleton] at bound
    omega
  rw [unit_virtual none,core_fallback_unit seg]

theorem zeros_iterate (n : ℕ) : nextRows (zeros n)=some (zeros (n+1)) := by
  have len : (zeros n).length=n+1 := by simp [zeros]
  have row : rowAt (zeros n) (n+1)=[0] := by
    simp [rowAt,zeros,show n< n+1 by omega]
  have mb : (maxBase (zeros n) (n+1)).value=1 := by
    rw [maxBase]
    change (baseAt (zeros n) (n+1) (rowAt (zeros n) (n+1)).length).value=1
    rw [row]
    exact zeros_unit _ _
  have last : lastEnd (zeros n) (n+1)=0 := by
    rw [lastEnd,row]
    change tEnd 0=0
    have no : ¬ ∃ p : O×O, IsLastSplit p.1 p.2 0 := by
      rintro ⟨⟨a,b⟩,eq,_,hn,_⟩
      have h : b ≤ 0 := by rw [eq]; exact le_add_self
      exact hn (le_antisymm h zero_le)
    rw [tEnd,lastSplit,dif_neg no]
  have start : choose 1 1 (0:O)=some (.kappa 0) := by
    simp [choose]
  unfold nextRows
  rw [len]; dsimp only; rw [row,mb,last]
  change (choose 1 1 0).map (append (zeros n))=_
  rw [start]
  change some (zeros n++[[0]])=_
  simp [zeros, List.replicate_succ']

theorem zero_literal_step : ec zeroChain=some [[0],[0]] :=
  zeros_iterate 0

theorem zero_literal_successor_not_segmented {c : IndexChain}
    (r : c.rows=[[0],[0]]) : ¬ Segmented c := by
  intro h
  have k := h.2.2.2.1
  rw [r] at k
  rcases k with k|k
  · cases k
  · exact k [0] (by simp) 0 (by simp) rfl

theorem zero_literal_never_stops (m n : ℕ) : run m (zeros n)=some (zeros (n+m)) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => rw [run,zeros_iterate,Option.bind_some,ih,Nat.add_right_comm,Nat.add_assoc]

/-- Add the zero case as a terminal rule; no other input is changed. -/
def stopZero (r : Grid) : Option Grid := if r=[[0]] then none else nextRows r

theorem stopZero_agrees {r : Grid} (h : r≠[[0]]) : stopZero r=nextRows r := by
  rw [stopZero,if_neg h]

theorem stopZero_terminal : stopZero zeroChain.rows=none := if_pos rfl

end
end LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary

open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
#print axioms zero_regular
#print axioms zero_tracking
#print axioms zero_literal_step
#print axioms zero_literal_successor_not_segmented
#print axioms zero_literal_never_stops
#print axioms stopZero_agrees
#print axioms stopZero_terminal
