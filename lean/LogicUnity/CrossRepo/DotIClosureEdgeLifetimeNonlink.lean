
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeRowCap
import LogicUnity.CrossRepo.ImageCoreCofinalLiftSprays

namespace LogicUnity.CrossRepo.DotIClosureEdgeLifetime
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d y r h : Ω} {zs : List Ω} {l k : ℕ}

/-- Nonlinked image heads produce a genuinely different first root
strictly above the original cut. This identifies the other branch
without assuming the image head itself is a first root. -/
theorem nonlinked_first (C : Cut a) (ab : a<b) (P : Pin b y)
    (N : ¬Pin a b) :
    ∃ r,a<r ∧ r≤b ∧ First r ∧ Pin r y ∧ Reach r b := by
  obtain ⟨r,rb,F,Q⟩:=P.first_below
  have ar : a<r := by
    by_contra! ra
    rcases ra.lt_or_eq with ra|ra
    · obtain ⟨z,T⟩:=Q
      have ay := ab.trans P.lt
      exact ay.not_gt (C T (by simp) ⟨r,by simp,ra⟩ y (by simp))
    · subst r
      exact N (Q.tree P ab)
  have R : Reach r b := by
    rcases rb.lt_or_eq with e|rfl
    · exact (Q.tree P e).reach
    exact ⟨le_rfl,Local.of_le le_rfl⟩
  exact ⟨r,ar,rb,F,Q,R⟩

/-- No pin from below a first root can land anywhere in its actual
reached interval. -/
theorem first_reach_nopin (F : First r) (R : Reach r d)
    (hr : h<r) (ry : r≤y) (yd : y≤d) : ¬Pin h y :=
  Pin.first_gap F hr (R.trim ry yd)

/-- In a crossing native row all complete stride multiples are
strictly before a first root, provided the proper labels are in
its reached interval's upper bound. -/
theorem first_no_cross_multiple (F : First r) (R : Reach r d)
    (T : Fact zs l) (hd : zs.head?=some h) (hr : h<r)
    (pos : 0<k) (len : k*l+2≤zs.length)
    (hi : zs[k*l]'(by omega)≤d) :
    zs[k*l]'(by omega)<r := by
  by_contra! low
  have ne : zs≠[] := by intro e;simp [e] at len
  have head : zs[0]'(by omega)=h := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
    exact hd
  have V := multiple_triple T (List.getLast?_eq_some_getLast ne) pos len
  rw [head] at V
  exact first_reach_nopin F R hr low hi ⟨_,V⟩

/-- A crossing wholly within the reached bound is genuinely a
multi-pin partial-block crossing, never a single-pin or stride-one
row. Its first right pin is still below the first root. -/
theorem first_cross_partial (F : First r) (R : Reach r d)
    (T : Fact zs l) (hd : zs.head?=some h) (hr : h<r)
    (len : l+2≤zs.length) (bound : ∀ z∈zs.dropLast,z≤d)
    (cross : ∃ z∈zs.dropLast,r≤z) :
    2≤l ∧ l+3≤zs.length ∧ zs[l]'(by omega)<r ∧
      ∀ k, 0<k → ∀ e : k*l+2≤zs.length, zs[k*l]'(by omega)<r := by
  have idx (j : ℕ) (e : j+2≤zs.length) : zs[j]'(by omega)∈zs.dropLast := by
    have v : j<zs.dropLast.length := by rw [List.length_dropLast];omega
    have eq : zs.dropLast[j]'v=zs[j]'(by omega) := List.getElem_dropLast ..
    exact eq ▸ List.getElem_mem v
  have K (k) (pos : 0<k) (e : k*l+2≤zs.length) :
      zs[k*l]'(by omega)<r := first_no_cross_multiple F R T hd hr pos e (bound _ (idx _ e))
  have V : zs[l]'(by omega)<r := by simpa using K 1 (by decide) (by simpa using len)
  have i0 := (fact_shape T).2.1
  obtain ⟨z,hz,rz⟩:=cross
  obtain ⟨i,il,eq⟩:=List.mem_iff_getElem.mp hz
  have e : i+2≤zs.length := by rw [List.length_dropLast] at il;omega
  have eq' : zs[i]'(by omega)=z := (List.getElem_dropLast ..).symm.trans eq
  have ihi : l < i := by
    by_contra! w
    have v := low_of_at (fact_shape T).1 (show l<zs.length by omega) w le_rfl
    exact rz.not_gt (eq'.symm.trans_lt (v.trans_lt V))
  have two : 2≤l := by
    by_contra! h'
    have one : l=1 := by omega
    have zlt : zs[i]'(by omega)<r := by
      simpa [one] using K i (by omega) (by simpa [one] using e)
    exact rz.not_gt (eq'.symm.trans_lt zlt)
  exact ⟨two,by omega,V,K⟩

#print axioms nonlinked_first
#print axioms first_reach_nopin
#print axioms first_no_cross_multiple
#print axioms first_cross_partial
end LogicUnity.CrossRepo.DotIClosureEdgeLifetime
