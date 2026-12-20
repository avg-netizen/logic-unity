import LogicUnity.CrossRepo.ImageCoreCofinalLiftLongRows

/-!
# Active roofs in every tested tail below the least positive core

The three roofs can still be taken to form a triple, so after a
positive copy the first roof has no immediate predecessor. This
forces all finite widths at the common pair simultaneously.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {F : Finset Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem wide_of_active_roof (t : Fact [a,b,c] 1) (h : Pin c d) : Wide reg a b :=
  Wide.some reg t (crest_le (run_below reg (triple_shape t).2 h.no_prev))

theorem active_roof_below (low : ∀ x ∈ F, x < D) (bd : b < D) :
    ∃ r s x y z : Ω, Inside F b D r ∧ Inside F b D s ∧ Inside F b D x ∧
      Inside F b D y ∧ Inside F b D z ∧ Wide reg r s ∧ Fact [x,y,z] 1 ∧
      Fact [r,s,x] 1 ∧ Fact [r,s,y] 1 ∧ Fact [r,s,z] 1 := by
  obtain ⟨r,s,x,y,z,l,_,h,u,v,w⟩ := active_roof reg (Iio_leastPosCoreI_countable reg)
  let G : Finset Ω := {r,s,x,y,z}
  have ir : r ∈ G := by simp [G]
  have is : s ∈ G := by simp [G]
  have ix : x ∈ G := by simp [G]
  have iy : y ∈ G := by simp [G]
  have iz : z ∈ G := by simp [G]
  have ds := l.trans (triple_shape u).1
  have hi (t) (i : t ∈ G) : D ≤ t := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with j|j|j|j|j <;> rw [j]
    exacts [l.le,ds.le,(ds.trans (triple_shape u).2).le,
      (ds.trans (triple_shape v).2).le,(ds.trans (triple_shape w).2).le]
  obtain ⟨f,k,t,m⟩ := screened_positive reg low hi bd
  have good (a) (i : a ∈ G) : Inside F b D (f a) := ⟨(t _ i).1,(t _ i).2,m _ i⟩
  have e : Fact [f x,f y,f z] 1 := k.2.2 [x,y,z] 1 (by simp [ix,iy,iz]) h
  have o : Fact [f r,f s,f x] 1 := k.2.2 [r,s,x] 1 (by simp [ir,is,ix]) u
  exact ⟨_,_,_,_,_,good _ ir,good _ is,good _ ix,good _ iy,good _ iz,
    wide_of_active_roof reg o (show Pin (f x) (f y) from ⟨_,e⟩),e,o,
    k.2.2 [r,s,y] 1 (by simp [ir,is,iy]) v,
    k.2.2 [r,s,z] 1 (by simp [ir,is,iz]) w⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.active_roof_below
