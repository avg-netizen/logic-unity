import LogicUnity.CrossRepo.BOPathAboveShape

/-!
# The starting rank and the first pointer

An isolated, nonempty, stable, ranked block with no reachable
deletion keeps these properties under copies and the first pointer.
-/

namespace LogicUnity.CrossRepo.BOPath.Above
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


structure Solid (D : Pat) (a : O)  : Prop extends Block D a where
  free : NoDel (base++D)

theorem Solid.root (h : Solid D a) : Root (base++D) := ⟨h.ok,h.st,h.free,_,h.rank⟩

theorem limit_free (c : Raw.case P = .limit)
    (e : ∀ m : ℕ, ∃ Q, E P (m+1) = some Q ∧ NoDel Q) : NoDel P := by
  apply start (by rw [c]; decide)
  intro i Q d
  obtain ⟨S,k,r⟩ := e i
  rw [rawStep,c,k] at d
  exact Option.some.inj d ▸ r

theorem gain : Solid gainBody ν := by
  refine ⟨gainBlock,?_⟩
  rw [body_eq]
  exact limit_free (by decide) fun m =>
    ⟨_,BOGainLimit.expand_gain_limit (m+1),noDel_compact _⟩

theorem Solid.copies_free (h : Solid D a) (k : ℕ) :
    NoDel (base++RawTransientClosure.copies 3 D k) := by
  induction k with
  | zero =>
    change NoDel (base++[])
    rw [List.append_nil]
    apply start (by decide)
    intro i Q q
    simp [rawStep,show Raw.case base=.zero by decide] at q
  | succ k ih =>
    let U := base++RawTransientClosure.copies 3 D k
    have de : U.length-2=D.length*k := by simp [U,copies_len,base]
    have e : inflate U D=base++RawTransientClosure.copies 3 D (k+1) := by
      simp only [inflate,Lift,de,RawTransientClosure.copies,U,List.append_assoc]
    obtain ⟨v,s,_⟩ := repeated_isolated h.ok h.st h.iso h.rank k
    rw [← e]
    exact noDel_inflate v s ih h.ok h.iso h.free

theorem Solid.first (h : Solid D a) : Solid (attach D 0) (a*ω) := by
  change Solid (wrap D) (a*ω)
  refine ⟨h.toBlock.wraps,?_⟩
  have bd := valid_suffix_bounds h.ok rfl (show base.length+1=3 by decide)
  simp only [RoadmapCone.wrap,← List.append_assoc]
  apply limit_free (case_node D 3 _)
  intro m
  refine ⟨_,?_,h.copies_free (2^(m+1))⟩
  simpa only [layout_copies 3 D h.pos bd] using
    (E_suffix (U:=base) (B:=D) (h:=3) rfl le_rfl h.pos bd ((base++D).length+1) (m+1))


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.Solid.root
#print axioms LogicUnity.CrossRepo.BOPath.Above.limit_free
#print axioms LogicUnity.CrossRepo.BOPath.Above.gain
#print axioms LogicUnity.CrossRepo.BOPath.Above.Solid.copies_free
#print axioms LogicUnity.CrossRepo.BOPath.Above.Solid.first
