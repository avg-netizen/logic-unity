import LogicUnity.CrossRepo.ImageCoreCofinalLiftWindows

/-!
# Ordering all reached intervals by initial inclusion

An interval starting at either stopped point fits exactly onto an
initial part of the other. In the absence of a signed copy of a
diagram in the second interval, the entire second interval fits
strictly inside the first. Only the tests at the bases enter.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

open ImageCoreEscapeBandAndSignedLimit

theorem window_of_initial (s : Stopped d) (t : Stopped e) (u : Reach d p) (v : Reach e q)
    (j : InitialSeg (α:=Set.Icc d p) (β:=Set.Icc e q) (· < ·) (· < ·)) :
    ∃ z ≤ q, ∃ f g, Window d p e z f g := by
  classical
  let last : Set.Icc d p := ⟨p,u.1,le_rfl⟩
  let z := (j last).1
  let f (x : Ω) := if i : x ∈ Set.Icc d p then (j ⟨x,i⟩).1 else e
  have eq (x : Set.Icc d p) : f x = (j x).1 := dif_pos x.2
  have lt (x y) (i : d ≤ x) (l : x < y) (b : y ≤ p) : f x < f y := by
    let a : Set.Icc d p := ⟨x,i,l.le.trans b⟩
    let c : Set.Icc d p := ⟨y,i.trans l.le,b⟩
    exact (eq a).trans_lt ((show (j a).1 < (j c).1 from j.map_rel_iff.mpr l).trans_eq (eq c).symm)
  have out (x) (i : d ≤ x) (b : x ≤ p) : e ≤ f x ∧ f x ≤ z := by
    let a : Set.Icc d p := ⟨x,i,b⟩
    refine ⟨(j a).2.1.trans_eq (eq a).symm,?_⟩
    rcases b.lt_or_eq with l|rfl
    · exact ((lt _ _ i l le_rfl).trans_eq (eq last)).le
    exact (eq last).le
  have back (y : Ω) : ∃ x, e ≤ y → y ≤ z → d ≤ x ∧ x ≤ p ∧ f x = y := by
    by_cases b : e ≤ y ∧ y ≤ z
    · rcases b.2.lt_or_eq with l|rfl
      · let a : Set.Icc e q := ⟨y,b.1,l.le.trans (j last).2.2⟩
        obtain ⟨x,m⟩ := j.mem_range_of_rel (show a < j last from l)
        exact ⟨x,fun _ _ => ⟨x.2.1,x.2.2,(eq x).trans (congrArg Subtype.val m)⟩⟩
      exact ⟨p,fun _ _ => ⟨u.1,le_rfl,eq last⟩⟩
    exact ⟨d,fun i l => (b ⟨i,l⟩).elim⟩
  choose g bg using back
  have reflect (x y) (i : d ≤ x) (b : x ≤ p) (i' : d ≤ y) (b' : y ≤ p)
      (l : f x < f y) : x < y := by
    by_contra! r
    rcases r.lt_or_eq with k|rfl
    exacts [l.not_gt (lt _ _ i' k b),l.false]
  have e : Reach e z := v.trim (j last).2.1 (j last).2.2
  refine ⟨_,(j last).2.2,f,g,s,t,u,e,out,
    fun _ i b => ⟨(bg _ i b).1,(bg _ i b).2.1⟩,lt,?_,?_,fun _ i b => (bg _ i b).2.2⟩
  · intro x y i l b
    have a := bg x i (l.le.trans b)
    have c := bg y (i.trans l.le) b
    exact reflect _ _ a.1 a.2.1 c.1 c.2.1 (a.2.2.trans_lt (l.trans_eq c.2.2.symm))
  intro x i b
  have h := bg _ (out _ i b).1 (out _ i b).2
  rcases lt_trichotomy (g (f x)) x with l|l|l
  exacts [((lt _ _ h.1 l b).ne h.2.2).elim,l,((lt _ _ i l h.2.1).ne h.2.2.symm).elim]

theorem compare (s : Stopped d) (t : Stopped e) (u : Reach d p) (v : Reach e q) :
    (∃ z ≤ q, ∃ f g, Window d p e z f g) ∨
    (∃ x < p, ∃ g f, Window e q d x g f) := by
  rcases InitialSeg.total (α:=Set.Icc d p) (β:=Set.Icc e q) (· < ·) (· < ·) with j|j
  · exact .inl (window_of_initial s t u v j)
  obtain ⟨x,i,g,f,w⟩ := window_of_initial t s v u j
  rcases i.lt_or_eq with l|rfl
  exacts [.inr ⟨x,l,g,f,w⟩,.inl ⟨q,le_rfl,f,g,w.rev⟩]

theorem missing_longer (reg : Reg Ω)
    (s : Stopped d) (t : Stopped e) (u : Reach d p) (v : Reach e q)
    (j : TraceLe d e) (k : TraceLe e d)
    (inside : ∀ x ∈ G, d ≤ x ∧ x ≤ p) (no : NoSignedCopyIn reg b d G)
    (lo : b < e) (hi : q < d) :
    ∃ x < p, ∃ g f, Window e q d x g f := by
  refine (compare s t u v).resolve_left ?_
  rintro ⟨z,m,f,g,w⟩
  apply no f (w.copy reg j k inside)
  intro y i
  have h := w.out _ (inside _ i).1 (inside _ i).2
  exact ⟨lo.trans_le h.1,(h.2.trans m).trans_lt hi⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.compare
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.missing_longer

