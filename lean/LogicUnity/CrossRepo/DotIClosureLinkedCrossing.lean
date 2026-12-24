import LogicUnity.CrossRepo.DotIClosureLinkedChallenge

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c : Ω} {F : Finset Ω} {f : Ω → Ω}

/-- The candidate for the second lowering fixes the entire upper band.
It is always strictly ordered, provided the actual pin response below
the pivot is used. Its sole possible failure is positive preservation. -/
def lowerSplice (b : Ω) (f : Ω→Ω) (x : Ω) : Ω := if x≤b then f x else x

theorem lowerSplice_mono (p : Pin a b) (k : PosCopy a (F.filter (·≤b)) f)
    (bd : ∀ x∈F.filter (·≤b),f x≤a) :
    ∀ x∈F,∀ y∈F,x<y→lowerSplice b f x<lowerSplice b f y := by
  intro x hx y hy xy
  unfold lowerSplice
  by_cases yb : y≤b
  · have xb := xy.le.trans yb
    rw [if_pos xb,if_pos yb]
    exact k.1 _ (Finset.mem_filter.mpr ⟨hx,xb⟩) _ (Finset.mem_filter.mpr ⟨hy,yb⟩) xy
  rw [if_neg yb]
  by_cases xb : x≤b
  · rw [if_pos xb]
    exact (bd _ (Finset.mem_filter.mpr ⟨hx,xb⟩)).trans_lt (p.lt.trans (lt_of_not_ge yb))
  rw [if_neg xb]
  exact xy

theorem lowerSplice_bound (p : Pin a b) (h : Failed a b c F)
    (bd : ∀ x∈F.filter (·≤b),f x≤a) : ∀ x∈F,lowerSplice b f x<c := by
  intro x m
  unfold lowerSplice
  split
  · next e=>exact (bd _ (Finset.mem_filter.mpr ⟨m,e⟩)).trans_lt (p.lt.trans (h.2.1 _ h.1))
  · exact h.2.1 _ m

/-- The failed image cannot be explained by an unfilled order gap:
every genuine pin response on the closed lower portion fails, when
pasted to the identity above the pivot, at one crossing positive row. -/
theorem Failed.crossing (h : Failed a b c F) (p : Pin a b)
    (k : PosCopy a (F.filter (·≤b)) f) (e : f b=a)
    (bd : ∀ x∈F.filter (·≤b),f x≤a) :
    ∃ xs l, (∀ x∈xs,x∈F) ∧ Fact xs l ∧ ¬Fact (xs.map (lowerSplice b f)) l ∧
      (∃ x∈xs,a≤x ∧ x≤b ∧ f x≠x) ∧ (∃ y∈xs,b<y) := by
  classical
  let g := lowerSplice b f
  have fix : ∀ x∈F,x<a→g x=x := by
    intro x m j
    have q := j.le.trans p.lt.le
    exact (if_pos q).trans (k.2.1 _ (Finset.mem_filter.mpr ⟨m,q⟩) j)
  have pin : g b=a := (if_pos le_rfl).trans e
  have good : ¬ (∀ xs l,(∀ x∈xs,x∈F)→Fact xs l→Fact (xs.map g) l) := by
    intro m
    exact h.2.2 ⟨g,⟨lowerSplice_mono p k bd,fix,m⟩,pin,lowerSplice_bound p h bd⟩
  push Not at good
  obtain ⟨xs,l,m,t,no⟩ := good
  refine ⟨xs,l,m,t,no,?_,?_⟩
  · by_contra! n
    apply no
    have eq : xs.map g=xs := by
      calc
        xs.map g = xs.map id := ?_
        _ = xs := List.map_id _
      apply List.map_congr_left
      intro x i
      by_cases j : x<a
      · exact fix _ (m _ i) j
      by_cases q : x≤b
      · exact (if_pos q).trans (n _ i (le_of_not_gt j) q)
      exact if_neg q
    rwa [eq]
  · by_contra! n
    apply no
    have sb : ∀ x∈xs,x∈F.filter (·≤b) := fun _ i=>Finset.mem_filter.mpr ⟨m _ i,n _ i⟩
    have eq : xs.map g=xs.map f := List.map_congr_left (fun x i=>if_pos (n _ i))
    rw [eq]
    exact k.2.2 _ _ sb t

/-- A true crossing row from the obstruction is not an order-only
short shape. Thus actual native reflection or completion participates. -/
theorem Failed.long_crossing (h : Failed a b c F) (p : Pin a b)
    (k : PosCopy a (F.filter (·≤b)) f) (e : f b=a)
    (bd : ∀ x∈F.filter (·≤b),f x≤a) :
    ∃ xs l, (∀ x∈xs,x∈F) ∧ Fact xs l ∧ ¬Fact (xs.map (lowerSplice b f)) l ∧
      l+2≤xs.length ∧ (∃ x∈xs,a≤x ∧ x≤b ∧ f x≠x) ∧ (∃ y∈xs,b<y) := by
  obtain ⟨xs,l,m,t,n,r,s⟩ := h.crossing p k e bd
  refine ⟨xs,l,m,t,n,?_,r,s⟩
  by_contra! q
  apply n
  exact (fact_iff_shape_of_len_lt (by simpa using q)).mpr
    ((shape_map_iff_of_strictMonoOn (lowerSplice_mono p k bd) m).mp (fact_shape t))

/-- Seen from a cut below the earlier root, the entire failing row is
on the high side. A low terminal parameter cannot account for the failure. -/
theorem Failed.crossing_above_cut {q : Ω} (h : Failed a b c F) (p : Pin a b)
    (cut : Cut q) (qa : q≤a) (k : PosCopy a (F.filter (·≤b)) f) (e : f b=a)
    (bd : ∀ x∈F.filter (·≤b),f x≤a) :
    ∃ xs l, (∀ x∈xs,x∈F) ∧ Fact xs l ∧ ¬Fact (xs.map (lowerSplice b f)) l ∧
      l+2≤xs.length ∧ (∀ x∈xs,q≤x) ∧
      (∃ x∈xs.dropLast,a≤x ∧ x≤b ∧ f x≠x) ∧ (∃ y∈xs,b<y) := by
  obtain ⟨xs,l,m,t,n,len,⟨x,hx,ax,xb,ch⟩,y,hy,byy⟩ := h.long_crossing p k e bd
  have ne : xs≠[] := by intro z; simp [z] at len
  have xProper : x∈xs.dropLast := by
    have hp : x≠xs.getLast ne := by
      intro z
      have eq : xs = xs.dropLast ++ [xs.getLast ne] := (List.dropLast_append_getLast ne).symm
      have hlast : ∀ w∈xs,w≤xs.getLast ne := by
        intro w hw
        rw [eq] at hw
        rcases List.mem_append.mp hw with v|v
        · exact (before_last (xs:=xs.dropLast) (l:=l) (by rwa [←eq]) _ v).le
        · exact (List.mem_singleton.mp v).le
      exact (xb.trans_lt byy).not_ge (z ▸ hlast y hy)
    have eq : xs = xs.dropLast ++ [xs.getLast ne] := (List.dropLast_append_getLast ne).symm
    rw [eq] at hx
    exact (List.mem_append.mp hx).resolve_right (fun z => hp (List.mem_singleton.mp z))
  refine ⟨xs,l,m,t,n,len,?_,⟨x,xProper,ax,xb,ch⟩,y,hy,byy⟩
  intro z hz
  exact le_of_not_gt fun e => (cut t len ⟨z,hz,e⟩ x xProper).not_ge (qa.trans ax)

#print axioms Failed.crossing_above_cut
#print axioms lowerSplice_mono
#print axioms Failed.crossing
#print axioms Failed.long_crossing
end LogicUnity.CrossRepo.DotIClosureLinked
