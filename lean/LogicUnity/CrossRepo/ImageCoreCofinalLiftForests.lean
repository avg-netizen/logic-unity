import LogicUnity.CrossRepo.ImageCoreCofinalLiftClusters

/-!
# Realizing arbitrary ordered forests inside a finite reserve

Confine the first tree before the next root. A recursive realization
of the descendants keeps their pins to the first root. Consequently
none can reach the next root and the two recursive realizations join
without adding an unwanted pin.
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

variable {P : Ω → Ω → Prop} {u v : Ω → Ω}

theorem Reserve.cut (t : Reserve a b c G f u v) (hl : L ⊆ G) (hr : R ⊆ G)
    (before : ∀ i ∈ L, ∀ j ∈ R, i < j) :
    ∃ q ≤ c, Reserve a b q L f u v ∧ ∀ j ∈ R, q ≤ f j := by
  have segment (q) (top : ∀ i ∈ L, v i < q) : Reserve a b q L f u v :=
    ⟨fun _ i => t.above _ (hl i),fun _ i => t.pins _ (hl i),
      fun _ i _ j => t.chain _ (hl i) _ (hl j),fun _ i => t.triple _ (hl i),top,
      fun _ i _ j => t.before _ (hl i) _ (hl j)⟩
  by_cases h : R.Nonempty
  · have m := R.min'_mem h
    refine ⟨_,(t.upper (hr m)).le,segment _ (fun _ i =>
      t.before _ (hl i) _ (hr m) (before _ i _ m)),?_⟩
    intro j i
    rcases (R.min'_le _ i).eq_or_lt with e|s
    · rw [e]
    exact (t.chain _ (hr m) _ (hr i) s).lt.le
  exact ⟨_,le_rfl,segment c (fun _ i => t.bound _ (hl i)),fun _ i => (h ⟨_,i⟩).elim⟩

variable (reg : Reg Ω)
include reg

theorem Forest.realize (m : Forest G P) (t : Reserve a b c G f u v) :
    ∃ g, Cluster a b c G P g := by
  classical
  induction eqn : G.card using Nat.strong_induction_on generalizing G a b c f u v with
  | h n ih =>
    by_cases ne : G.Nonempty
    case neg =>
      have e := Finset.not_nonempty_iff_eq_empty.mp ne
      subst G
      exact ⟨f,by constructor <;> simp⟩
    let x := G.min' ne
    have ix : x ∈ G := G.min'_mem ne
    let L := G.filter (P x)
    let I := insert x L
    let R := G.filter fun y => x < y ∧ ¬P x y
    have l : L ⊆ G := Finset.filter_subset _ _
    have left : I ⊆ G := Finset.insert_subset ix l
    have r : R ⊆ G := Finset.filter_subset _ _
    have xi : x ∈ I := Finset.mem_insert_self _ _
    have li : L ⊆ I := Finset.subset_insert _ _
    have root (i) (j : i ∈ L) : x < i ∧ P x i :=
      let d := (Finset.mem_filter.mp j).2
      ⟨m.lt x ix i (l j) d,d⟩
    have outer (i) (j : i ∈ R) : x < i ∧ ¬P x i := (Finset.mem_filter.mp j).2
    have split : G = I ∪ R := by
      apply Finset.Subset.antisymm _ (Finset.union_subset left r)
      intro y iy
      rcases (G.min'_le y iy).eq_or_lt with e|s
      · exact Finset.mem_union_left _ (e ▸ xi)
      by_cases h : P x y
      · exact Finset.mem_union_left _ (li (Finset.mem_filter.mpr ⟨iy,h⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨iy,s,h⟩)
    have sep (i) (u : i ∈ I) (j) (v : j ∈ R) : i < j ∧ ¬P i j := by
      rcases Finset.mem_insert.mp u with e|e
      · rw [e]
        exact outer _ v
      have ok := (root _ e).2
      have bad := (outer _ v).2
      refine ⟨lt_of_not_ge ?_,fun w => bad (m.trans _ ix _ (l e) _ (r v) ok w)⟩
      intro ji
      rcases ji.eq_or_lt with a'|a'
      · exact bad (a'.symm ▸ ok)
      exact bad (m.contig _ ix _ (r v) _ (l e) (outer _ v).1 a' ok)
    obtain ⟨q,qc,first,tail⟩ := t.cut left r (fun _ i _ j => (sep _ i _ j).1)
    obtain ⟨g,h,k,w,s,gw,wq,stop⟩ := first.confine reg xi
    have inner : Reserve (g x) (g x) q L g h k :=
      ⟨fun _ i => (s.chain _ xi _ (li i) (root _ i).1).lt,
        fun _ i => s.chain _ xi _ (li i) (root _ i).1,
        fun _ i _ j => s.chain _ (li i) _ (li j),fun _ i => s.triple _ (li i),
        fun _ i => s.bound _ (li i),fun _ i _ j => s.before _ (li i) _ (li j)⟩
    have last : Reserve a w c R f u v :=
      ⟨fun _ i => wq.trans_le (tail _ i),fun _ i => t.pins _ (r i),
        fun _ i _ j => t.chain _ (r i) _ (r j),fun _ i => t.triple _ (r i),
        fun _ i => t.bound _ (r i),fun _ i _ j => t.before _ (r i) _ (r j)⟩
    have lc : L.card < n := by
      rw [← eqn]
      exact Finset.card_lt_card ⟨l,fun z => (root _ (z ix)).1.false⟩
    have rc : R.card < n := by
      rw [← eqn]
      exact Finset.card_lt_card ⟨r,fun z => (outer _ (z ix)).1.false⟩
    obtain ⟨gl,cl⟩ := ih _ lc (m.subset l) inner rfl
    obtain ⟨gr,cr⟩ := ih _ rc (m.subset r) last rfl
    obtain ⟨gi,ci,eq⟩ := cl.cons (s.above _ xi) (s.pins _ xi)
      ⟨_,(s.shape xi).2.trans (s.bound _ xi),s.active xi⟩ root
    have lift (i) (j : i ∈ I) : gi i = g x ∨ Pin (g x) (gi i) := by
      rcases Finset.mem_insert.mp j with e|e
      · exact Or.inl ((congrArg gi e).trans eq)
      rw [← eq]
      exact Or.inr ((ci.rel _ xi _ (li e) (root _ e).1).mpr (root _ e).2)
    have cross (i) (j : i ∈ I) (y) (z : y ∈ R) :
        i < y ∧ gi i < gr y ∧ (Pin (gi i) (gr y) ↔ P i y) := by
      have u := cr.above _ z
      have bnd : gi i ≤ w := by
        rcases lift i j with e|e
        · exact e.le.trans gw
        exact le_of_not_gt fun bad => stop _ bad e.reach
      refine ⟨(sep _ j _ z).1,bnd.trans_lt u,iff_of_false ?_ (sep _ j _ z).2⟩
      intro pin
      apply stop _ u
      rcases lift i j with e|e
      · exact e ▸ pin.reach
      exact (e.trans pin).reach
    have bw := (s.above _ xi).trans_le gw
    obtain ⟨o,j,_⟩ := (ci.widen le_rfl qc).join (cr.widen bw.le le_rfl) cross
    rw [split]
    exact ⟨o,j⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Forest.realize
