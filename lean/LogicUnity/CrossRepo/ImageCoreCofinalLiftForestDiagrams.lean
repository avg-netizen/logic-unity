import LogicUnity.CrossRepo.ImageCoreCofinalLiftForestSupply

/-!
# Signed diagrams of ordered forests

Collapse the roof of each marked edge onto its pivot to read the
underlying ordered forest. Only the free vertices require a forest
realization. Immediate successors supply all the marked roofs.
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

variable {P : Ω → Ω → Prop}

noncomputable def vertices (G : Finset Ω) : Finset Ω := by
  classical
  exact G.filter (Free G)

theorem mem_vertices : x ∈ vertices G ↔ x ∈ G ∧ Free G x := by
  classical
  exact Finset.mem_filter

structure ForestDiagram (G : Finset Ω) (P : Ω → Ω → Prop) : Prop where
  forest : Forest (vertices G) P
  near : Near G
  first : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → Free G x ∧ Free G y
  rel : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x < y → Free G x → Edge G y z → (Fact [x,y,z] 1 ↔ P x y)

theorem ForestDiagram.pred (k : ForestDiagram G P) (i : y ∈ G) (j : z ∈ G) (e : Edge G y z) :
    y ∈ vertices G ∧ ¬ Free G z ∧ ∀ x ∈ G, x < z → x ≤ y := by
  obtain ⟨x,v,h⟩ := e
  exact ⟨mem_vertices.mpr ⟨i,(k.first _ v _ i _ j h).2⟩,fun a => a _ i ⟨_,v,h⟩,
    fun _ m l => le_of_not_gt fun u => l.not_ge (k.near _ v _ i _ j h _ m u)⟩

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem ForestDiagram.place (k : ForestDiagram G P)
    (s : ForestSupply reg F (vertices G) b d P g) :
    ∃ f : Ω → Ω, (∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y) ∧
      (∀ x ∈ vertices G, f x = g x) ∧
      (∀ y ∈ G, ∀ z ∈ G, Edge G y z → f z = stepUp reg (g y)) ∧
      (∀ x ∈ G, Sparse (f x) ∧ b < f x ∧ f x < d ∧ Tests F d (f x)) := by
  classical
  have choosePred (z : Ω) : ∃ y, ¬Free G z → y ∈ G ∧ Edge G y z := by
    by_cases e : Free G z
    · exact ⟨z,fun w => (w e).elim⟩
    unfold Free at e
    push Not at e
    exact ⟨e.choose,fun _ => e.choose_spec⟩
  choose p hp using choosePred
  let f (x : Ω) := if Free G x then g x else stepUp reg (g (p x))
  have left (x) (t : x ∈ vertices G) : f x = g x := if_pos (mem_vertices.mp t).2
  have right (y) (i : y ∈ G) (z) (j : z ∈ G) (e : Edge G y z) : f z = stepUp reg (g y) := by
    obtain ⟨_,nz,t⟩ := k.pred i j e
    obtain ⟨h,m⟩ := hp _ nz
    have eq := (t _ h m.lt).antisymm ((k.pred h j m).2.2 _ i e.lt)
    rw [show f z = stepUp reg (g (p z)) from if_neg nz,eq]
  have upper (x) (i : x ∈ G) (y) (j : y ∈ vertices G) (l : x < y) : f x < g y := by
    by_cases a : Free G x
    · have u := mem_vertices.mpr ⟨i,a⟩
      rw [left _ u]
      exact s.strict _ u _ j l
    obtain ⟨u,v⟩ := hp _ a
    rw [right _ u _ i v]
    have lt := s.strict _ (k.pred u i v).1 _ j (v.lt.trans l)
    have le := le_of_not_gt (fun t => (cov_step reg _).2 lt t)
    exact le.lt_of_ne (fun e => s.active y j _ (e ▸ cov_step reg _))
  refine ⟨f,?_,left,right,?_⟩
  · intro x i y j l
    by_cases a : Free G y
    · have u := mem_vertices.mpr ⟨j,a⟩
      rw [left _ u]
      exact upper _ i _ u l
    obtain ⟨u,v⟩ := hp _ a
    obtain ⟨fr,_,w⟩ := k.pred u j v
    rw [right _ u _ j v]
    rcases (w _ i l).lt_or_eq with e|e
    · exact (upper _ i _ fr e).trans (cov_step reg _).1
    rw [e,left _ fr]
    exact (cov_step reg _).1
  intro x i
  by_cases a : Free G x
  · have u := mem_vertices.mpr ⟨i,a⟩
    rw [left _ u]
    exact ⟨s.sparse _ u,s.low _ u,(cov_step reg _).1.trans (s.upper _ u),(s.test _ u).1⟩
  obtain ⟨u,v⟩ := hp _ a
  have t := (k.pred u i v).1
  rw [right _ u _ i v]
  exact ⟨sparse_covBy (cov_step reg _),(s.low _ t).trans (cov_step reg _).1,s.upper _ t,
    (s.test _ t).2⟩

theorem ForestDiagram.embed (k : ForestDiagram G P)
    (s : ForestSupply reg F (vertices G) b d P g) (high : ∀ x ∈ G, d ≤ x) :
    ∃ f, Copy d G f ∧ ∀ x ∈ G, Sparse (f x) ∧ b < f x ∧ f x < d ∧ Tests F d (f x) := by
  obtain ⟨f,m,left,right,t⟩ := k.place reg s
  refine ⟨f,k.near.copy high m (fun _ i => (t _ i).1) ?_,t⟩
  intro x i y j z u xy _
  constructor
  · intro v
    obtain ⟨e,h⟩ := k.first _ i _ j _ u v
    have a := mem_vertices.mpr ⟨i,e⟩
    have b := mem_vertices.mpr ⟨j,h⟩
    have edge : Edge G y z := ⟨_,i,v⟩
    rw [left _ a,left _ b,right _ j _ u edge]
    exact ((s.rel _ a _ b xy).mpr ((k.rel _ i _ j _ u xy e edge).mp v)).at_succ (cov_step reg _)
  intro h
  have free : Free G x := by
    intro a w v
    rw [right _ w _ i v] at h
    exact no_triple_succ (cov_step reg _) _ _ h
  have e := (t _ i).1.triple_covBy h
  have nz : ¬Free G z := by
    intro q
    have l := mem_vertices.mpr ⟨u,q⟩
    rw [left _ l] at e
    exact s.active _ l _ e
  unfold Free at nz
  push Not at nz
  obtain ⟨q,w,v⟩ := nz
  have next : f q ⋖ f z := by
    rw [left _ (k.pred w u v).1,right _ w _ u v]
    exact cov_step reg _
  have eq : y = q := by
    rcases lt_trichotomy y q with a|a|a
    · exact (e.2 (m _ j _ w a) next.1).elim
    · exact a
    exact (next.2 (m _ w _ j a) e.1).elim
  subst q
  have a := mem_vertices.mpr ⟨i,free⟩
  have b := (k.pred j u v).1
  rw [left _ a,left _ b] at h
  exact (k.rel _ i _ j _ u xy free v).mpr ((s.rel _ a _ b xy).mp ⟨_,h⟩)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ForestDiagram.embed

