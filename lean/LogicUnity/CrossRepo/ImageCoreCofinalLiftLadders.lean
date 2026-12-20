import LogicUnity.CrossRepo.ImageCoreCofinalLiftSupply

/-!
# Exact finite diagrams with several shared marked pairs

Each marked pair is consecutive in the diagram. Distinct pairs are
disjoint, and the heads firing at a marked pair are exactly all earlier
points other than the roofs of previous pairs. The number of heads
and pairs is unrestricted. We realize the heads on one sparse chain
and use their immediate successors for the marked roofs.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

def Near (G : Finset Ω) :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → ∀ t ∈ G, y < t → z ≤ t

theorem Near.short (k : Near G) (onG : ∀ x ∈ zs, x ∈ G)
    (a : Fact zs l) (n : l+2 ≤ zs.length) : zs.length = l+2 := by
  have ne : zs ≠ [] := by intro e; simp [e] at n
  have t := pivot_triple a n (List.getLast?_eq_some_getLast ne)
  by_contra e
  have pw := (fact_shape a).1
  have lower := k _ (onG _ (List.getElem_mem _)) _ (onG _ (List.getElem_mem _))
    _ (onG _ (List.getLast_mem ne)) t _ (onG _ (List.getElem_mem (n:=l+1) (by omega)))
      (List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega))
  rw [List.getLast_eq_getElem ne] at lower
  exact lower.not_gt (List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega))

theorem Near.copy (k : Near G) (high : ∀ x ∈ G, d ≤ x)
    (mono : ∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y)
    (s : ∀ x ∈ G, Sparse (f x))
    (tr : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x < y → y < z →
      (Fact [x,y,z] 1 ↔ Fact [f x,f y,f z] 1)) : Copy d G f := by
  refine ⟨mono,fun _ i lt => (lt.not_ge (high _ i)).elim,?_⟩
  intro zs l onG
  have sh := shape_map_iff_of_strictMonoOn (l:=l) mono onG
  rcases lt_or_ge zs.length (l+2) with t|t
  · exact (fact_iff_shape_of_len_lt t).trans
      (sh.trans (fact_iff_shape_of_len_lt (by simpa using t)).symm)
  have ne : zs ≠ [] := by intro e; simp [e] at t
  have top := List.getLast?_eq_some_getLast ne
  have top' : (zs.map f).getLast? = some (f (zs.getLast ne)) := by
    rw [List.getLast?_map,top]; rfl
  have tm : l+2 ≤ (zs.map f).length := by simpa using t
  have s0 : Sparse ((zs.map f)[0]'(by omega)) := by
    rw [List.getElem_map]; exact s _ (onG _ (List.getElem_mem _))
  have main (u : ShapedFacts.Shape zs l) (n : zs.length = l+2) :
      Fact zs l ↔ Fact (zs.map f) l := by
    have h0 : zs[0]'(by omega) < zs[l]'(by omega) :=
      List.pairwise_iff_getElem.mp u.1 _ _ _ _ u.2.1
    have hl : zs[l]'(by omega) < zs.getLast ne := by
      rw [List.getLast_eq_getElem ne]
      exact List.pairwise_iff_getElem.mp u.1 _ _ _ _ (by omega)
    rw [one_pin_iff u n top,one_pin_iff (sh.mp u) (by simpa using n) top',
      List.getElem_map,List.getElem_map]
    exact tr _ (onG _ (List.getElem_mem _)) _ (onG _ (List.getElem_mem _)) _
      (onG _ (List.getLast_mem ne)) h0 hl
  exact ⟨fun v => (main (fact_shape v) (k.short onG v t)).mp v,
    fun v => (main (sh.mpr (fact_shape v)) (by
      simpa using (sparse_row v tm top' s0).1)).mpr v⟩

def Edge (G : Finset Ω) (y z : Ω) := ∃ x ∈ G, Fact [x,y,z] 1
def Free (G : Finset Ω) (z : Ω) := ∀ y ∈ G, ¬ Edge G y z

structure Ladder (G : Finset Ω) : Prop where
  near : Near G
  first : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → Free G x ∧ Free G y
  fill : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x < y → Free G x → Edge G y z → Fact [x,y,z] 1

theorem Edge.lt (k : Edge G y z) : y < z := by
  obtain ⟨_,_,e⟩ := k
  exact (triple_shape e).2

theorem Ladder.pred (k : Ladder G) (i : y ∈ G) (j : z ∈ G) (e : Edge G y z) :
    Free G y ∧ ¬ Free G z ∧ ∀ x ∈ G, x < z → x ≤ y := by
  refine ⟨?_,fun t => t _ i e,?_⟩
  · obtain ⟨_,v,h⟩ := e
    exact (k.first _ v _ i _ j h).2
  obtain ⟨_,v,h⟩ := e
  exact fun _ m l => le_of_not_gt fun u => l.not_ge (k.near _ v _ i _ j h _ m u)

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Ladder.place (k : Ladder G) (s : Supply reg F G b d g) :
    ∃ f : Ω → Ω, (∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y) ∧
      (∀ x ∈ G, Free G x → f x = g x) ∧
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
  have left (x) (t : Free G x) : f x = g x := if_pos t
  have right (y) (i : y ∈ G) (z) (j : z ∈ G) (e : Edge G y z) : f z = stepUp reg (g y) := by
    obtain ⟨_,nz,t⟩ := k.pred i j e
    obtain ⟨h,m⟩ := hp _ nz
    have eq := (t _ h m.lt).antisymm ((k.pred h j m).2.2 _ i e.lt)
    rw [show f z = stepUp reg (g (p z)) from if_neg nz,eq]
  have upper (x) (i : x ∈ G) (y) (j : y ∈ G) (l : x < y) : f x < g y := by
    by_cases a : Free G x
    · rw [left _ a]; exact s.strict _ i _ j l
    obtain ⟨u,v⟩ := hp _ a
    rw [right _ u _ i v]
    have lt := s.strict _ u _ j (v.lt.trans l)
    have le := le_of_not_gt (fun t => (cov_step reg _).2 lt t)
    exact le.lt_of_ne (fun e => s.active y j _ (e ▸ cov_step reg _))
  refine ⟨f,?_,fun x _ => left x,right,?_⟩
  · intro x i y j l
    by_cases a : Free G y
    · rw [left _ a]; exact upper _ i _ j l
    obtain ⟨u,v⟩ := hp _ a
    obtain ⟨fr,_,w⟩ := k.pred u j v
    rw [right _ u _ j v]
    rcases (w _ i l).lt_or_eq with e|e
    · exact (upper _ i _ u e).trans (cov_step reg _).1
    rw [e,left _ fr]
    exact (cov_step reg _).1
  intro x i
  by_cases a : Free G x
  · rw [left _ a]
    exact ⟨s.sparse _ i,s.low _ i,(cov_step reg _).1.trans (s.upper _ i),(s.test _ i).1⟩
  obtain ⟨u,v⟩ := hp _ a
  rw [right _ u _ i v]
  exact ⟨sparse_covBy (cov_step reg _),(s.low _ u).trans (cov_step reg _).1,s.upper _ u,
    (s.test _ u).2⟩

theorem Ladder.embed (k : Ladder G) (s : Supply reg F G b d g) (high : ∀ x ∈ G, d ≤ x) :
    ∃ f, Copy d G f ∧ ∀ x ∈ G, Sparse (f x) ∧ b < f x ∧ f x < d ∧ Tests F d (f x) := by
  obtain ⟨f,m,left,right,t⟩ := k.place reg s
  refine ⟨f,k.near.copy high m (fun _ i => (t _ i).1) ?_,t⟩
  intro x i y j z u xy _
  constructor
  · intro v
    obtain ⟨e,h⟩ := k.first _ i _ j _ u v
    rw [left _ i e,left _ j h,right _ j _ u ⟨_,i,v⟩]
    exact (s.chain _ i _ j xy).at_succ (cov_step reg _)
  intro h
  have free : Free G x := by
    intro a w v
    rw [right _ w _ i v] at h
    exact no_triple_succ (cov_step reg _) _ _ h
  have e := (t _ i).1.triple_covBy h
  have nz : ¬Free G z := by
    intro q
    rw [left _ u q] at e
    exact s.active _ u _ e
  unfold Free at nz
  push Not at nz
  obtain ⟨q,w,v⟩ := nz
  have next : f q ⋖ f z := by
    rw [left _ w (k.pred w u v).1,right _ w _ u v]
    exact cov_step reg _
  have eq : y = q := by
    rcases lt_trichotomy y q with a|a|a
    · exact (e.2 (m _ j _ w a) next.1).elim
    · exact a
    exact (next.2 (m _ w _ j a) e.1).elim
  exact k.fill _ i _ j _ u xy free (eq.symm ▸ v)

theorem Ladder.clearLift (k : Ladder G) (high : ∀ x ∈ G, D ≤ x) : ClearLift D G := by
  intro F low b v
  obtain ⟨a,da,ba,scr⟩ := ((least_blocks reg).stopped reg).screen v low
  obtain ⟨g,s⟩ := supply reg G low da
  obtain ⟨f,c,t⟩ := k.embed reg s high
  have clear : Clear D (G.image f) := by
    intro x i y _ h
    obtain ⟨z,j,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨r,l,w⟩ := leastPosCoreI_isLimit reg (triple_shape h).2
    exact ((t _ j).1.triple_covBy h).2 l w
  obtain ⟨h,u,m,w,z⟩ := clear_of_tests reg scr da high c
    (fun _ i => ⟨(t _ i).2.1,(t _ i).2.2.1⟩) (fun _ i => (t _ i).2.2.2) clear
  exact ⟨h,u,m,fun _ i => ⟨ba.trans_lt (w _ i).1,(w _ i).2⟩,z⟩

theorem Ladder.signed (k : Ladder G) (high : ∀ x ∈ G, D ≤ x) (bd : b < D) :
    ∃ f, Copy (botI reg) G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  obtain ⟨f,_,v,u⟩ := (k.clearLift reg high).lift ∅ (by simp) b bd
  exact ⟨f,⟨v.1,fun x _ q => ((botI_le reg x).not_gt q).elim,v.2.2⟩,u⟩

theorem Ladder.no_loss (k : Ladder G) : ¬ HighLoss D F G := by
  intro t
  exact (k.clearLift reg t.2.1).lift.no_loss
    ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)) t

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Near.copy
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Ladder.clearLift
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Ladder.signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Ladder.no_loss
