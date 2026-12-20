import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstTests

/-!
# Closing the list of root pins

Choose a first point passing the true tests of a finite prescribed
part. No rooted positive placement of that part above the first point
can sit strictly before another incoming pin from the same point.
Witnesses for the prescribed pins are allowed to end at that very
last pin.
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


theorem Witnessed.passes (w : Witnessed d G H) (id : d ∈ G) (sub : G ⊆ A)
    (high : ∀ z ∈ G, d ≤ z) (t : Trace x H A F f) : Passes d (f d) G := by
  have k : PosCopy d G f := ⟨fun _ i _ j => t.strict _ (sub i) _ (sub j),
    fun _ i l => (l.not_ge (high _ i)).elim,fun _ _ s => t.positive _ _ (fun _ i => sub (s _ i))⟩
  apply passes_of_positive id k
  intro y i p
  obtain ⟨z,j,u⟩ := w.2 y i p
  by_cases a : z ∈ A
  · exact ⟨f z,t.positive [d,y,z] 1 (by simp [sub id,sub i,a]) u⟩
  exact ⟨x,t.endrow [d,y] 1 (by simp [sub id,sub i]) _ j a u⟩

theorem FirstTests.closes (v : FirstTests d x p G F) (id : d ∈ G)
    (w : Witnessed d G H) (high : ∀ z ∈ G, d ≤ z) (sub : G ⊆ A) : ¬ Echo x H A := by
  intro u
  obtain ⟨a,j⟩ := v.prev
  obtain ⟨f,k⟩ := u (insert a F) (fun _ m =>
    ((Finset.mem_insert.mp m).elim (fun h => h.trans_lt j.1) (v.low _)).trans_le v.above)
  have l : p ≤ f d :=
    le_of_not_gt fun t => j.2 (k.high _ (sub id) _ (Finset.mem_insert_self _ _)) t
  have t : Tests F d (f d) := fun _ _ r =>
    (k.test _ (sub id)).subset (Finset.subset_insert _ _) _ _ (v.test _ _ r)
  exact (k.low _ (sub id)).not_ge (v.least _ l t (w.passes id sub high k))

def Rooted (d : Ω) (G : Finset Ω) (f : Ω → Ω) :=
  PosCopy d G f ∧ ∀ z ∈ G, Pin d z → Pin (f d) (f z)

theorem Rooted.shift (u : Rooted d G f) (id : d ∈ G) (high : ∀ z ∈ G, d ≤ z)
    (v : Pin x y) (dx : x ≤ f d) (lim : ∀ z ∈ G, f z < y) (low : ∀ z ∈ F, z < x)
    (reg : Reg Ω) :
    ∃ g, Rooted d G g ∧ (∀ z ∈ G, g z < x) ∧ (∀ z ∈ F, z < g d) ∧ Tests F x (g d) := by
  let A := insert y (G.image f ∪ (G.image f).image (stepUp reg))
  have sub (z) (i : z ∈ G) : f z ∈ A := by simp [A,Finset.mem_image_of_mem f i]
  have ge (z) (i : z ∈ G) : x ≤ f z := dx.trans ((high _ i).lt_or_eq.elim
    (fun l => (u.1.1 _ id _ i l).le) (fun l => (congrArg f l).le))
  have t (z) (i : z ∈ A) : x ≤ z ∧ z ≤ y := by
    rcases Finset.mem_insert.mp i with e|j
    · rw [e]; exact ⟨v.lt.le,le_rfl⟩
    rcases Finset.mem_union.mp j with a|a
    · obtain ⟨q,b,rfl⟩ := Finset.mem_image.mp a
      exact ⟨ge _ b,(lim _ b).le⟩
    obtain ⟨r,b,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨q,c,rfl⟩ := Finset.mem_image.mp b
    have cov := cov_step reg (f q)
    exact ⟨(ge _ c).trans cov.1.le,le_of_not_gt fun l => cov.2 (lim _ c) l⟩
  obtain ⟨g,k,e,b,j⟩ := v.coherent (G:=A) low (Finset.mem_insert_self _ _) t
  refine ⟨g ∘ f,⟨⟨fun _ i _ m l => k.1 _ (sub _ i) _ (sub _ m) (u.1.1 _ i _ m l),
    fun _ i l => (l.not_ge (high _ i)).elim,?_⟩,?_⟩,
    fun _ i => (k.1 _ (sub _ i) _ (Finset.mem_insert_self _ _) (lim _ i)).trans_eq e,
    fun _ i => b _ i _ (sub _ id),?_⟩
  · intro xs n a h
    rw [← List.map_map]
    apply k.2.2 _ _ _ (u.1.2.2 _ _ a h)
    intro z i
    obtain ⟨p,w,rfl⟩ := List.mem_map.mp i
    exact sub _ (a _ w)
  · intro z i p
    have m : stepUp reg (f z) ∈ A := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem f i)))
    exact ⟨_,k.2.2 [f d,f z,stepUp reg (f z)] 1 (by simp [sub _ id,sub _ i,m])
      ((u.2 _ i p).at_succ (cov_step reg _))⟩
  exact fun _ _ h => j _ (sub _ id) _ _ ⟨h.1,lift_fact (v.reach.trim dx (lim _ id).le) h.2⟩

theorem FirstTests.last_pin (v : FirstTests d x p G F) (id : d ∈ G)
    (high : ∀ z ∈ G, d ≤ z) (u : Rooted d G f) (dx : x ≤ f d)
    (lim : ∀ z ∈ G, f z < y) (reg : Reg Ω) : ¬ Pin x y := by
  intro k
  obtain ⟨a,j⟩ := v.prev
  obtain ⟨g,m,l,r,b⟩ := u.shift id high k dx lim (F:=insert a F)
    (fun _ i => ((Finset.mem_insert.mp i).elim
      (fun h => h.trans_lt j.1) (v.low _)).trans_le v.above) reg
  have pg : p ≤ g d := le_of_not_gt fun t => j.2 (r _ (Finset.mem_insert_self _ _)) t
  have test : Tests F d (g d) := fun _ _ h =>
    b.subset (Finset.subset_insert _ _) _ _ (v.test _ _ h)
  exact (l _ id).not_ge (v.least _ pg test (passes_of_positive id m.1 m.2))


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstTests.closes
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Rooted.shift
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstTests.last_pin
