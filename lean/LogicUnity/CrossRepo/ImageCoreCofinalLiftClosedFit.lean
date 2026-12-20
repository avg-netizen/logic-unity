import LogicUnity.CrossRepo.ImageCoreCofinalLiftEndCut

/-!
# Positive diagrams with a prescribed closed interval

Allow the diagram to include the pivot itself. There may be
nontrivial tests ending at the pivot, and a shift keeps those
tests along with the rest of the diagram.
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


def FitsClosed (G : Finset Ω) (a b : Ω) :=
  ∃ f : Ω → Ω, (∀ x ∈ G, a ≤ f x ∧ f x ≤ b) ∧
    (∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y) ∧
    ∀ zs l, (∀ x ∈ zs, x ∈ G) → Fact zs l → Fact (zs.map f) l

theorem FitsClosed.mono (v : FitsClosed G x y) (a : d ≤ x) (b : y ≤ e) : FitsClosed G d e := by
  obtain ⟨f,k,m⟩ := v
  exact ⟨f,fun _ i => ⟨a.trans (k _ i).1,(k _ i).2.trans b⟩,m⟩

theorem Fits.closed (v : Fits G x y) : FitsClosed G x y := by
  obtain ⟨f,h,t⟩ := v
  exact ⟨f,fun _ i => ⟨(h _ i).1,(h _ i).2.le⟩,t⟩

theorem FitsClosed.open_at (v : FitsClosed G x y) (l : y < z) : Fits G x z := by
  obtain ⟨f,h,t⟩ := v
  exact ⟨f,fun _ i => ⟨(h _ i).1,(h _ i).2.trans_lt l⟩,t⟩

theorem FitsClosed.self (v : ∀ z ∈ G, x ≤ z ∧ z ≤ y) : FitsClosed G x y :=
  ⟨id,v,fun _ _ _ _ => id,fun _ _ _ h => by rwa [List.map_id]⟩

theorem FitsClosed.paired (v : FitsClosed G b y) (t : Paired a b x y) (l : b < y) : FitsClosed G a x := by
  obtain ⟨f,k,m,u⟩ := v
  let F := insert b (insert y (G.image f))
  have ib : b ∈ F := by simp [F]
  have iy : y ∈ F := by simp [F]
  have sub (z) (i : z ∈ G) : f z ∈ F := by simp [F,Finset.mem_image_of_mem f i]
  have bound (z) (i : z ∈ F) : b ≤ z ∧ z ≤ y := by
    rcases Finset.mem_insert.mp i with j|j
    · rw [j]; exact ⟨le_rfl,l.le⟩
    rcases Finset.mem_insert.mp j with e|e
    · rw [e]; exact ⟨l.le,le_rfl⟩
    obtain ⟨p,q,rfl⟩ := Finset.mem_image.mp e
    exact ⟨(k _ q).1,(k _ q).2⟩
  obtain ⟨g,j,s,h,w⟩ := t _ bound
  refine ⟨g ∘ f,?_,fun _ i _ r l => j _ (sub _ i) _ (sub _ r) (m _ i _ r l),?_⟩
  · intro z i
    refine ⟨s.ge.trans ?_,?_⟩
    exact (k _ i).1.lt_or_eq.elim (fun r => (j _ ib _ (sub _ i) r).le)
      (fun r => (congrArg g r).le)
    exact (k _ i).2.lt_or_eq.elim (fun r => (j _ (sub _ i) _ iy r).le.trans h.le)
      (fun r => (congrArg g r).le.trans h.le)
  intro zs n e c
  rw [← List.map_map]
  apply w _ _ _ (u _ _ e c)
  intro z i
  obtain ⟨p,r,rfl⟩ := List.mem_map.mp i
  exact sub _ (e _ r)

theorem FitsClosed.lower (w : FitsClosed G x y) (v : Pin x y) (a : b < x) : FitsClosed G b x := by
  obtain ⟨f,k,m,u⟩ := w
  let F := insert b (G.image f)
  have ib : b ∈ F := Finset.mem_insert_self _ _
  have sub (z) (i : z ∈ G) : f z ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)
  have lim (z) (i : z ∈ F) : z ≤ y := by
    rcases Finset.mem_insert.mp i with e|e
    · exact (e.trans_lt (a.trans v.lt)).le
    obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp e
    exact (k _ r).2
  obtain ⟨g,j,_,bh⟩ := v.test lim
  refine ⟨g ∘ f,fun _ i => ⟨(j.2.1 _ ib a).ge.trans
    (j.1 _ ib _ (sub _ i) (a.trans_le (k _ i).1)).le,bh _ (sub _ i)⟩,
    fun _ i _ r l => j.1 _ (sub _ i) _ (sub _ r) (m _ i _ r l),?_⟩
  intro zs n e c
  rw [← List.map_map]
  apply j.2.2 _ _ _ (u _ _ e c)
  intro z i
  obtain ⟨p,r,rfl⟩ := List.mem_map.mp i
  exact sub _ (e _ r)

def ClosedRoom (G : Finset Ω) (x : Ω) := ∃ y, Pin x y ∧ FitsClosed G x y

theorem PinRoom.closed (k : PinRoom G x) : ClosedRoom G x := by
  obtain ⟨y,h,u⟩ := k
  exact ⟨y,h,u.closed⟩

theorem ClosedRoom.lower (k : ClosedRoom G x) (l : b < x) : FitsClosed G b x := by
  obtain ⟨y,h,u⟩ := k
  exact u.lower h l

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FitsClosed.paired
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FitsClosed.lower
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ClosedRoom.lower

