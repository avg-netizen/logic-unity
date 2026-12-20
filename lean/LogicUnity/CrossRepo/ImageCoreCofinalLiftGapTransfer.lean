import LogicUnity.CrossRepo.ImageCoreCofinalLiftEndpointComparison

/-!
# Moving finite positive diagrams through a joint row

A placement in any one gap between consecutive proper labels
can be moved into the half-open interval from the head to the
first pivot. Repeated shifts move both ends of a gap at once.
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


def Fits (G : Finset Ω) (a b : Ω) :=
  ∃ f : Ω → Ω, (∀ x ∈ G, a ≤ f x ∧ f x < b) ∧
    (∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y) ∧
    ∀ zs l, (∀ x ∈ zs, x ∈ G) → Fact zs l → Fact (zs.map f) l

theorem Fits.mono (v : Fits G x y) (a : d ≤ x) (b : y ≤ e) : Fits G d e := by
  obtain ⟨f,k,m⟩ := v
  exact ⟨f,fun _ i => ⟨a.trans (k _ i).1,(k _ i).2.trans_le b⟩,m⟩

theorem Fits.paired (v : Fits G b y) (t : Paired a b x y) (l : b < y) : Fits G a x := by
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
    exact ⟨(k _ q).1,(k _ q).2.le⟩
  obtain ⟨g,j,s,h,w⟩ := t _ bound
  refine ⟨g ∘ f,?_,fun _ i _ r l => j _ (sub _ i) _ (sub _ r) (m _ i _ r l),?_⟩
  · intro z i
    refine ⟨s.ge.trans ?_,(j _ (sub _ i) _ iy (k _ i).2).trans_eq h⟩
    exact (k _ i).1.lt_or_eq.elim (fun r => (j _ ib _ (sub _ i) r).le)
      (fun r => (congrArg g r).le)
  intro zs n e c
  rw [← List.map_map]
  apply w _ _ _ (u _ _ e c)
  intro z i
  obtain ⟨p,r,rfl⟩ := List.mem_map.mp i
  exact sub _ (e _ r)

theorem Fits.lower (w : Fits G x y) (v : Pin x y) (a : b < x) : Fits G b x := by
  obtain ⟨f,k,m,u⟩ := w
  let F := insert b (G.image f)
  have ib : b ∈ F := Finset.mem_insert_self _ _
  have sub (z) (i : z ∈ G) : f z ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)
  have lim (z) (i : z ∈ F) : z < y := by
    rcases Finset.mem_insert.mp i with e|e
    · exact e.trans_lt (a.trans v.lt)
    obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp e
    exact (k _ r).2
  obtain ⟨g,j,bh⟩ := v.reach.2 _ lim
  refine ⟨g ∘ f,fun _ i => ⟨(j.2.1 _ ib a).ge.trans
    (j.1 _ ib _ (sub _ i) (a.trans_le (k _ i).1)).le,bh _ (sub _ i)⟩,
    fun _ i _ r l => j.1 _ (sub _ i) _ (sub _ r) (m _ i _ r l),?_⟩
  intro zs n e c
  rw [← List.map_map]
  apply j.2.2 _ _ _ (u _ _ e c)
  intro z i
  obtain ⟨p,r,rfl⟩ := List.mem_map.mp i
  exact sub _ (e _ r)

theorem gap_transfer (h : Fact (zs ++ [c]) l) (a : l < zs.length)
    (n : ℕ) (i : n+1 < zs.length) (v : Fits G zs[n] zs[n+1]) :
    Fits G zs[0] zs[l] := by
  have pw := (List.pairwise_append.mp (fact_shape h).1).1
  have lpos := (fact_shape h).2.1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n l with b|b
    · exact v.mono (low_of_at pw (by omega) (Nat.zero_le _) le_rfl)
        (low_of_at pw a (by omega) le_rfl)
    have t : Paired zs[n-l] zs[n] zs[n-l+1] zs[n+1] := by
      apply paired (i:=n-l) (j:=n-l+1) h
      all_goals rw [List.getElem?_eq_getElem (by omega)] <;> congr 2 <;> omega
    exact ih (n-l) (by omega) (by omega)
      (v.paired t (List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)))


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Fits.paired
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Fits.lower
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.gap_transfer

