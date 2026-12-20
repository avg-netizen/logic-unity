import LogicUnity.CrossRepo.ImageCoreCofinalLiftRootedLoss

/-!
# Generating finite high diagrams from the first point

Every high point either terminates a triple from the high interval
or is pinned by D. Descending through the first possibility and
adjoining one successor in the second gives a finite enlargement in
which each point comes directly from earlier points. No enlargement
above an original terminal maximum is needed.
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

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

def Ends (H : Finset Ω) (x : Ω) := ∃ u ∈ H, ∃ v ∈ H, Fact [u,v,x] 1

theorem Ends.mono (t : Ends H x) (s : H ⊆ G) : Ends G x := by
  obtain ⟨u,m,v,n,h⟩ := t
  exact ⟨u,s m,v,s n,h⟩

structure Generated (d : Ω) (H : Finset Ω) : Prop where
  root : d ∈ H
  high : ∀ x ∈ H, d ≤ x
  step : ∀ x ∈ H, d < x → (Pin d x ∧ stepUp reg x ∈ H ∧ BlankAt d x) ∨ Ends H x

theorem Generated.union (v : Generated reg d H) (t : Generated reg d G) :
    Generated reg d (H ∪ G) := by
  refine ⟨Finset.mem_union_left _ v.root,
    fun _ i => (Finset.mem_union.mp i).elim (v.high _) (t.high _),?_⟩
  intro x i l
  rcases Finset.mem_union.mp i with u|u
  · exact (v.step _ u l).imp (And.imp_right (And.imp_left (Finset.mem_union_left _)))
      (fun m => m.mono Finset.subset_union_left)
  exact (t.step _ u l).imp (And.imp_right (And.imp_left (Finset.mem_union_right _)))
    (fun m => m.mono Finset.subset_union_right)

theorem Generated.add (v : Generated reg d G) (t : Ends G x) :
    Generated reg d (insert x G) := by
  have e : d ≤ x := by
    obtain ⟨u,i,z,_,m⟩ := t
    exact (v.high _ i).trans ((triple_shape m).1.trans (triple_shape m).2).le
  refine ⟨Finset.mem_insert_of_mem v.root,fun _ i =>
    (Finset.mem_insert.mp i).elim (fun h => e.trans_eq h.symm) (v.high _),?_⟩
  intro y i l
  rcases Finset.mem_insert.mp i with rfl|j
  · exact Or.inr (t.mono (Finset.subset_insert _ _))
  exact (v.step _ j l).imp (And.imp_right (And.imp_left Finset.mem_insert_of_mem))
    (fun m => m.mono (Finset.subset_insert _ _))

theorem Generated.linked (v : Generated reg d H) : Linked H := by
  intro L R e u w t
  subst H
  have root : d ∈ L := by
    obtain ⟨z,j⟩ := u
    exact (Finset.mem_union.mp v.root).resolve_right fun g =>
      (t z j d g).not_ge (v.high _ (Finset.mem_union_left _ j))
  let x := R.min' w
  have i : x ∈ R := R.min'_mem w
  have j := Finset.mem_union_right L i
  have dx := t _ root _ i
  rcases v.step _ j dx with h|h
  · have m := (cov_step reg x).1
    exact ⟨d,root,x,j,_,(Finset.mem_union.mp h.2.1).resolve_left
      (fun a => m.asymm (t _ a _ i)),h.1.at_succ (cov_step reg _)⟩
  obtain ⟨a,f,b,k,s⟩ := h
  have ax := (triple_shape s).1.trans (triple_shape s).2
  exact ⟨a,(Finset.mem_union.mp f).resolve_right (fun y => ax.not_ge (R.min'_le _ y)),b,k,x,i,s⟩

theorem generated_singleton (d : Ω) : Generated reg d {d} := by
  exact ⟨Finset.mem_singleton_self _,by simp,by simp⟩

def Available (reg : Reg Ω) (p x : Ω) :=
  x < p ∨ x = leastPosCoreI reg ∨ (x ≤ p ∧ ¬BlankAt (leastPosCoreI reg) x)

theorem generated_point (dx : D ≤ x) (xp : x ≤ p) (allow : Available reg p x) :
    ∃ H, Generated reg D H ∧ x ∈ H ∧ ∀ y ∈ H, y ≤ p := by
  classical
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases dx.eq_or_lt with e|e
    · subst x
      exact ⟨_,generated_singleton reg _,Finset.mem_singleton_self _,by simpa⟩
    by_cases h : BlankAt D x
    · have l : x < p := allow.resolve_right (fun k => k.elim e.ne' (fun z => z.2 h))
      have pin := pin_of_blank (separates_D reg) le_rfl e (cov_step reg _)
        ⟨e.le,Local.of_covers (leastPosCoreI_posCoreI reg)⟩ h
      let H := ({D,x,stepUp reg x} : Finset Ω)
      have r : x < stepUp reg x := (cov_step reg _).1
      have b : stepUp reg x ≤ p := le_of_not_gt fun u => (cov_step reg _).2 l u
      have m : Generated reg D H := by
        refine ⟨by simp [H],by simp [H,e.le,(e.trans r).le],?_⟩
        intro y i a
        simp only [H,Finset.mem_insert,Finset.mem_singleton] at i
        rcases i with j|j|j
        · exact (a.ne' j).elim
        · rw [j]
          exact .inl ⟨pin,by simp [H],h⟩
        rw [j]
        exact .inr ⟨D,by simp [H],x,by simp [H],pin.at_succ (cov_step reg _)⟩
      exact ⟨H,m,by simp [H],by simp [H,e.le.trans xp,xp,b]⟩
    unfold BlankAt at h
    push Not at h
    obtain ⟨a,da,b,t⟩ := h
    obtain ⟨ab,bx⟩ := triple_shape t
    have ax := ab.trans bx
    obtain ⟨A,u,i,q⟩ := ih _ ax da (ax.le.trans xp) (.inl (ax.trans_le xp))
    obtain ⟨B,v,j,s⟩ := ih _ bx (da.trans ab.le) (bx.le.trans xp) (.inl (bx.trans_le xp))
    have k : Ends (A ∪ B) x :=
      ⟨_,Finset.mem_union_left _ i,_,Finset.mem_union_right _ j,t⟩
    refine ⟨_,(u.union reg v).add reg k,Finset.mem_insert_self _ _,?_⟩
    intro y z
    exact (Finset.mem_insert.mp z).elim (fun h => h.le.trans xp)
      (fun m => (Finset.mem_union.mp m).elim (q _) (s _))

theorem generated_hull (high : ∀ x ∈ G, D ≤ x) (dp : D ≤ p)
    (bound : ∀ x ∈ G, x ≤ p) (allow : ∀ x ∈ G, Available reg p x) :
    ∃ H, Generated reg D H ∧ G ⊆ H ∧ ∀ y ∈ H, y ≤ p := by
  induction G using Finset.induction_on with
  | empty => exact ⟨_,generated_singleton reg _,Finset.empty_subset _,by simpa⟩
  | @insert x G _ ih =>
    have s := Finset.subset_insert x G
    have i := Finset.mem_insert_self x G
    obtain ⟨H,u,j,t⟩ := ih (fun _ i => high _ (s i)) (fun _ i => bound _ (s i))
      (fun _ i => allow _ (s i))
    obtain ⟨L,v,m,n⟩ := generated_point reg (high _ i) (bound _ i) (allow _ i)
    exact ⟨_,u.union reg v,Finset.insert_subset (Finset.mem_union_right _ m)
      (j.trans Finset.subset_union_left),fun _ q => (Finset.mem_union.mp q).elim (t _) (n _)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.linked
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.generated_point
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.generated_hull
