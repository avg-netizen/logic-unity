import LogicUnity.CrossRepo.ImageCoreCofinalLiftTailStages

/-!
# The first marked point that cannot be lowered

Unlike a missing finite diagram, a marked obstruction constrains just
one image even when all later images have no upper bound. At the
first such point d the entire high language admits finite signed
copies sending precisely the points before d below D. This holds
arbitrarily late below D.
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


open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg
local notation "C" => leastCoreI reg

def Marked (d : Ω) : Prop :=
  ∃ b < leastPosCoreI reg, ∃ H : Finset Ω, d ∈ H ∧ (∀ x ∈ H, leastPosCoreI reg ≤ x) ∧
    ∀ f, Copy (botI reg) H f → (∀ x ∈ H, b < f x) → leastPosCoreI reg ≤ f d

def TailSplit (d : Ω) : Prop :=
  ∀ H : Finset Ω, (∀ x ∈ H, leastPosCoreI reg ≤ x) → ∀ b < leastPosCoreI reg,
    ∃ f, Copy (botI reg) H f ∧ (∀ x ∈ H, b < f x) ∧
      ∀ x ∈ H, x < d ↔ f x < leastPosCoreI reg

theorem Marked.ge (t : Marked reg d) : D ≤ d := by
  obtain ⟨_,_,_,i,j,_⟩ := t
  exact j _ i

theorem marked_iff : ¬CofinalSignedCopy reg D ↔ ∃ d, Marked reg d := by
  constructor
  · intro no
    unfold CofinalSignedCopy at no
    push Not at no
    obtain ⟨H,high,b,v,n⟩ := no
    have ne : H.Nonempty := by
      obtain ⟨x,i,_⟩ := n id (copy_id _ _)
      exact ⟨x,i⟩
    refine ⟨H.max' ne,b,v,H,H.max'_mem ne,high,?_⟩
    intro f k l
    obtain ⟨x,i,t⟩ := n _ k
    have r := t (l _ i)
    rcases (H.le_max' x i).lt_or_eq with q|q
    · exact r.trans (k.1 _ i _ (H.max'_mem ne) q).le
    rwa [← q]
  rintro ⟨d,b,v,H,i,h,n⟩ t
  obtain ⟨f,k,l⟩ := t H h b v
  exact (l _ i).2.not_ge (n f k (fun _ j => (l _ j).1))

theorem Marked.split (t : Marked reg d) (first : ∀ x < d, ¬ Marked reg x) : TailSplit reg d := by
  intro F low c w
  obtain ⟨b,v,G,h,j,k⟩ := t
  let H := F ∪ G
  let L := F.filter (· < d)
  have sf : F ⊆ H := Finset.subset_union_left
  have sg : G ⊆ H := Finset.subset_union_right
  have high (x) (i : x ∈ H) : D ≤ x := (Finset.mem_union.mp i).elim (low _) (j _)
  have bound := max_lt v w
  have choose : ∃ f, Copy O H f ∧ (∀ x ∈ H, max b c < f x) ∧
      ∀ x ∈ L, f x < D := by
    rcases L.eq_empty_or_nonempty with m|m
    · exact ⟨id,copy_id _ _,fun _ i => bound.trans_le (high _ i),by simp [m]⟩
    have im := Finset.mem_filter.mp (L.max'_mem m)
    have e : ¬∀ f, Copy O H f → (∀ z ∈ H, max b c < f z) → D ≤ f (L.max' m) :=
      fun p => first _ im.2 ⟨_,bound,H,sf im.1,high,p⟩
    push Not at e
    obtain ⟨f,q,u,l⟩ := e
    refine ⟨f,q,u,?_⟩
    intro x i
    rcases (L.le_max' x i).lt_or_eq with o|o
    · exact (q.1 _ (sf (Finset.mem_filter.mp i).1) _ (sf im.1) o).trans l
    rwa [o]
  obtain ⟨f,q,z,y⟩ := choose
  have u := k f (copy_mono_subset q sg) (fun _ i => (max_lt_iff.mp (z _ (sg i))).1)
  refine ⟨f,copy_mono_subset q sf,fun _ i => (max_lt_iff.mp (z _ (sf i))).2,?_⟩
  intro x i
  refine ⟨fun t => y _ (Finset.mem_filter.mpr ⟨i,t⟩),fun t => lt_of_not_ge (fun dx => ?_)⟩
  apply t.not_ge
  rcases dx.lt_or_eq with s|s
  · exact u.trans (q.1 _ (sg h) _ (sf i) s).le
  rwa [← s]

theorem marked_stage (no : ¬CofinalSignedCopy reg D) :
    ∃ d, D ≤ d ∧ d < next D ∧ Marked reg d ∧ TailSplit reg d ∧ ∀ x < d, ¬Marked reg x := by
  let A := {x | Marked reg x}
  have ne : A.Nonempty := (marked_iff reg).mp no
  let d := wellFounded_lt.min A ne
  have t : Marked reg d := wellFounded_lt.min_mem A ne
  have first (x) (l : x < d) : ¬Marked reg x := fun h => wellFounded_lt.not_lt_min A h l
  have k := t.split reg first
  refine ⟨d,t.ge reg,?_,t,k,first⟩
  have dc : D < C := (leastPosCoreI_le_leastCoreI reg).lt_of_ne (fun e => no (by
    intro H high b v
    obtain ⟨f,j,l⟩ := (show CoreI D from e.symm ▸ (leastCoreI_spec reg).2.2.1) (insert b H)
    have sub := Finset.subset_insert b H
    have ib := Finset.mem_insert_self b H
    exact ⟨f,copy_param (copy_mono_subset j sub) (botI_le reg _),
      fun _ i => ⟨(j.2.1 _ ib v).symm.trans_lt (j.1 _ ib _ (sub i) (v.trans_le (high _ i))),
        l _ (sub i)⟩⟩))
  by_contra! le
  apply no
  intro H high b v
  obtain ⟨f,q,l⟩ := (show TailCovers D D (next D) from (next_D_isLeast reg dc).1) H high
  have sub (x) (i : x ∈ H) := Finset.mem_image_of_mem f i
  have hi (x) (i : x ∈ H.image f) : D ≤ x := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact (l _ j).1
  obtain ⟨g,m,u,z⟩ := k _ hi b v
  exact ⟨_,(copy_param q (botI_le reg _)).comp sub m,
    fun _ i => ⟨u _ (sub _ i),(z _ (sub _ i)).mp ((l _ i).2.trans_le le)⟩⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.marked_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Marked.split
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.marked_stage

