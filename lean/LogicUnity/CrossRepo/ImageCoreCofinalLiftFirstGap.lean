import LogicUnity.CrossRepo.ImageCoreCofinalLiftRecurrence

/-!
# A first failing roof for signed copies

Use the same first-occurrence argument for a missing cofinal copy
and for the original parameterized signed core problem. In both
cases the failing diagram can be taken strictly below the least
signed core. At its roof one gets a finite positive obstruction or
a recurring failure of completion at an actual prefix of the diagram.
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

variable {I : Set Ω}

/-- All points of the input are between d and p. The points below a
are fixed, and the image must lie in I. -/
def Gap (d a : Ω) (I : Set Ω) (p : Ω) : Prop :=
  ∃ G : Finset Ω, (∀ x ∈ G, d ≤ x ∧ x ≤ p) ∧
    ∀ f, Copy a G f → (∀ x ∈ G, f x ∈ I) → False

def FirstGap (d a : Ω) (I : Set Ω) (p : Ω) : Prop :=
  Gap d a I p ∧ ∀ y < p, ¬ Gap d a I y

theorem Gap.first (v : Gap d a I p) : ∃ y ≤ p, FirstGap d a I y :=
  by
    let S := {y | Gap d a I y}
    have n : S.Nonempty := ⟨p,v⟩
    exact ⟨_,wellFounded_lt.min_le (s:=S) v,wellFounded_lt.min_mem S n,
      fun _ l h => wellFounded_lt.not_lt_min S h l⟩

theorem Gap.ge (v : Gap d a I p) : d ≤ p := by
  obtain ⟨G,lim,no⟩ := v
  by_contra! l
  exact no id (copy_id _ G) (fun _ i => (l.not_ge ((lim _ i).1.trans (lim _ i).2)).elim)

theorem Gap.after_copy (lim : ∀ x ∈ G, d ≤ f x ∧ f x ≤ p)
    (no : ∀ g, Copy a G g → (∀ x ∈ G, g x ∈ I) → False)
    (t : Copy a G f) : Gap d a I p := by
  have sub (x) (i : x ∈ G) := Finset.mem_image_of_mem f i
  refine ⟨G.image f,?_,fun _ j k => no _ (t.comp sub j) (fun _ i => k _ (sub _ i))⟩
  intro y j
  obtain ⟨x,i,rfl⟩ := Finset.mem_image.mp j
  exact lim _ i

theorem copy_param (t : Copy c F f) (l : a ≤ c) : Copy a F f :=
  ⟨t.1,fun _ i k => t.2.1 _ i (k.trans_le l),t.2.2⟩

theorem FirstGap.below (v : FirstGap d a I p) (core : CoreI c)
    (ac : a ≤ c) (dc : d < c) : p < c := by
  obtain ⟨G,lim,no⟩ := v.1
  obtain ⟨f,k,h⟩ := core (insert d G)
  have sub := Finset.subset_insert d G
  have idm : d ∈ insert d G := Finset.mem_insert_self _ _
  have hd := k.2.1 _ idm dc
  have ne : (insert d G).Nonempty := ⟨d,idm⟩
  let t := (insert d G).max' ne
  have hi : t ∈ insert d G := Finset.max'_mem _ _
  have out (x) (i : x ∈ G) : d ≤ f x ∧ f x ≤ f t := by
    constructor
    · rcases (lim _ i).1.lt_or_eq with l|rfl
      exacts [(hd.symm.trans_lt (k.1 _ idm _ (sub i) l)).le,hd.ge]
    rcases (show x ≤ t from Finset.le_max' _ _ (sub i)).lt_or_eq with l|rfl
    exacts [(k.1 _ (sub i) _ hi l).le,le_rfl]
  have z := Gap.after_copy out no (copy_param (copy_mono_subset k sub) ac)
  exact lt_of_le_of_lt (le_of_not_gt fun l => v.2 _ l z) (h _ hi)

/-- The prefix can be kept literally, including already fixed
parameters. A single extra marker guarantees that a replacement stays
in the allowed interval of inputs. -/
theorem FirstGap.record (v : FirstGap d a I p) (dp : d < p) (ap : a ≤ p) :
    ∃ G : Finset Ω, (∀ x ∈ G, d ≤ x ∧ x ≤ p) ∧
      (∀ f, Copy a G f → (∀ x ∈ G, f x ∈ I) → False) ∧
      p ∈ G ∧ Fresh p (insert d (G.erase p)) := by
  obtain ⟨G,lim,no⟩ := v.1
  let L := insert d (G.erase p)
  have low (x) (i : x ∈ L) : x < p := by
    rcases Finset.mem_insert.mp i with rfl|j
    · exact dp
    obtain ⟨u,h⟩ := Finset.mem_erase.mp j
    exact lt_of_le_of_ne (lim _ h).2 u
  have sub : G ⊆ insert p L := by
    intro x i
    by_cases b : x = p
    exacts [Finset.mem_insert.mpr (.inl b),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨b,i⟩))]
  refine ⟨G,lim,no,?_,low,?_⟩
  · by_contra k
    have ne : L.Nonempty := ⟨d,Finset.mem_insert_self _ _⟩
    apply v.2 _ (low _ (L.max'_mem ne))
    exact ⟨G,fun _ i => ⟨(lim _ i).1,Finset.le_max' _ _
      ((Finset.mem_insert.mp (sub i)).resolve_left (fun e => k (e ▸ i)))⟩,no⟩
  intro y l up eq
  have t := copy_param (copy_mono_subset (endpoint_copy eq low up) sub) ap
  apply v.2 _ l
  apply Gap.after_copy _ no t
  intro x i
  rcases Finset.mem_insert.mp (sub i) with rfl|j
  · rw [endpoint_eq]
    exact ⟨(up _ (Finset.mem_insert_self _ _)).le,le_rfl⟩
  rw [endpoint_fix (low _ j)]
  exact ⟨(lim _ i).1,(up _ j).le⟩

theorem FirstGap.alt (v : FirstGap d a I p) (dp : d < p) (ap : a ≤ p) (reg : Reg Ω) :
    (∃ F, FreshPos p F) ∨
      (Active p ∧ ∃ G : Finset Ω, (∀ x ∈ G, d ≤ x ∧ x ≤ p) ∧
        (∀ f, Copy a G f → (∀ x ∈ G, f x ∈ I) → False) ∧ p ∈ G ∧
        ∃ xs l, (∀ x ∈ xs, x ∈ insert d (G.erase p)) ∧ LostCompletion p xs l) := by
  rcases Classical.em (Active p) with t|t
  · obtain ⟨G,u,b,i,w⟩ := v.record dp ap
    exact .inr ⟨t,G,u,b,i,w.loss t⟩
  exact .inl ((inactive_iff reg).mp t)

theorem LostCompletion.after (u : LostCompletion p xs l) (s : Stopped d)
    (low : ∀ x ∈ xs, d ≤ x) : ∀ x ∈ xs, d < x := by
  cases xs with
  | nil => simp
  | cons y xs =>
    have dy := (low y List.mem_cons_self).lt_of_ne (fun e =>
      stopped_no_escape s p (e.symm ▸ u.escapes y rfl))
    intro x i
    have pw := (List.pairwise_append.mp u.basic.1.1).1
    exact (List.mem_cons.mp i).elim (fun e => dy.trans_eq e.symm)
      (fun j => dy.trans (List.pairwise_cons.mp pw |>.1 x j))

theorem FirstGap.stopped_alt (v : FirstGap d a I p) (dp : d < p) (ap : a ≤ p)
    (s : Stopped d) (reg : Reg Ω) :
    (∃ F, FreshPos p F) ∨
      (Active p ∧ ∃ G : Finset Ω, (∀ x ∈ G, d ≤ x ∧ x ≤ p) ∧
        (∀ f, Copy a G f → (∀ x ∈ G, f x ∈ I) → False) ∧ p ∈ G ∧
        ∃ xs l, (∀ x ∈ xs, x ∈ G ∧ d < x ∧ x < p) ∧ LostCompletion p xs l) := by
  rcases v.alt dp ap reg with m|⟨t,G,b,n,i,zs,l,u,k⟩
  · exact .inl m
  have h (x) (j : x ∈ zs) : d ≤ x :=
    (Finset.mem_insert.mp (u _ j)).elim (fun e => e.ge)
      (fun q => (b _ (Finset.mem_of_mem_erase q)).1)
  refine .inr ⟨t,G,b,n,i,zs,l,fun x j => ?_,k⟩
  have r := k.after s h _ j
  exact ⟨Finset.mem_of_mem_erase ((Finset.mem_insert.mp (u _ j)).resolve_left r.ne'),
    r,k.returns.recurs.below _ j⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.first
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstGap.below
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstGap.record
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstGap.stopped_alt

