import LogicUnity.CrossRepo.ImageCoreCofinalLiftClosure
import LogicUnity.CrossRepo.ImageCoreInvariant

/-!
# Core points retaining a countable family of values

For diagrams consisting of points with countable initial segments,
a countable tag at each coordinate can be retained as well as all signs.
The resulting cut is itself an ordinary signed core for all diagrams.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {T : Type v}
variable {a b c d z p q r x y : Ω} {F G : Finset Ω} {f : Ω → Ω}

omit [WellFoundedLT Ω] in
def Small (F : Finset Ω) := ∀ x ∈ F, (Set.Iio x).Countable

def Tagged (tag : Ω → T) (a : Ω) :=
  ∀ F : Finset Ω, Small F → ∃ f, Copy a F f ∧ (∀ x ∈ F, f x < a) ∧
    ∀ x ∈ F, tag (f x) = tag x

theorem tag_copy (tag : Ω → T) (t : tau a F = tau a G)
    (u : (F.sort (· ≤ ·)).map tag = (G.sort (· ≤ ·)).map tag) :
    ∃ f, Copy a F f ∧ (∀ x ∈ F, f x ∈ G) ∧ ∀ x ∈ F, tag (f x) = tag x := by
  obtain ⟨g,h,k⟩ := tau_copy t
  have mono : ((F.sort (· ≤ ·)).map g).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact F.sortedLT_sort.pairwise.imp_of_mem fun hx hy =>
      h.1 _ ((Finset.mem_sort _).mp hx) _ ((Finset.mem_sort _).mp hy)
  have sub : ((F.sort (· ≤ ·)).map g).Sublist (G.sort (· ≤ ·)) := by
    refine List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset (mono.imp ne_of_lt) ?_) mono G.sortedLT_sort.pairwise
    intro x i
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp i
    exact (Finset.mem_sort _).mpr (k _ ((Finset.mem_sort _).mp j))
  have eq := sub.eq_of_length (by rw [List.length_map]; exact congrArg Prod.fst t)
  rw [← eq,List.map_map] at u
  exact ⟨g,h,k,fun x i => (List.map_inj_left.mp u _ ((Finset.mem_sort _).mpr i)).symm⟩

variable (reg : Reg Ω)
include reg

theorem tagged_step [Countable T] (tag : Ω → T) (ca : (Set.Iio a).Countable) :
    ∃ b, a < b ∧ (Set.Iio b).Countable ∧
      ∀ F : Finset Ω, Small F → ∃ f, Copy a F f ∧ (∀ x ∈ F, f x < b) ∧
        ∀ x ∈ F, tag (f x) = tag x := by
  classical
  let code (F : {F : Finset Ω // Small F}) := (tau a F.1,(F.1.sort (· ≤ ·)).map tag)
  have count : (Set.range code).Countable := by
    refine ((tau_countable ca).prod (Set.countable_univ (α:=List T))).mono ?_
    rintro _ ⟨F,rfl⟩
    exact ⟨⟨_,rfl⟩,Set.mem_univ _⟩
  haveI := count.to_subtype
  have rep : ∀ t : Set.range code, ∃ G, code G = t.1 := fun t => t.2
  choose A hA using rep
  let S : Set Ω := {a} ∪ ⋃ t, ((A t).1 : Set Ω)
  have cS : S.Countable := (Set.countable_singleton _).union
    (Set.countable_iUnion fun t => (A t).1.countable_toSet)
  have cs (x) (i : x ∈ S) : (Set.Iio x).Countable := by
    rcases i with j|j
    · rwa [Set.mem_singleton_iff.mp j]
    obtain ⟨t,e⟩ := Set.mem_iUnion.mp j
    exact (A t).2 _ e
  obtain ⟨b,l,w,_⟩ := exists_bound reg cS cs
  refine ⟨b,l _ (.inl rfl),w,?_⟩
  intro F k
  let t : Set.range code := ⟨code ⟨F,k⟩,⟨F,k⟩,rfl⟩
  obtain ⟨f,u,v,m⟩ := tag_copy (a:=a) (F:=F) (G:=(A t).1) tag
    (congrArg Prod.fst (hA t).symm) (congrArg Prod.snd (hA t).symm)
  exact ⟨f,u,fun _ i => l _ (.inr (Set.mem_iUnion.mpr ⟨t,v _ i⟩)),m⟩

theorem exists_tagged [Countable T] (tag : Ω → T) (ca : (Set.Iio a).Countable) :
    ∃ b, a < b ∧ (Set.Iio b).Countable ∧ Tagged tag b := by
  classical
  let A : ℕ → {x : Ω // (Set.Iio x).Countable} := fun n =>
    Nat.rec ⟨a,ca⟩ (fun _ x => ⟨(tagged_step reg tag x.2).choose,
      (tagged_step reg tag x.2).choose_spec.2.1⟩) n
  have lt (n : ℕ) : (A n).1 < (A (n+1)).1 := (tagged_step reg tag (A n).2).choose_spec.1
  have mono : StrictMono fun n => (A n).1 := strictMono_nat_of_lt_succ lt
  obtain ⟨b,u,w,l⟩ := exists_bound reg (Set.countable_range fun n => (A n).1)
    (by rintro _ ⟨n,rfl⟩; exact (A n).2)
  refine ⟨b,u _ ⟨0,rfl⟩,w,?_⟩
  intro F cf
  have e : ∃ n, ∀ x ∈ F, x < b → x < (A n).1 := by
    clear cf
    induction F using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert x F _ ih =>
      obtain ⟨n,h⟩ := ih
      by_cases v : x < b
      · obtain ⟨_,⟨m,rfl⟩,le⟩ := l _ v
        refine ⟨max (m+1) n,fun y i j => ?_⟩
        rcases Finset.mem_insert.mp i with eq|q
        · exact (eq.trans_le le).trans_lt ((lt _).trans_le (mono.monotone (le_max_left (m+1) n)))
        exact (h _ q j).trans_le (mono.monotone (le_max_right (m+1) n))
      exact ⟨n,fun _ i j => h _ ((Finset.mem_insert.mp i).resolve_left
        (fun q => v (q.symm.trans_lt j))) j⟩
  obtain ⟨n,m⟩ := e
  obtain ⟨f,cg,v,t⟩ := (tagged_step reg tag (A n).2).choose_spec.2.2 F cf
  exact ⟨f,⟨cg.1,fun p i t => cg.2.1 p i (m p i t),cg.2.2⟩,
    fun _ i => (v _ i).trans (u _ ⟨n+1,rfl⟩),t⟩

theorem Tagged.core {tag : Ω → T} (k : Tagged tag a) (ca : (Set.Iio a).Countable) :
    CoreI a := by
  intro F
  obtain ⟨f,cg,v⟩ := ImageCore.reflect reg ca F
  have s : Small (F.image f) := by
    intro x i
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact v _ j
  obtain ⟨g,ch,l,_⟩ := k _ s
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨g ∘ f,cg.comp sub ch,fun _ i => l _ (sub _ i)⟩

theorem exists_tagged_core [Countable T] (tag : Ω → T) (ca : (Set.Iio a).Countable) :
    ∃ b, a < b ∧ (Set.Iio b).Countable ∧ CoreI b ∧ Tagged tag b := by
  obtain ⟨b,e,u,v⟩ := exists_tagged reg tag ca
  exact ⟨b,e,u,v.core reg u,v⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tag_copy
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.exists_tagged_core
