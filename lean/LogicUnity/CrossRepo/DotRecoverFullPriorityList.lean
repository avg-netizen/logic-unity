import LogicUnity.CrossRepo.DotRecoverFullPriorityGlobal
import Mathlib.Data.Finset.Sort

namespace LogicUnity.CrossRepo.DotRecoverFullPriority
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace SignOrder
variable (S : SignOrder ι)

theorem beats_asymm {i j : ι} (H : S.beats i j) : ¬S.beats j i :=
  fun K=>S.beats_irrefl i (S.beats_trans H K)

/-- The priority relation gives a genuine strict linear order on
coordinate positions. This extracts an actual ordered list rather
than assuming a maximum priority is already supplied. -/
theorem priority_max (F : Finset ι) (H : F.Nonempty) :
    ∃ i∈F,∀ j∈F,j≠i→S.beats i j := by
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty H).elim
  | @insert a F Fresh IH =>
    by_cases Empty : F=∅
    · subst F
      exact ⟨a,by simp,fun j J N=>(N (Finset.mem_singleton.mp J)).elim⟩
    · obtain ⟨i,I,Best⟩ := IH (Finset.nonempty_iff_ne_empty.mpr Empty)
      have N : a≠i := fun E=>Fresh (E ▸ I)
      rcases S.beats_total N with A|B
      · refine ⟨a,by simp,fun j J N' =>?_⟩
        have M := (Finset.mem_insert.mp J).resolve_left N'
        by_cases E : j=i
        · rwa [E]
        · exact S.beats_trans A (Best j M E)
      · refine ⟨i,Finset.mem_insert_of_mem I,fun j J N'=>?_⟩
        rcases Finset.mem_insert.mp J with E|M
        · simpa [E] using B
        · exact Best j M N'

theorem priority_max_unique {F : Finset ι} {i j : ι} (I : i∈F) (J : j∈F)
    (Hi : ∀ k∈F,k≠i→S.beats i k) (Hj : ∀ k∈F,k≠j→S.beats j k) : i=j := by
  by_contra N
  exact (S.beats_asymm (Hi j J (Ne.symm N))) (Hj i I N)

/-- Every distinct pair has a unique decisive coordinate. -/
theorem decisive_exists (x y : ι→ℚ) (H : x≠y) :
    ∃! i, x i≠y i ∧ ∀ j,x j≠y j→j≠i→S.beats i j := by
  classical
  let F := Finset.univ.filter (fun i=>x i≠y i)
  have NE : F.Nonempty := by
    by_contra! E
    apply H
    funext i
    by_contra N
    have M : i∈F := by simp [F,N]
    rw [E] at M
    exact Finset.notMem_empty i M
  obtain ⟨i,I,Hi⟩ := priority_max S F NE
  refine ⟨i,⟨(Finset.mem_filter.mp I).2,fun j J N=>Hi j (by simp [F,J]) N⟩,?_⟩
  rintro j ⟨J,Hj⟩
  exact priority_max_unique S (by simp [F,J]) I (fun k M N=>Hj k (Finset.mem_filter.mp M).2 N) Hi

/-- A literal list of all coordinates, highest priority first. -/
theorem priority_list (F : Finset ι) :
    ∃ l : List ι,l.toFinset=F ∧ l.Nodup ∧ l.Pairwise S.beats := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F IH =>
    by_cases E : F=∅
    · exact ⟨[],by simp [E],by simp,by simp⟩
    · obtain ⟨i,I,H⟩ := priority_max S F (Finset.nonempty_iff_ne_empty.mpr E)
      obtain ⟨l,L,N,P⟩ := IH (F.erase i) (Finset.erase_ssubset I)
      refine ⟨i::l,?_,?_,?_⟩
      · simp [L,Finset.insert_erase I]
      · refine List.nodup_cons.mpr ⟨?_,N⟩
        intro M
        have Q : i∈l.toFinset := List.mem_toFinset.mpr M
        rw [L] at Q
        exact Finset.notMem_erase i F Q
      · refine List.pairwise_cons.mpr ⟨?_,P⟩
        intro j J
        have M : j∈l.toFinset := List.mem_toFinset.mpr J
        rw [L] at M
        exact H j (Finset.mem_erase.mp M).2 (Finset.mem_erase.mp M).1

noncomputable def permutation : List ι :=
  (priority_list S Finset.univ).choose

theorem permutation_members (i : ι) : i∈S.permutation := by
  have E := (priority_list S Finset.univ).choose_spec.1
  change i∈(priority_list S Finset.univ).choose
  exact List.mem_toFinset.mp (by rw [E];exact Finset.mem_univ _)

theorem permutation_nodup : S.permutation.Nodup :=
  (priority_list S Finset.univ).choose_spec.2.1

theorem permutation_order : S.permutation.Pairwise S.beats :=
  (priority_list S Finset.univ).choose_spec.2.2

#print axioms decisive_exists
#print axioms permutation_members
#print axioms permutation_order
end SignOrder
end LogicUnity.CrossRepo.DotRecoverFullPriority
