import LogicUnity.CrossRepo.RawFrozenSuffixStep
import LogicUnity.CrossRepo.RawPrefixRelativeRank

/-! Suffix erasure is exact for Qi rank. Compressing
a complete isolated suffix to the standard base
computes its stopped gain above any stable prefix. -/
namespace LogicUnity.CrossRepo.RawFrozenSuffixCopy

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawMacroLeaves
open RawCallOrder CheckedRawCallOrder RawPrefixRelativeRank RawRankBound
open scoped Ordinal

private theorem zero_length {P : Pat} (c : Raw.case P=.zero) : P.length=2 := by
  by_contra ne
  simp only [Raw.case,if_neg ne] at c
  split at c
  · contradiction
  unfold Raw.kind at c
  rw [if_neg ne] at c
  split at c
  · contradiction
  · split at c <;> try contradiction
    split at c <;> contradiction

private theorem tail_live {D : Pat} (c : Raw.case (base++D)≠.zero) : D≠[] := by
  rintro rfl
  exact c (by decide)

private theorem above_cut (U : Pat) {D : Pat} (ne : D≠[]) : U≠inflate U D := by
  intro eq
  have len := congrArg List.length eq
  simp only [inflate,Lift,List.length_append,List.length_map] at len
  exact ne (List.length_eq_zero_iff.mp (by omega))

theorem lift_call {U D Q : Pat} (u : Valid U) (s : Stable U) (v : Valid (base++D))
    (iso : Isolated D) {m : ℕ} (e : rawStep (base++D) m=some Q) :
    ∃ Z,Q=base++Z ∧ rawStep (inflate U D) m=some (inflate U Z) ∧ Isolated Z := by
  have nd : D≠[] := by
    rintro rfl
    simp only [List.append_nil] at e
    simp [rawStep,show Raw.case base=.zero by decide] at e
  obtain ⟨out,c,x,good⟩ := raw_step_at_cut u s v iso nd m
  rw [e] at c
  obtain ⟨Z,z,eQ⟩ := Option.map_eq_some_iff.mp c.symm
  exact ⟨Z,eQ.symm,by simpa only [z,Option.map_some] using x,good _ z⟩

theorem erase_ranked {U D : Pat} (u : Valid U) (s : Stable U) (v : Valid (base++D))
    (iso : Isolated D) (r : Ranked (inflate U D)) : Ranked (base++D) := by
  apply (ranked_iff_acc v).mpr
  have a := (ranked_iff_acc (inflate_valid u v)).mp r
  suffices ∀ X,Acc (StepR rawStep) X → ∀ D,inflate U D=X →
      Valid (base++D) → Isolated D → Acc (StepR rawStep) (base++D) from this _ a D rfl v iso
  intro X ax
  induction ax with
  | intro X _ ih =>
    rintro D rfl v iso
    apply Acc.intro
    rintro Q ⟨m,h⟩
    obtain ⟨Z,rfl,call,next⟩ := lift_call u s v iso h
    exact ih _ ⟨m,call⟩ Z rfl (raw_call_valid v h) next

theorem attach_suffix_rank {U P : Pat} {a : O} (u : Valid U) (s : Stable U)
    (r : HasRankRaw P a) :
    ∀ {D : Pat},P=base++D → Valid P → Isolated D → Relative U (inflate U D) a := by
  induction r with
  | @zero P kind =>
    intro D eq _ _
    have len : D.length=0 := by
      have h := zero_length kind
      rw [eq,List.length_append,show base.length=2 from rfl] at h
      omega
    obtain rfl := List.length_eq_zero_iff.mp len
    simpa [inflate,Lift] using (Relative.cut (U:=U))
  | @del P a kind _ ih =>
    intro D eq v iso
    subst P
    have nd := tail_live (D:=D) (by simp [kind])
    have kc := (same_case_above u v iso nd).trans kind
    have h : rawStep (base++D) 0=some ((base++D).dropLast) := by simp [rawStep,kind]
    obtain ⟨Z,same,run,niso⟩ := lift_call u s v iso h
    have target : (inflate U D).dropLast=inflate U Z := by simpa [rawStep,kc] using run
    exact .del (above_cut U nd) kc (target.symm ▸ ih same (raw_call_valid v h) niso)
  | @succ P a kind _ ih =>
    intro D eq v iso
    subst P
    have nd := tail_live (D:=D) (by simp [kind])
    have kc := (same_case_above u v iso nd).trans kind
    have h : rawStep (base++D) 0=some ((base++D).dropLast) := by simp [rawStep,kind]
    obtain ⟨Z,same,run,niso⟩ := lift_call u s v iso h
    have target : (inflate U D).dropLast=inflate U Z := by simpa [rawStep,kc] using run
    exact .succ (above_cut U nd) kc (target.symm ▸ ih same (raw_call_valid v h) niso)
  | @trans P Q a kind run _ ih =>
    intro D eq v iso
    subst P
    have nd := tail_live (D:=D) (by simp [kind])
    have kc := (same_case_above u v iso nd).trans kind
    have e : rawStep (base++D) 0=some Q := by simp [rawStep,kind,run]
    obtain ⟨Z,same,call,niso⟩ := lift_call u s v iso e
    exact .trans (above_cut U nd) kc (by simpa [rawStep,kc] using call)
      (ih same (raw_call_valid v e) niso)
  | @lim P f q kind exp _ ih =>
    intro D eq v iso
    subst P
    have nd := tail_live (D:=D) (by simp [kind])
    have kc := (same_case_above u v iso nd).trans kind
    have each (m : ℕ) :
        ∃ Z,E (inflate U D) (m+1)=some (inflate U Z) ∧ Relative U (inflate U Z) (f m) := by
      have e : rawStep (base++D) m=some (q m) := by simpa only [rawStep,kind] using exp m
      obtain ⟨Z,same,call,niso⟩ := lift_call u s v iso e
      exact ⟨Z,by simpa only [rawStep,kc] using call,ih m same (raw_call_valid v e) niso⟩
    choose Z ok using each
    exact .lim f (fun m=>inflate U (Z m)) (above_cut U nd) kc (fun m=>(ok m).1) (fun m=>(ok m).2)

theorem rank_iff_cut_erasure {U D : Pat} {a b : O} (u : Valid U) (s : Stable U)
    (v : Valid (base++D)) (iso : Isolated D) (rankU : HasRankRaw U b) :
    HasRankRaw (base++D) a ↔ Relative U (inflate U D) a := by
  constructor
  · intro r
    exact attach_suffix_rank u s r rfl v iso
  · intro r
    obtain ⟨c,h⟩ := erase_ranked u s v iso ⟨_,r.attach rankU⟩
    exact ((attach_suffix_rank u s h rfl v iso).unique rankU r) ▸ h

#print axioms rank_iff_cut_erasure
end LogicUnity.CrossRepo.RawFrozenSuffixCopy
