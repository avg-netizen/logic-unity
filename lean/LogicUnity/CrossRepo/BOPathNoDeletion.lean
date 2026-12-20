import LogicUnity.CrossRepo.BOPathPacket
import LogicUnity.CrossRepo.BOQiReverse

/-!
# No deletion anywhere on the actual BO cone

The two-move reduction of the bare stages transfers the compact
closure. Projection from the paired stages either makes an actual
call on the projected tape or removes a redundant marking.
-/

namespace LogicUnity.CrossRepo.BOPath
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i m n k : ℕ} {x y a b : O}

open RawFrozenSuffixCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform

theorem noDel_bare (n : ℕ) : NoDel (Floor.bare n) := by
  induction n with
  | zero =>
    change NoDel base
    apply start (by decide)
    intro i Q q
    simp [rawStep,show Raw.case base=.zero by decide] at q
  | succ n ih =>
    obtain ⟨Q,c,e,d,f⟩ := BOQiReverse.bare_home_moves n
    refine noDel_move c e (noDel_move d f ?_)
    have p := (Two.bare_under n).2
    refine noDel_inflate p.1 p.2 ih ?_ (BOErasedGain.transplanted_isolated _) ?_
    · rw [BOGainLimit.compact_eq]
      exact BOGainLimit.compact_valid _
    rw [BOGainLimit.compact_eq]
    exact noDel_compact _

open Erase

theorem noDel_project (h : Erase.Ok P) (p : NoDel (project P)) : Raw.case P ≠ .del := by
  obtain ⟨Z,t,rfl⟩ := (nil_or_last P).resolve_left
    (by have := h.v.base_len; rintro rfl; simp at this)
  by_cases m : mark t
  · rw [(strip h.v h.st h.s m).1]
    decide
  rw [←same_case h.v h.s m]
  have q := p.here
  simpa [project,unchanged m] using q

theorem project_step (h : Erase.Ok P) (e : rawStep P i=some Q) :
    Erase.Ok Q ∧ Reaches (project P) (project Q) := by
  have v := raw_call_valid h.v e
  have st := raw_stable h.v h.st ⟨i,e⟩
  obtain ⟨Z,t,rfl⟩ := (nil_or_last P).resolve_left
    (by have := h.v.base_len; rintro rfl; simp at this)
  have pr : project (Z++[t]) = project Z ++ [shrink t] := by simp [project]
  rw [pr]
  by_cases m : mark t
  · obtain ⟨c,f,nt⟩ := strip h.v h.st h.s m
    have eq : i=0 ∧ Z++[shrink t]=Q := by simpa [rawStep,c,f] using e
    obtain ⟨_,rfl⟩ := eq
    refine ⟨⟨v,st,safe_M h.v h.st h.s f⟩,?_⟩
    have id : project (Z++[shrink t])=project Z++[shrink t] := by simp [project,unchanged nt]
    rw [id]
    exact .refl _
  rw [unchanged m]
  have ca := same_case h.v h.s m
  have done (d : Q=Z) (y : Raw.case (Z++[t])=.successor ∨ Raw.case (Z++[t])=.del) :
      Erase.Ok Q ∧ Reaches (project Z++[t]) (project Q) := by
    subst Q
    refine ⟨⟨v,st,h.s.left⟩,.call ⟨0,?_⟩⟩
    rcases y with c|c <;> simp [rawStep,ca,c]
  cases c : Raw.case (Z++[t]) with
  | zero => simp [rawStep,c] at e
  | del =>
    have a : i=0 ∧ Z=Q := by simpa [rawStep,c] using e
    exact done a.2.symm (.inr c)
  | successor =>
    have a : i=0 ∧ Z=Q := by simpa [rawStep,c] using e
    exact done a.2.symm (.inl c)
  | M =>
    have a : i=0 ∧ M (Z++[t])=some Q := by simpa [rawStep,c] using e
    refine ⟨⟨v,st,safe_M h.v h.st h.s a.2⟩,.call ⟨0,?_⟩⟩
    simpa [rawStep,ca,c] using project_M h.v m a.2
  | limit =>
    have a : E (Z++[t]) (i+1)=some Q := by simpa [rawStep,c] using e
    refine ⟨⟨v,st,safe_E h.v h.st h.s c a⟩,.call ⟨i,?_⟩⟩
    simpa [rawStep,ca,c] using project_E a

theorem project_path (h : Erase.Ok P) (e : Reaches P Q) :
    Erase.Ok Q ∧ Reaches (project P) (project Q) := by
  induction e with
  | refl => exact ⟨h,.refl _⟩
  | tail _ step ih =>
    obtain ⟨_,k⟩ := step
    obtain ⟨v,d⟩ := project_step h k
    exact ⟨(ih v).1,d.trans (ih v).2⟩

theorem noDel_paired (n : ℕ) : NoDel (paired n) := by
  obtain ⟨v,s,_,d⟩ := Floor.pair_info n
  intro Q q
  obtain ⟨h,e⟩ := project_path ⟨v,paired_stable n,s⟩ q
  rw [d] at e
  exact noDel_project h ((noDel_bare _).reached e)

theorem noDel_bo : NoDel Named.bo := by
  apply start (by decide)
  intro i Q q
  have d : paired (2^(i+1))=Q := by
    simpa [rawStep,Named.named_cases.1,Named.E_bo,paired] using q
  exact d ▸ noDel_paired _


end LogicUnity.CrossRepo.BOPath

#print axioms LogicUnity.CrossRepo.BOPath.noDel_bare
#print axioms LogicUnity.CrossRepo.BOPath.project_step
#print axioms LogicUnity.CrossRepo.BOPath.project_path
#print axioms LogicUnity.CrossRepo.BOPath.noDel_paired
#print axioms LogicUnity.CrossRepo.BOPath.noDel_bo

