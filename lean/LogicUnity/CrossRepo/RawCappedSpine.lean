import LogicUnity.CrossRepo.RawInfiniteDichotomy
import LogicUnity.CrossRepo.BoundedRawSearch

/-! If every finite choice cap terminates, the cycle
alternative is impossible: a finite trace and a finite
cycle fit under one cap. On any remaining growing path
larger choices are genuinely needed arbitrarily late. -/
namespace LogicUnity.CrossRepo.RawCappedSpine

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawInfiniteDichotomy RawCallOrder RawLiteralReach
open LogicUnity.CrossRepo.RawBLPWellFormed RawMacroLeaves BoundedRawSearch

abbrev Capped (b : ℕ) (q p : Pat) : Prop := q∈children b p

theorem cap_increases {b c : ℕ} (h : b≤c) {q p : Pat} :
    Capped b q p→Capped c q p := by
  unfold Capped children
  cases z : case p <;> simp only [z] <;> try exact id
  case limit =>
    rintro m
    obtain ⟨i,lo,run⟩ := List.mem_filterMap.mp m
    exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr ((List.mem_range.mp lo).trans_le h),run⟩

theorem cap_of_raw {P Q : Pat} (h : StepR rawStep Q P) :
    ∃ b,Capped b Q P := by
  obtain ⟨i,go⟩ := h
  refine ⟨i+1,?_⟩
  unfold Capped children
  cases cl : case P with
  | zero => simp [rawStep,cl] at go
  | del =>
    have e : P.dropLast=Q := (show i=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using go).2
    simpa [cl] using e.symm
  | successor =>
    have e : P.dropLast=Q := (show i=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using go).2
    simpa [cl] using e.symm
  | M =>
    have e : M P=some Q := (show i=0 ∧ M P=some Q by simpa [rawStep,cl] using go).2
    simpa [cl,Option.mem_toList] using e
  | limit =>
    exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_self _),
      by simpa [rawStep,cl] using go⟩

theorem cap_path {P Q : Pat} (h : Reaches P Q) :
    ∃ b,ReflTransGen (Capped b) Q P := by
  induction h with
  | refl => exact ⟨0,.refl⟩
  | tail _ e ih =>
    obtain ⟨b,x⟩ := ih
    obtain ⟨c,y⟩ := cap_of_raw e
    exact ⟨max b c,(x.mono (fun _ _=>cap_increases (le_max_left ..))).tail
      (cap_increases (le_max_right ..) y)⟩

theorem cap_cycle {P Q : Pat} (h : TransGen (StepR rawStep) Q P) :
    ∃ b,TransGen (Capped b) Q P := by
  induction h with
  | single e =>
    obtain ⟨b,y⟩ := cap_of_raw e
    exact ⟨b,.single y⟩
  | tail _ e ih =>
    obtain ⟨b,x⟩ := ih
    obtain ⟨c,y⟩ := cap_of_raw e
    exact ⟨max b c,(x.mono (fun _ _=>cap_increases (le_max_left ..))).tail
      (cap_increases (le_max_right ..) y)⟩

theorem acc_on_path {R : Pat→Pat→Prop} {P Q : Pat} (h : ReflTransGen R Q P) :
    Acc R P→Acc R Q := by
  induction h with
  | refl => exact id
  | tail _ e ih => exact fun h=>ih (h.inv e)

private theorem acc_no_loop {R : Pat→Pat→Prop} {P : Pat} (h : Acc R P) :
    ¬R P P := by
  induction h with
  | intro u _ ih => exact fun loop=>ih u loop loop

def EveryCap (P : Pat) : Prop := ∀ b,Acc (Capped b) P

theorem no_cycles {P : Pat} (H : EveryCap P) : ¬CycleFrom P := by
  rintro ⟨Q,path,loop⟩
  obtain ⟨a,start⟩ := cap_path path
  obtain ⟨b,X⟩ := cap_cycle loop
  let c := max a b
  have atQ := acc_on_path (start.mono (fun _ _=>cap_increases (le_max_left a b))) (H c)
  exact acc_no_loop atQ.transGen (X.mono (fun _ _=>cap_increases (le_max_right a b)))

def EscapesEveryCap (w : ℕ→Pat) : Prop :=
  ∀ b N,∃ n,N≤n ∧ ¬Capped b (w (n+1)) (w n)

theorem every_tail_escapes {P : Pat} (H : EveryCap P) (w : ℕ→Pat)
    (initial : w 0=P) (go : ∀ n,StepR rawStep (w (n+1)) (w n)) :
    EscapesEveryCap w := by
  intro b N
  by_contra no
  push Not at no
  have past : Reaches P (w N) := initial ▸ chain_reaches w go (Nat.zero_le N)
  obtain ⟨r,ran⟩ := cap_path past
  let c := max r b
  have v := acc_on_path (ran.mono (fun _ _=>cap_increases (le_max_left r b))) (H c)
  apply (not_acc_iff_exists_descending_chain.mpr _) v
  refine ⟨fun i=>w (N+i),rfl,?_⟩
  intro i
  exact cap_increases (le_max_right r b) (no (N+i) (Nat.le_add_right ..))

theorem ranked_iff_no_spine_after_caps {P : Pat} (good : Valid P) (H : EveryCap P) :
    Ranked P ↔ ¬SpineFrom P := by
  rw [ranked_iff_no_obstruction good]
  exact ⟨And.right,fun s=>⟨no_cycles H,s⟩⟩

end LogicUnity.CrossRepo.RawCappedSpine

#print axioms LogicUnity.CrossRepo.RawCappedSpine.ranked_iff_no_spine_after_caps
#print axioms LogicUnity.CrossRepo.RawCappedSpine.every_tail_escapes
