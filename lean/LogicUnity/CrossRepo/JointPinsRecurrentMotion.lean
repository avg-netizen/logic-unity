import LogicUnity.CrossRepo.JointPinsRoofRecurrence

/-!
# A local obstruction to stage one

At a limit cut the bound for the finite low diagram may be
prescribed as well. A single motion eventually missing below
the cut forces a strict gap. All hypotheses here are internal
to the order, with no full-chart or measure assumption.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}


theorem Repeats.mono (h : Repeats a F b) (d : G ⊆ F) : Repeats a G b := by
  rintro n x y ⟨e,u,v,s,w⟩
  exact h n x y ⟨e,u,v,fun i b => ⟨d (s i b).1,d (s i b).2⟩,w⟩

theorem Recurrent.above (h : Recurrent a) (l : ∀ p ∈ F, p < a) (r : d < a) :
    ∃ b < a, d < b ∧ (∀ p ∈ F, p < b) ∧ Repeats a F b := by
  classical
  obtain ⟨b,y,x,k⟩ := h (insert d F) (by
    intro p j
    rcases Finset.mem_insert.mp j with rfl|j
    exacts [r,l p j])
  have s : F ⊆ insert d F := Finset.subset_insert _ _
  exact ⟨b,y,x d (Finset.mem_insert_self _ _),fun p j => x p (s j),k.mono s⟩

theorem Repeats.motion (d : Repeats a F b) (e : Motion z a p q)
    (j : z ∈ F) (s : p ∈ F) (t : q ∈ F) : Motion z b p q := by
  have r : Fits a F 2 (triple z p a) (triple z q a) := by
    refine ⟨e.2,rfl,rfl,?_,1,by decide,e.1⟩
    intro i w
    interval_cases i
    exacts [⟨j,j⟩,⟨s,t⟩]
  refine ⟨e.1,(d _ _ _ r).congr ?_ ?_⟩ <;> intro i w <;>
    interval_cases i <;> simp [triple,cons]

theorem Motion.repeats (e : Motion z a p q) (h : Recurrent a) (r : d < a) :
    ∃ b < a, d < b ∧ Motion z b p q := by
  classical
  obtain ⟨b,l,t,_,u⟩ := h.above (F:={z,p,q}) (by
    intro x m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [(e.lo.trans e.1).trans e.hi,e.1.trans e.hi,e.hi]) r
  exact ⟨b,l,t,u.motion e (by simp) (by simp) (by simp)⟩

theorem repeat_limit (l : q < a) (h : ∀ d < a, ∃ b < a, d < b ∧ Motion z b p q) :
    Motion z a p q := by
  classical
  obtain ⟨b,_,_,e⟩ := h _ l
  refine ⟨e.1,unfold_E.mpr ⟨trip_shape e.lo e.1.le l,?_⟩⟩
  intro A low
  change ∀ x ∈ A, x < a at low
  let B := insert q A
  have j : B.Nonempty := ⟨q,by simp [B]⟩
  have m := B.max'_mem j
  have u : B.max' j < a := by
    rcases Finset.mem_insert.mp m with t|t
    exacts [t.trans_lt l,low _ t]
  obtain ⟨c,ca,t,f⟩ := h _ u
  have s (x) (v : x ∈ A) : x < c :=
    (Finset.le_max' B x (by simp [B,v])).trans_lt t
  obtain ⟨g,k⟩ := f.2.respond A s
  refine ⟨g,k.mono,k.fix,?_,fun x v => (k.bound x v).trans ca,k.keep⟩
  intro i v w
  interval_cases i
  · exact k.pin 0 (by decide) w
  · exact k.pin 1 (by decide) w
  exact (lt_irrefl a (low _ w)).elim

theorem limit_motion_iff (h : Recurrent a) (l : q < a) :
    Motion z a p q ↔ ∀ d < a, ∃ b < a, d < b ∧ Motion z b p q :=
  ⟨fun e _ u => e.repeats h u,repeat_limit l⟩

theorem stageOne_recurrent_of_eq (h : S = C) : Recurrent S := by
  obtain ⟨a,s⟩ := hreg.noMaxOrder.exists_gt (S)
  exact recurrent ((iterCore_eq_coreLimit_iff_core hreg 1).mp h _ s) s

theorem stageOne_gap (h : ¬ Recurrent S) : S < C :=
  lt_of_le_of_ne (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
    (fun e => h (stageOne_recurrent_of_eq hreg e))

theorem Motion.gap (e : Motion z S p q) (r : d < S)
    (b : ∀ a, d < a → a < S → ¬ Motion z a p q) : S < C := by
  apply stageOne_gap hreg
  intro h
  obtain ⟨a,t,l,v⟩ := e.repeats h r
  exact b a l t v

theorem nonrecurrence_iff :
    ¬ Recurrent a ↔ ∃ F : Finset Ω, (∀ p ∈ F, p < a) ∧
      ∀ b < a, (∀ p ∈ F, p < b) → ∃ n x y, Fits a F n x y ∧
        ¬ E n (Function.update x n b) (Function.update y n b) := by
  classical
  unfold Recurrent Repeats
  push Not
  rfl


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Repeats.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Recurrent.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Repeats.motion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.repeats
#print axioms LogicUnity.CrossRepo.JointPinsRoom.repeat_limit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.limit_motion_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.stageOne_recurrent_of_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.stageOne_gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.nonrecurrence_iff
