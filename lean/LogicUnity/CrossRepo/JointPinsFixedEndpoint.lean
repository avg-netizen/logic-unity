import LogicUnity.CrossRepo.JointPinsAge

/-!
# The least top at the moved point can be fixed

There is a single finite extra test which forces both endpoints.
The lower bound uses the least-top demand. The upper bound comes
from the width-one row reading the age of the moved point.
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


theorem Level.test (d : Level t) (a : Ω) :
    ∃ A : Finset Ω, t ∈ A ∧ (∀ b ∈ A, b ≤ t) ∧ ∀ F : Finset Ω, A ⊆ F →
      ∀ f, PosCopy a z F f → t ≤ f t := by
  classical
  obtain ⟨k,D,h⟩ := d
  obtain ⟨w,v,rfl⟩ := h.1
  let A := Finset.univ.image w
  have p (i) : w i ∈ A := by simp [A]
  refine ⟨A,p _,?_,?_⟩
  · intro b e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
    exact v.1.monotone (Fin.le_last i)
  intro F s f b
  exact h.2 (f ∘ w) (v.map (fun i => s (p i)) b.mono b.keep)

theorem Age.map (d : Age z a b) (h : PosCopy c p F f)
    (i : z ∈ F) (j : a ∈ F) (k : b ∈ F) : Age (f z) (f a) (f b) := by
  have q := h.keep _ _ _ d (by
    intro n t
    interval_cases n
    exacts [⟨i,i⟩,⟨j,k⟩])
  refine q.congr ?_ ?_ <;> rintro (_|_) _ <;> rfl

theorem Motion.copy (e : Motion (o) a p q) (l : ∀ b ∈ F, b < a) :
    ∃ f, PosCopy a (o) F f ∧ f (o) = (o) ∧ f q = p := by
  classical
  let G := insert (o) (insert q F)
  obtain ⟨f,r⟩ := e.2.respond G (by
    intro b h
    simp only [G,Finset.mem_insert] at h
    rcases h with rfl|rfl|h
    exacts [(e.lo.trans e.1).trans e.hi,e.hi,l _ h])
  have v : PosCopy a (o) G f := ⟨r.mono,r.fix,r.bound,r.keep⟩
  exact ⟨f,v.restrict (fun b w => by simp [G,w]),r.pin 0 (by decide) (by simp [triple,cons,G]),
    r.pin 1 (by decide) (by simp [triple,cons,G])⟩

theorem Motion.fixed (h : Motion (o) a p q) (e : EndAt p t) (l : t < a)
    (v : ∀ b ∈ F, b < a) :
    ∃ f, PosCopy a (o) F f ∧ f (o) = (o) ∧ f q = p ∧ f t = t := by
  classical
  obtain ⟨A,b,lo,r⟩ := e.2.1.test (z:=(o)) a
  let G := insert (o) (insert q (F ∪ A))
  have z : o ∈ G := by simp [G]
  have w : q ∈ G := by simp [G]
  have s : A ⊆ G := fun y u => by simp [G,u]
  obtain ⟨f,pf,fo,fq⟩ := h.copy hreg (F:=G) (by
    intro y d
    simp only [G,Finset.mem_insert,Finset.mem_union] at d
    rcases d with rfl|rfl|d|d
    exacts [(h.lo.trans h.1).trans h.hi,h.hi,v _ d,(lo _ d).trans_lt l])
  have m := ((h.end_interval e h.1.le le_rfl).age hreg (h.lo.trans h.1)).map pf z w (s b)
  rw [fo,fq] at m
  exact ⟨f,pf.restrict (fun y u => by simp [G,u]),fo,fq,
    le_antisymm (m.blocks e.2.1 e.1) (r G s f pf)⟩

theorem Motion.at_end (h : Motion (o) a p q) (e : EndAt p t) (l : t < a) :
    Motion (o) t p q := by
  classical
  have t' := h.end_lt e
  refine ⟨h.1,unfold_E.mpr ⟨trip_shape h.lo h.1.le t',?_⟩⟩
  intro F low
  obtain ⟨f,u,z,w,b⟩ := h.fixed hreg e l (F:=insert t F) (by
    intro y d
    rcases Finset.mem_insert.mp d with rfl|d
    exacts [l,(low _ d).trans l])
  have s : F ⊆ insert t F := Finset.subset_insert _ _
  have v := u.restrict s
  refine ⟨f,v.mono,v.fix,?_,?_,v.keep⟩
  · intro i d m
    interval_cases i
    exacts [z,w,(lt_irrefl _ (low _ m)).elim]
  intro x y
  exact (u.mono _ (s y) t (by simp) (low _ y)).trans_eq b


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Level.test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Age.map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.at_end
