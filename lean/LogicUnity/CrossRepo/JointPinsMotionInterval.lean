import LogicUnity.CrossRepo.JointPinsSingleRoof

/-!
# A downward movement leaves an interval without minimum coordinates

All finite demands here are positive. Local pinning compares only
realizations whose tops lie strictly below the same roof. There is
no premise about the positions above the roof.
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

variable {z : Ω}

theorem Motion.unpinned (h : Motion z a p q) (l : p ≤ b) (r : b ≤ q) :
    ¬PinnedBelowBelow a b := by
  classical
  rintro ⟨k,D,i,⟨w,d,wi,t⟩,m⟩
  let A := insert q (Finset.univ.image w)
  have f (i : Fin (k+1)) : w i ∈ A := by simp [A]
  have fq : q ∈ A := Finset.mem_insert_self _ _
  obtain ⟨g,e⟩ := h.2.respond A (by
    intro x b
    rcases Finset.mem_insert.mp b with rfl|b
    · exact h.hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp b
    exact (d.1.monotone (Fin.le_last j)).trans_lt t)
  have s : g q = p := e.pin 1 (by decide) fq
  have t' : b ≤ g (w i) := m _ (d.map f e.mono e.keep) (e.bound _ (f (Fin.last k)))
  rw [wi] at t'
  rcases r.eq_or_lt with rfl|r
  · exact h.1.not_ge (t'.trans_eq s)
  exact (e.mono _ (wi ▸ f i) _ fq r).not_ge (s.le.trans (l.trans t'))

theorem Motion.cover (h : Motion z a p q) (t : q ⋖ c) (w : p ⋖ b) :
    E 2 (triple z p b) (triple z q c) := by
  classical
  have sh : Shape 2 (triple z p b) (triple z q c) := by
    have e := trip_shape h.lo le_rfl w.lt
    have f := trip_shape (h.lo.trans h.1) le_rfl t.lt
    refine ⟨e.left,f.right,?_⟩
    intro i l
    interval_cases i
    · exact le_rfl
    · exact h.1.le
    exact (le_of_not_gt (fun a => w.2 h.1 a) : b ≤ q).trans t.lt.le
  refine unfold_E.mpr ⟨sh,?_⟩
  intro A r
  let B := insert q A
  have d (x) (e : x ∈ A) : x ≤ q := t.le_of_lt (r x e)
  obtain ⟨g,e⟩ := h.2.respond B (by
    intro x m
    rcases Finset.mem_insert.mp m with rfl|l
    · exact h.hi
    exact (d x l).trans_lt h.hi)
  have sub : A ⊆ B := Finset.subset_insert _ _
  have qB : q ∈ B := Finset.mem_insert_self _ _
  have m : g q = p := e.pin 1 (by decide) qB
  refine ⟨g,fun x s y l => e.mono _ (sub s) _ (sub l),fun x s => e.fix _ (sub s),?_,?_,
    fun n x y v f => e.keep _ _ _ v (fun i l => ⟨sub (f i l).1,sub (f i l).2⟩)⟩
  · intro i l b
    interval_cases i
    · exact e.pin 0 (by decide) (sub b)
    · exact m
    exact (lt_irrefl c (r _ b)).elim
  intro x l
  rcases (d _ l).eq_or_lt with rfl|a
  · exact m.trans_lt w.lt
  exact (e.mono _ (sub l) _ qB a).trans (m.trans_lt w.lt)

theorem Motion.trim (h : Motion z a p q) (t : q ⋖ c) :
    Motion z c p q := by
  classical
  refine ⟨h.1,unfold_E.mpr ⟨trip_shape h.lo h.1.le t.lt,?_⟩⟩
  intro A low
  obtain ⟨g,e⟩ := h.2.respond (insert q A) (by
    intro x b
    rcases Finset.mem_insert.mp b with rfl|b
    · exact h.hi
    exact (t.le_of_lt (low x b)).trans_lt h.hi)
  have sub : A ⊆ insert q A := Finset.subset_insert _ _
  have qA : q ∈ insert q A := Finset.mem_insert_self _ _
  have m : g q = p := e.pin 1 (by decide) qA
  refine ⟨g,fun x s y l => e.mono _ (sub s) _ (sub l),fun x s => e.fix _ (sub s),?_,?_,
    fun n x y v f => e.keep _ _ _ v (fun i l => ⟨sub (f i l).1,sub (f i l).2⟩)⟩
  · intro i l b
    interval_cases i
    · exact e.pin 0 (by decide) (sub b)
    · exact m
    exact (lt_irrefl c (low _ b)).elim
  intro x l
  rcases (t.le_of_lt (low x l)).eq_or_lt with rfl|a
  · exact m.trans_lt (h.1.trans t.lt)
  exact (e.mono _ (sub l) _ qA a).trans (m.trans_lt (h.1.trans t.lt))

theorem Motion.not_least (h : Motion z a p q) {D : PosDemand (k+1)} (e : LeastTop D b)
    (l : p ≤ b) (r : b ≤ q) : False :=
  h.unpinned l r (leastTop_pinnedBelowBelow e (r.trans_lt h.hi))

include u in
theorem gap_interval (gap : S < C) :
    ∃ p q, Motion (o) S p q ∧ ∀ r ∈ Set.Icc p q, ¬ PinnedBelowBelow S r := by
  obtain ⟨p,q,h⟩ := gap_motion hreg u gap
  exact ⟨p,q,h,fun _ b => h.unpinned b.1 b.2⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.unpinned
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.trim
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.not_least
#print axioms LogicUnity.CrossRepo.JointPinsRoom.gap_interval
