import LogicUnity.CrossRepo.JointPinsDescendingRoofs

/-!
# One marked coordinate

A width-two row with a common bottom compares two sets of
finite demands with a marked coordinate. The two roof bounds
for these sets can differ.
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


def Mark (a p : Ω) (D : PosDemand (k+1)) (j : Fin (k+1)) : Prop :=
  ∃ w : Fin (k+1) → Ω, Realizes D w ∧ w j = p ∧ w (Fin.last k) < a

def Includes (a b p q : Ω) : Prop :=
  ∀ k (D : PosDemand (k+1)) (j : Fin (k+1)), Mark b q D j → Mark a p D j

def Send (z a b p q : Ω) : Prop := E 2 (triple z p a) (triple z q b)

variable {D : PosDemand (k+1)} {j : Fin (k+1)}

theorem Mark.lt (u : Mark a p D j) : p < a := by
  obtain ⟨w,t,rfl,l⟩ := u
  exact (t.1.monotone (Fin.le_last j)).trans_lt l

theorem Mark.raise (u : Mark a p D j) (l : a ≤ b) : Mark b p D j := by
  obtain ⟨w,t,r,s⟩ := u
  exact ⟨w,t,r,s.trans_le l⟩

theorem Includes.comp (u : Includes a b p q) (v : Includes b c q d) :
    Includes a c p d := fun k D i m => u k D i (v k D i m)

theorem Send.includes (r : Send z a b p q) : Includes a b p q := by
  classical
  rintro k D j ⟨w,t,e,l⟩
  let A := Finset.univ.image w
  have m (i) : w i ∈ A := by simp [A]
  obtain ⟨f,h⟩ := E.respond r A (by
    intro y k
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
    exact (t.1.monotone (Fin.le_last i)).trans_lt l)
  refine ⟨_,t.map m h.mono h.keep,?_,h.bound _ (m (Fin.last k))⟩
  rw [Function.comp_apply,e]
  exact h.pin 1 (by decide) (e ▸ m j)

theorem Includes.copy (h : Includes a b p q) (pl : o < p) (pq : p ≤ q) (qb : q < b)
    (l : ∀ x ∈ F, x < b) :
    ∃ f, PosCopy a (o) F f ∧ f (o) = (o) ∧ f q = p := by
  classical
  let A := insert (o) (insert q F)
  have z : o ∈ A := by simp [A]
  have v : q ∈ A := by simp [A]
  have r (x) (m : x ∈ A) : x < b := by
    simp only [A,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [(pl.trans_le pq).trans qb,qb,l _ m]
  obtain ⟨k,w,D,W,t,y⟩ := diagram (show A.Nonempty from ⟨_,z⟩)
  obtain ⟨j,jq⟩ := (show q ∈ Set.range w by rw [W]; exact v)
  obtain ⟨u,d,up,ua⟩ := h k D j ⟨w,t,jq,r _ (by
    change w _ ∈ (A : Set Ω)
    rw [←W]
    exact Set.mem_range_self _)⟩
  obtain ⟨f,e,s⟩ := y _ d
  have fo := s a (o) ua (fun x _ g => (no_bottom hreg x g).elim)
  obtain ⟨g,G,x,m⟩ := reset hreg fo z
  exact ⟨g,G.restrict (fun x k => by simp [A,k]),x,
    (m _ (pl.trans_le pq)).trans ((congrArg f jq.symm).trans ((e j).trans up))⟩

theorem send_iff (l : o < p) (r : p ≤ q) (u : p < a) (v : q < b) (w : a ≤ b) :
    Send (o) a b p q ↔ Includes a b p q := by
  refine ⟨Send.includes,fun d => unfold_E.mpr ⟨⟨(trip_shape l le_rfl u).left,
    (trip_shape (l.trans_le r) le_rfl v).right,?_⟩,?_⟩⟩
  · intro i s
    interval_cases i
    exacts [le_rfl,r,w]
  intro F low
  obtain ⟨f,g,h,k⟩ := d.copy hreg l r v (F:=F) low
  refine ⟨f,g.mono,g.fix,?_,g.bound,g.keep⟩
  intro i s m
  interval_cases i
  exacts [h,k,(lt_irrefl b (low _ m)).elim]

theorem motion_iff (l : o < p) (r : p < q) (v : q < a) :
    Motion (o) a p q ↔ Includes a a p q :=
  ⟨fun m => Send.includes m.2,fun d => ⟨r,(send_iff hreg l r.le (r.trans v) v le_rfl).mpr d⟩⟩

theorem separation_iff (l : o < p) (r : p < q) (v : q < a) :
    ¬ Motion (o) a p q ↔ ∃ (k : ℕ) (D : PosDemand (k+1)) (j : Fin (k+1)),
      Mark a q D j ∧ ¬ Mark a p D j := by
  classical
  rw [motion_iff hreg l r v]
  unfold Includes
  push Not
  rfl

include u in
theorem close_of_separation (h : ∀ p q, o < p → p < q → q < S →
    ∃ (k : ℕ) (D : PosDemand (k+1)) (j : Fin (k+1)), Mark S q D j ∧ ¬ Mark S p D j) :
    S = C :=
  close hreg u (fun p q e => (separation_iff hreg e.lo e.1 e.hi).mpr (h p q e.lo e.1 e.hi) e)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Mark.lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Mark.raise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Includes.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Send.includes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Includes.copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.send_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.motion_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.separation_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.close_of_separation
