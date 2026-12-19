import LogicUnity.CrossRepo.JointPinsFixedEndpoint

/-!
# A single interval must support unbounded finite chains of motions

The larger roof sees a relation at the smaller, fixed roof.
Consequently the row at the smaller roof can itself be copied.
Only the images on each finite test are used.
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


theorem Motion.map (e : Motion z b p q) (v : PosCopy a c F f)
    (l : z ∈ F) (d : p ∈ F) (r : q ∈ F) (k : b ∈ F) :
    Motion (f z) (f b) (f p) (f q) := by
  have h := v.keep _ _ _ e.2 (by
    intro i t
    interval_cases i
    exacts [⟨l,l⟩,⟨d,r⟩,⟨k,k⟩])
  refine ⟨v.mono _ d _ r e.1,h.congr ?_ ?_⟩ <;> rintro (_|_|_) _ <;> rfl

theorem Motion.trans (e : Motion z a b c) (l : Motion z a c d) : Motion z a b d :=
  ⟨e.1.trans l.1,e.2.comp l.2⟩

/-- The first point is b. Each next point is strictly smaller. -/
inductive Chain (z t : Ω) : ℕ → Ω → Prop where
  | base {b : Ω} (l : b < t) : Chain z t 0 b
  | step {n : ℕ} {b c : Ω} (e : Motion z t c b) (v : Chain z t n c) : Chain z t (n+1) b

theorem Chain.lt (h : Chain z t n b) : b < t := by
  cases h with
  | base l => exact l
  | step e _ => exact e.hi

theorem Chain.remember (h : Chain z t n b) (l : z < t) :
    ∃ A : Finset Ω, b ∈ A ∧ (∀ w ∈ A, w ≤ t) ∧
      ∀ (a p : Ω) (f : Ω → Ω), PosCopy a p A f → Chain (f z) (f t) n (f b) := by
  classical
  induction h with
  | @base b q =>
    refine ⟨{b,t},by simp,?_,fun a p f v => .base (v.mono _ (by simp) _ (by simp) q)⟩
    intro w m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    exacts [q.le,le_rfl]
  | @step n b c e _ ih =>
    obtain ⟨A,s,r,k⟩ := ih
    let B := insert z (insert t (insert b A))
    have sub : A ⊆ B := fun _ i => by simp [B,i]
    refine ⟨B,by simp [B],?_,fun a p f v =>
      .step (e.map v (by simp [B]) (sub s) (by simp [B]) (by simp [B])) (k a p f (v.restrict sub))⟩
    intro x m
    simp only [B,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [l.le,le_rfl,e.hi.le,r _ m]

theorem Motion.long (h : Motion (o) a p q) (e : EndAt p t) (l : t < a) (n : ℕ) :
    Chain (o) t n p := by
  classical
  induction n with
  | zero => exact .base (h.1.trans (h.end_lt e))
  | succ n ih =>
    have w : Chain (o) t (n+1) q := .step (h.at_end hreg e l) ih
    obtain ⟨A,_,r,k⟩ := w.remember (h.lo.trans (h.1.trans w.lt))
    obtain ⟨f,v,u,b,d⟩ := h.fixed hreg e l (F:=A) (fun x g => (r x g).trans_lt l)
    have := k _ _ f v
    rwa [u,b,d] at this

theorem Motion.end_left (h : Motion (o) t p q) (l : EndAt q t) : EndAt p t := by
  have e : Age (o) p q := by
    refine (h.2.restrict (m:=1) (φ:=id) (fun _ _ b _ => b) rfl (by decide)).congr
      ?_ ?_ <;> intro i m <;> interval_cases i <;> rfl
  exact ⟨h.1.le.trans l.1,l.2.1,fun _ v w => l.2.2 _ v (e.blocks v w)⟩

theorem Chain.list (h : Chain (o) t n b) (l : EndAt b t) :
    ∃ X : ℕ → Ω, X 0 = b ∧ (∀ i ≤ n, EndAt (X i) t ∧ X i < t) ∧
      ∀ i j, i < j → j ≤ n → Motion (o) t (X j) (X i) := by
  induction h with
  | @base b q =>
    refine ⟨fun _ => b,rfl,fun _ _ => ⟨l,q⟩,?_⟩
    omega
  | @step n b c e _ ih =>
    obtain ⟨X,d,v,r⟩ := ih (e.end_left hreg l)
    refine ⟨cons b X,rfl,?_,?_⟩
    · rintro (_|i) h
      · exact ⟨l,e.hi⟩
      exact v _ (Nat.le_of_succ_le_succ h)
    rintro (_|i) (_|j) u a
    · omega
    · cases j with
      | zero => change Motion (o) t (X 0) b; rwa [d]
      | succ j =>
        have m := r 0 (j+1) (by omega) (by omega)
        rw [d] at m
        exact m.trans e
    · omega
    exact r i j (by omega) (by omega)

include u in
theorem bounded_test (h : ∀ t, Level t → ∃ n, ∀ p, EndAt p t → ¬ Chain (o) t n p) :
    S = C := by
  apply close hreg u
  intro p q m
  obtain ⟨t,e⟩ := endpoint hreg (m.1.trans m.hi)
  obtain ⟨n,l⟩ := h t e.2.1
  exact l p e (m.long hreg e (e.below hreg) n)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.trans
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Chain.lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Chain.remember
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.long
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.end_left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Chain.list
#print axioms LogicUnity.CrossRepo.JointPinsRoom.bounded_test
