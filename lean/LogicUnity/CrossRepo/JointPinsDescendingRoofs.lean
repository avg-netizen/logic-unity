import LogicUnity.CrossRepo.JointPinsRecurrentMotion

/-!
# Long chains with strictly decreasing high roofs

Under recurrence at stage one, a motion there produces chains with
all moved points in a single earlier interval and all roofs above
any prescribed bound. The chain starts at the same point for each
choice of the bound and the length.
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


/-- Every successive roof lies between the lower bound d and the
previous roof. All the points lie below d. -/
inductive Descent (z d : Ω) : ℕ → Ω → Ω → Prop where
  | base {a p : Ω} (l : p < d) (s : d < a) : Descent z d 0 a p
  | step {a p b q : Ω} {n : ℕ} (l : q < d) (m : Motion z b p q) (s : b < a)
      (r : Descent z d n b p) : Descent z d (n+1) a q

theorem Descent.bounds (h : Descent z d n a p) : p < d ∧ d < a := by
  induction h with
  | base t u => exact ⟨t,u⟩
  | step l _ s _ ih => exact ⟨l,ih.2.trans s⟩

theorem Descent.raise (h : Descent z d n a p) (s : a ≤ b) : Descent z d n b p := by
  cases h with
  | base l v => exact .base l (v.trans_le s)
  | step l m t r => exact .step l m (t.trans_le s) r

theorem Descent.shrink (h : Descent z d n a p)
    (e : ∀ b < a, ∃ c < a, b < c ∧ Motion z c p q) (l : q < d) :
    Descent z d (n+1) a q := by
  cases h with
  | base u v =>
    obtain ⟨c,w,t,s⟩ := e _ v
    exact .step l s w (.base u t)
  | step u m v r =>
    obtain ⟨c,w,t,s⟩ := e _ v
    exact .step l s w (.step u m t r)

theorem Descent.remember (h : Descent z d n a p) (lo : z < d) :
    ∃ A : Finset Ω, p ∈ A ∧ d ∈ A ∧ (∀ y ∈ A, y < a) ∧
      ∀ (c b : Ω) (f : Ω → Ω), PosCopy c b A f → Descent (f z) (f d) n c (f p) := by
  classical
  induction h with
  | @base a p l s =>
    refine ⟨{p,d},by simp,by simp,?_,fun _ _ _ v =>
      .base (v.mono _ (by simp) _ (by simp) l) (v.bound _ (by simp))⟩
    intro x t
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    rcases t with rfl|rfl
    exacts [l.trans s,s]
  | @step a p b q n l m t r ih =>
    obtain ⟨A,v,w,u,k⟩ := ih
    let B := insert z (insert q (insert b A))
    have i : A ⊆ B := fun _ h => by simp [B,h]
    have mem : b ∈ B := by simp [B]
    refine ⟨B,by simp [B],i w,?_,?_⟩
    · intro y j
      simp only [B,Finset.mem_insert] at j
      rcases j with rfl|rfl|rfl|j
      exacts [lo.trans (r.bounds.2.trans t),m.hi.trans t,t,(u _ j).trans t]
    intro c x f h
    have a' : PosCopy (f b) x A f := by
      have e := h.restrict i
      exact ⟨e.mono,e.fix,fun y j => h.mono _ (i j) _ mem (u _ j),e.keep⟩
    have mq : q ∈ B := by simp [B]
    exact .step (h.mono _ mq _ (i w) l) (m.map h (by simp [B]) (i v) mq mem)
      (h.bound _ mem) (k _ _ f a')

theorem Descent.lower (h : Descent z d n a p) (v : c ≤ d) (w : p < c) :
    Descent z c n a p := by
  induction h with
  | base _ s => exact .base w (v.trans_lt s)
  | step _ m t _ ih => exact .step w m t (ih (m.1.trans w))

theorem Motion.far (e : Motion (o) S p q) (h : Recurrent S)
    (v : q < d) (s : d < S) (u : Level d) (n : ℕ) : Descent (o) d n S p := by
  classical
  induction n with
  | zero => exact .base (e.1.trans v) s
  | succ n ih =>
    have k := ih.shrink (fun _ b => e.repeats h b) v
    obtain ⟨A,_,_,l,m⟩ := k.remember (e.lo.trans (e.1.trans v))
    obtain ⟨B,_,b,z⟩ := u.test (z:=(o)) (S)
    obtain ⟨f,r,y,w⟩ := e.copy hreg (F:=A ∪ B) (by
      intro x j
      rcases Finset.mem_union.mp j with j|j
      exacts [l x j,(b x j).trans_lt s])
    have t := m _ _ f (r.restrict Finset.subset_union_left)
    rw [y,w] at t
    exact t.lower (z _ Finset.subset_union_right f r) (e.1.trans v)

theorem Descent.common (h : Descent (o) d n a p) (b : EndAt p t) (l : t < d)
    (v : p < t) : Chain (o) t n p := by
  induction h with
  | base => exact .base v
  | @step a p b' q n _ m _ k ih =>
    have y : EndAt p t := by
      have e : Age (o) p q := by
        refine (m.2.restrict (m:=1) (φ:=id) (fun _ _ u _ => u) rfl (by decide)).congr
          (u:=cons (o) (fun _ => p)) (v:=cons (o) (fun _ => q)) ?_ ?_ <;>
          intro i r <;> interval_cases i <;> rfl
      exact ⟨m.1.le.trans b.1,b.2.1,fun _ w r => b.2.2 _ w (e.blocks w r)⟩
    exact .step (m.at_end hreg y (l.trans k.bounds.2)) (ih y (m.1.trans v))

include u in
theorem gap_cases (h : S < C) :
    ¬Recurrent S ∨ ∃ p q t, Motion (o) S p q ∧ EndAt p t ∧ q < t ∧ t < S ∧
      ∀ b < S, ∃ d < S, b ≤ d ∧ t < d ∧ Level d ∧ ∀ n, Descent (o) d n S p := by
  classical
  by_cases v : Recurrent S
  · right
    obtain ⟨p,q,e⟩ := gap_motion hreg u h
    obtain ⟨t,f⟩ := endpoint hreg (e.1.trans e.hi)
    have k := f.below hreg
    have w := e.end_lt f
    refine ⟨p,q,t,e,f,w,k,?_⟩
    intro b l
    obtain ⟨r,i,j⟩ := stageOne_isLimit hreg _ (max_lt l k)
    obtain ⟨d,g⟩ := endpoint hreg i
    have td := ((le_max_right b t).trans_lt j).trans_le g.1
    exact ⟨d,g.below hreg,((le_max_left b t).trans j.le).trans g.1,td,g.2.1,
      e.far hreg v (w.trans td) (g.below hreg) g.2.1⟩
  exact .inl v


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Descent.bounds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Descent.raise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Descent.shrink
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Descent.remember
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Descent.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.far
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Descent.common
#print axioms LogicUnity.CrossRepo.JointPinsRoom.gap_cases
