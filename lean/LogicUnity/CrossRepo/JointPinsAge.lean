import LogicUnity.CrossRepo.JointPinsPointedDiagram

/-!
# Width one at the bottom measures the unparameterized finite age

The relation between p and q holds precisely when no new positive
demand appears at a top in [p,q). Below stage one the right endpoint
of the interval is a genuine least top.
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


def Level (t : Ω) := ∃ (k : ℕ) (D : PosDemand (k+1)), LeastTop D t

def Age (z a b : Ω) :=
  E 1 (cons z (fun _ => a)) (cons z (fun _ => b))

theorem Age.lo (e : Age z a b) : z < a := e.shape.left 0 1 Nat.zero_lt_one le_rfl
theorem Age.le (e : Age z a b) : a ≤ b := e.shape.le 1 le_rfl

theorem Age.blocks (e : Age z a b) (h : Level c) (l : a ≤ c) : b ≤ c := by
  obtain ⟨_,_,t⟩ := h
  exact leastTop_bound_roof_barrier t e l

theorem no_bottom (p : Ω) (b : p < o) : False := (botElem_le hreg p).not_gt b

theorem age_iff (l : o < a) (r : a ≤ b) :
    Age (o) a b ↔ ∀ c, Level c → a ≤ c → b ≤ c := by
  classical
  refine ⟨fun e _ h t => e.blocks h t,?_⟩
  intro u
  have sh : Shape 1 (cons (o) (fun _ => a)) (cons (o) (fun _ => b)) := by
    refine ⟨?_,?_,?_⟩
    · intro i j v w
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      exact l
    · intro i j v w
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      exact l.trans_le r
    intro i v
    interval_cases i
    exacts [le_rfl,r]
  refine unfold_E.mpr ⟨sh,?_⟩
  intro F low
  let A := insert (o) F
  have f : F ⊆ A := Finset.subset_insert _ _
  have y : o ∈ A := Finset.mem_insert_self _ _
  have d (p) (e : p ∈ A) : p < b := by
    rcases Finset.mem_insert.mp e with rfl|e
    · exact l.trans_le r
    exact low _ e
  obtain ⟨k,v,D,V,z,m⟩ := diagram (show A.Nonempty from ⟨_,y⟩)
  obtain ⟨t,e⟩ := exists_leastTop ⟨v,z⟩
  have tb : t < b := (e.2 _ z).trans_lt (d _ (by
    change v _ ∈ (A : Set Ω)
    rw [←V]
    exact Set.mem_range_self _))
  have ta : t < a := lt_of_not_ge fun b' => tb.not_ge (u t ⟨_,D,e⟩ b')
  obtain ⟨w,h,rfl⟩ := e.1
  obtain ⟨g,_,g'⟩ := m w h
  obtain ⟨h,p,t,_⟩ := reset hreg (g' a (o) ta (fun p _ b => (no_bottom hreg p b).elim)) y
  have q := p.restrict f
  refine ⟨h,q.mono,q.fix,?_,q.bound,q.keep⟩
  intro i b s
  interval_cases i
  · exact t
  exact (lt_irrefl _ (low _ s)).elim

def EndAt (p t : Ω) : Prop := p ≤ t ∧ Level t ∧ ∀ c, Level c → p ≤ c → t ≤ c

theorem endpoint (l : p < S) : ∃ t, EndAt p t := by
  obtain ⟨t,_,b,e,_,_⟩ := limitOfTops_stageOne hreg p l
  obtain ⟨v,⟨h,d⟩,m⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).has_min
    {c | p ≤ c ∧ Level c} ⟨t,e,b⟩
  exact ⟨v,h,d,fun c q r => le_of_not_gt (m c ⟨r,q⟩)⟩

theorem EndAt.below (h : EndAt p t) : t < S := by
  obtain ⟨_,_,e⟩ := h.2.1
  exact leastTop_lt_stageOne hreg e

theorem EndAt.age (h : EndAt p t) (l : o < p) : Age (o) p t :=
  (age_iff hreg l h.1).mpr h.2.2

theorem EndAt.unique (h : EndAt p t) (b : EndAt p c) : t = c :=
  le_antisymm (h.2.2 _ b.2.1 b.1) (b.2.2 _ h.2.1 h.1)

theorem Motion.end_lt (h : Motion z a p q) (e : EndAt p t) : q < t := by
  obtain ⟨_,_,d⟩ := e.2.1
  exact lt_of_not_ge fun l => h.not_least d e.1 l

theorem Motion.end_interval (h : Motion z a p q) (e : EndAt p t) (l : p ≤ b) (r : b ≤ q) :
    EndAt b t :=
  ⟨r.trans (h.end_lt e).le,e.2.1,fun _ v w => e.2.2 _ v (l.trans w)⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Age.blocks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.age_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.endpoint
#print axioms LogicUnity.CrossRepo.JointPinsRoom.EndAt.below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.EndAt.age
#print axioms LogicUnity.CrossRepo.JointPinsRoom.EndAt.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.end_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.end_interval
