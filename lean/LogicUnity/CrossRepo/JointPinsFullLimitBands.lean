import LogicUnity.CrossRepo.JointPinsFullLimitPrefix

/-!
# The value at an index between two orbit points

Use the original coordinate at each orbit point. Between orbit
points take the value supplied by the well-founded comparison on
the set of preceding coordinates.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
    {a b c : Ω} {F G : Finset Ω} {x y : State Ω}
variable {t t' : ℕ → Ω} {k j : ℕ} {g : Ω → State Ω → Ω}
local notation "ax" => kappa D z
local notation "lev" => Blocks.floor (kappa D z)


variable (z) in
def read (g : Ω → State Ω → Ω) (t : ℕ → Ω) (n : ℕ) :=
  if n = ax (lev n) then t (lev n) else g (t (lev n)) (prior t (lev n),n)

def Good (g : Ω → State Ω → Ω) (t : ℕ → Ω) (k : ℕ) :=
  Ordered t k ∧ ∀ j ≤ k, ∀ a < t j, ∀ x, Below a x.1 → g a x < t j

theorem good_ae (M : NormalMeasure Ω) (g : Ω → State Ω → Ω) (k : ℕ) :
    AE M {t | Good g t k} := by
  refine ⟨k+1,prodMem_mono M ?_ (prodMem_inter M (prodMem_strictMono M _)
    (prodMem_all_mem (closed M g) _))⟩
  rintro a ⟨h,w⟩ t r
  constructor
  · intro i j l m
    rw [r ⟨i,by omega⟩,r ⟨j,by omega⟩]
    exact h (show (⟨i,by omega⟩ : Fin (k+1)) < ⟨j,by omega⟩ from l)
  intro j l
  rw [r ⟨j,by omega⟩]
  exact w _

theorem read_congr (h : ∀ j < lev n + 1, t j = t' j) : read z g t n = read z g t' n := by
  have e : prior t (lev n) = prior t' (lev n) :=
    congr_prior (fun j l => h j (by omega))
  rw [read,read,e,h _ (Nat.lt_succ_self _)]

variable (b₀ : Blocks (kappa D z)) (v : Layout z g)

theorem read_ge (v : Layout z g) (t : ℕ → Ω) (i : ℕ) : t (lev i) ≤ read z g t i := by
  unfold read
  split
  · exact le_rfl
  exact (v.high _ _).le

include b₀

theorem read_base (g : Ω → State Ω → Ω) (t : ℕ → Ω) (i : ℕ) :
    read z g t (ax i) = t i := by rw [read,b₀.at_base,if_pos rfl]

theorem level_mono : Monotone (lev) := by
  intro i j l
  have a := (b₀.interval i).1.trans_lt (l.trans_lt (b₀.interval j).2)
  exact Nat.le_of_lt_succ (b₀.mono.lt_iff_lt.mp a)

theorem before (h : Good g t k) (l : lev i < k) : read z g t i < t k := by
  have e := h.1 _ _ l le_rfl
  rw [read]
  split
  · exact e
  exact h.2 k le_rfl _ e _ (h.1.below l.le)

include v

theorem read_lt (l : i < j) (h : Good g t (lev j)) : read z g t i < read z g t j := by
  rcases (level_mono b₀ l.le).eq_or_lt with e|e
  · have a := (b₀.interval i).1
    rw [e] at a
    have u := a.trans_lt l
    rw [read,read,e,if_neg u.ne']
    split
    · exact v.high _ _
    exact v.inc (h.1.below le_rfl) l
  exact (before b₀ h e).trans_le (read_ge v t j)

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.good_ae
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.read_congr
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.read_ge
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.read_base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.level_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.read_lt
