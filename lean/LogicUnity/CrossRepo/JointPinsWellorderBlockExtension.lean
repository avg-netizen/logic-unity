import LogicUnity.CrossRepo.JointPinsWellorderBlockFamily

/-!
# Canonical block extensions of supported movers with an eventual translation
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z
open RealizeAbstractRestriction
variable {n i j k : ℕ}
local notation "Y₀" => X ⊕ₗ ℕ
local notation "W₀" => Stage z (X ⊕ₗ ℕ)
local notation "G₀" => Stage z X

theorem transfer_crit (u v : Move z X) :
    critical z (application z u v) = onLevels z u (critical z v) := by
  obtain ⟨F,p,q,rfl,rfl⟩ := (B X).together (B X) u v
  rw [application_put,critical_put,critical_put,onLevels_put,(A).crit_app]

def Admits (u : Move z X) := ∃ k, Shifts z u k

variable {z} {u v : Move z X} {g f : Stage z (X ⊕ₗ ℕ) → Stage z (X ⊕ₗ ℕ)}

theorem Shifts.levels (h : Shifts z u k) :
    ∃ N, ∀ n, N ≤ n → onLevels z u (threshold z X n) = threshold z X (n+k) := by
  obtain ⟨N,e⟩ := h
  refine ⟨N,fun n l => ?_⟩
  have w := congrArg (critical z) (e n l)
  rw [transfer_crit,shift,shift,tail_crit,tail_crit] at w
  exact w

theorem Follows.fixes (t : Follows z u k g) (h : Shifts z u k) :
    g (head z (X ⊕ₗ ℕ)) = head z (X ⊕ₗ ℕ) := by
  obtain ⟨N,t⟩ := t
  obtain ⟨M,e⟩ := h.levels
  rw [← tail_head z (max N M),t _ (le_max_left ..),action_point,e _ (le_max_right ..),
    tail_head,tail_head]

noncomputable def extend (h : Admits z u) :
    Stage z (X ⊕ₗ ℕ) ↪ₑ[membership] Stage z (X ⊕ₗ ℕ) := h.choose_spec.lift.choose_spec.map

theorem follows (h : Admits z u) : Follows z u h.choose (extend h) := h.choose_spec.lift.choose_spec

theorem by_shift (h : Admits z u) (s : Shifts z u k) : Follows z u k (extend h) :=
  (h.choose_spec.unique s) ▸ follows h

theorem extend_old (h : Admits z u) (x : Stage z X) :
    extend h (block z x) = block z (action z u x) := (follows h).old x

theorem extend_head (h : Admits z u) :
    extend h (head z (X ⊕ₗ ℕ)) = head z (X ⊕ₗ ℕ) := (follows h).fixes h.choose_spec

theorem extend_inj (h : Admits z u) (t : Admits z v) (e : extend h = extend t) : u = v := by
  apply action_injective z
  funext x
  apply block_injective z
  rw [← extend_old h,← extend_old t,e]

theorem Admits.app (h : Admits z u) (t : Admits z v) : Admits z (application z u v) :=
  ⟨_,h.choose_spec.app t.choose_spec⟩

theorem Admits.comp (h : Admits z u) (t : Admits z v) : Admits z (compose z u v) :=
  ⟨_,h.choose_spec.comp t.choose_spec⟩

theorem extend_comp (h : Admits z u) (t : Admits z v) :
    extend (h.comp t) = (extend h).comp (extend t) := by
  have w := (by_shift (h.comp t) (h.choose_spec.comp t.choose_spec)).unique
    ((follows h).comp (follows t))
  exact ElementaryEmbedding.ext (congrFun w)

theorem extend_congr (h : Admits z u) (t : Admits z v) (e : u = v) :
    extend h = extend t := by
  cases e
  rfl

theorem extend_braid (h : Admits z u) (t : Admits z v) :
    (extend (h.app t)).comp (extend h) = (extend h).comp (extend t) := by
  rw [← extend_comp,← extend_comp]
  apply extend_congr
  apply action_injective z
  funext x
  rw [action_compose,action_compose,action_app]

#print axioms extend_congr
#print axioms transfer_crit
#print axioms Shifts.levels
#print axioms Follows.fixes
#print axioms extend
#print axioms follows
#print axioms by_shift
#print axioms extend_old
#print axioms extend_head
#print axioms extend_inj
#print axioms Admits.app
#print axioms Admits.comp
#print axioms extend_comp
#print axioms extend_braid

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
