import LogicUnity.CrossRepo.JointPinsWellorderBlockLift

/-!
# Elementarity, restriction and composition for lifts of the older action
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

theorem late_family {I : Type*} [Finite I] (N : ℕ) (x : I → Stage z (X ⊕ₗ ℕ)) :
    ∃ n, N ≤ n ∧ ∃ y, tailMap z n ∘ y = x := by
  letI := Fintype.ofFinite I
  choose i a e using fun k => tail_onto z (x k)
  let n := max N (Finset.univ.sup i)
  have h (k : I) : i k ≤ n :=
    le_trans (Finset.le_sup (f:=i) (Finset.mem_univ k)) (le_max_right ..)
  choose y t using fun k => tail_raise z (n:=i k) (x:=x k) ⟨a k,e k⟩ (h k)
  exact ⟨n,le_max_left ..,y,funext t⟩

variable {z} {u v : Move z X} {g f : Stage z (X ⊕ₗ ℕ) → Stage z (X ⊕ₗ ℕ)}

noncomputable def Follows.map (p : Follows z u k g) :
    Stage z (X ⊕ₗ ℕ) ↪ₑ[membership] Stage z (X ⊕ₗ ℕ) where
  toFun := g
  map_formula' := by
    intro n φ x
    obtain ⟨N,p⟩ := p
    obtain ⟨m,l,y,rfl⟩ := late_family z N x
    have e : g ∘ (tailMap z m ∘ y) = tailMap z (m+k) ∘ (elementary z u ∘ y) :=
      funext fun i => p _ l _
    rw [e,(tailMap z (m+k)).map_formula,(elementary z u).map_formula,(tailMap z m).map_formula]

theorem Follows.old (p : Follows z u k g) (x : Stage z X) :
    g (block z x) = block z (action z u x) := by
  obtain ⟨N,p⟩ := p
  obtain ⟨a,h⟩ := unbounded z (height z x)
  obtain ⟨b,l⟩ := unbounded z (height z (action z u x))
  let m := N+a+b
  rw [block_eq z x (h.trans_le ((threshold_strict z).monotone (show a ≤ m by unfold m; omega))),
    p _ (by unfold m; omega),
    block_eq z (action z u x) (l.trans_le ((threshold_strict z).monotone
      (show b ≤ m+k by unfold m; omega)))]

theorem Follows.comp (p : Follows z u i g) (q : Follows z v j f) :
    Follows z (compose z u v) (j+i) (g ∘ f) := by
  obtain ⟨N,p⟩ := p
  obtain ⟨M,q⟩ := q
  refine ⟨max M N,fun n l x => ?_⟩
  rw [Function.comp_apply,q _ (by omega),p _ (by omega),action_compose,Nat.add_assoc]

theorem Follows.nonamenable (p : Follows z u k g) (r : Stage z (X ⊕ₗ ℕ)) :
    ¬ ∀ x y, Edge r x y ↔ Mem x (head z (X ⊕ₗ ℕ)) ∧ g x = y := by
  intro e
  apply no_restriction z u r
  intro x y
  rw [e,p.old,(block_injective z).eq_iff,and_iff_right (inside_block z _)]

#print axioms late_family
#print axioms Follows.map
#print axioms Follows.old
#print axioms Follows.comp
#print axioms Follows.nonamenable

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
