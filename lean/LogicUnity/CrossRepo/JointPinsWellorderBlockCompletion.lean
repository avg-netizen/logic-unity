import LogicUnity.CrossRepo.JointPinsWellorderBlockBoundary

/-!
# Exact finite agreement closure of the omission monoid on the later model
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
variable {f g : ℕ → ℕ}

open Reindex (route strict)

def Approximated (a : Stage z (X ⊕ₗ ℕ) → Stage z (X ⊕ₗ ℕ)) :=
  ∀ s : Finset (Stage z (X ⊕ₗ ℕ)), ∃ l : List ℕ, ∀ x ∈ s, a x = reindex z (strict l) x

noncomputable def mark (X : Type) [LinearOrder X] (i : ℕ) :=
  block z (point z (threshold z X i))

theorem mark_inj : Function.Injective (mark z X) :=
  (block_injective z).comp ((retract z).injective.comp (threshold_strict z).injective)

theorem approximated (h : StrictMono f) : Approximated z (X:=X) (reindex z h) := by
  intro s
  obtain ⟨n,_,y,e⟩ := late_family z 0 (fun x : s => x.val)
  refine ⟨Reindex.word h n,fun x l => ?_⟩
  have q : tailMap z n (y ⟨x,l⟩) = x := congrFun e ⟨x,l⟩
  rw [← q]
  exact reindex_agree z h (strict (Reindex.word h n))
    (fun j u => (Reindex.match_word h u.le).symm) _

variable {z} {a : Stage z (X ⊕ₗ ℕ) → Stage z (X ⊕ₗ ℕ)}

theorem Approximated.indices (p : Approximated z a) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, a (mark z X i) = mark z X (f i) := by
  classical
  have h (i : ℕ) : ∃ j, a (mark z X i) = mark z X j := by
    obtain ⟨l,t⟩ := p {mark z X i}
    exact ⟨_,(t _ (Finset.mem_singleton_self _)).trans (on_markers z (strict l) i)⟩
  choose f e using h
  refine ⟨f,?_,e⟩
  intro i j l
  obtain ⟨r,t⟩ := p {mark z X i,mark z X j}
  have q (k : ℕ) (v : mark z X k ∈ ({mark z X i,mark z X j} : Finset _)) :
      f k = route r k :=
    mark_inj z ((e k).symm.trans ((t _ v).trans (on_markers z (strict r) k)))
  rw [q i (by simp),q j (by simp)]
  exact strict r l

theorem Approximated.exact (p : Approximated z a) :
    ∃ (f : ℕ → ℕ) (h : StrictMono f), a = reindex z h := by
  classical
  obtain ⟨f,h,e⟩ := p.indices
  refine ⟨f,h,?_⟩
  funext x
  obtain ⟨n,y,rfl⟩ := tail_onto z x
  obtain ⟨r,t⟩ := p (insert (tailMap z n y) ((Finset.range n).image (mark z X)))
  have q (k : ℕ) (l : k < n) : f k = route r k :=
    mark_inj z ((e k).symm.trans ((t _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr l)))).trans (on_markers z (strict r) k)))
  exact (t _ (Finset.mem_insert_self ..)).trans (reindex_agree z h (strict r) q y).symm

#print axioms mark_inj
#print axioms approximated
#print axioms Approximated.indices
#print axioms Approximated.exact

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
