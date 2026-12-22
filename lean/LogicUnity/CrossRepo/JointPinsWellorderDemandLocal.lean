import LogicUnity.CrossRepo.JointPinsWellorderDemandBarrier

/-!
# A single finite set detects every sufficiently small member of a set without a minimum
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
local notation "origin" => zeroAt z
variable {y : ℕ → Height z X} {B₀ : Set (Height z X)}

def ManyOn (ρ : X → O) (k : ℕ) (F : Finset X) (a : Height z X) :=
  ∃ G ⊆ F, k < G.card ∧ ∀ c ∈ G, ρ c < need z a c

noncomputable def support (a : Height z X) : Finset X := (need_finite z a).toFinset

theorem support_of_high {a : Height z X} (p : d < need z a c) :
    c ∈ support z a := by
  rw [support,Set.Finite.mem_toFinset]
  intro e
  rw [e] at p
  exact (show (0 : Ordinal) ≤ d.val from bot_le).not_gt p

variable [WellFoundedLT X]

theorem many_previous (h : ∀ n, y (n+1) < y n) (ρ : X → O) (k : ℕ) :
    ∃ i j, i < j ∧ ManyOn z ρ k (support z (y i)) (y j) := by
  obtain ⟨f,m,s,t,p⟩ := simultaneous z h
  obtain ⟨F,u,e⟩ := t.exists_subset_card_eq (k+1)
  obtain ⟨N,v⟩ := p F (fun _ l => u l) ρ
  exact ⟨_,_,m (Nat.lt_succ_self N),F,fun _ l => support_of_high z (v N le_rfl _ l),
    by omega,v _ (Nat.le_succ N)⟩

theorem many_local (h : B₀.Nonempty) (l : ∀ b ∈ B₀, ∃ a ∈ B₀, a < b)
    (ρ : X → O) (k : ℕ) :
    ∃ F : Finset X, ∃ b ∈ B₀, ∀ a ∈ B₀, a ≤ b → ManyOn z ρ k F a := by
  classical
  by_contra! v
  have p (s : Finset X × ↥B₀) : ∃ a : ↥B₀, a.val < s.2.val ∧ ¬ ManyOn z ρ k s.1 a.val := by
    obtain ⟨b,t,g⟩ := l _ s.2.prop
    obtain ⟨a,u,r,e⟩ := v s.1 b t
    exact ⟨⟨a,u⟩,r.trans_lt g,e⟩
  choose a d r using p
  let b := Nat.rec (motive:=fun _ => Finset X × ↥B₀) (support z h.choose,⟨h.choose,h.choose_spec⟩)
    (fun _ s => (s.1 ∪ support z (a s).val,a s))
  let y := fun i => (b i).2.val
  have m : Monotone (fun i => (b i).1) :=
    monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  obtain ⟨i,j,w,F,t,q,u⟩ := many_previous z (y:=y) (fun i => d (b i)) ρ k
  obtain _|j := j
  · omega
  have t' : F ⊆ (b j).1 := by
    cases i with
    | zero => exact (t.trans (by exact Finset.Subset.refl _ : support z (y 0) ⊆ (b 0).1)).trans (m (Nat.zero_le j))
    | succ i => exact (t.trans (show support z (y (i+1)) ⊆ (b (i+1)).1 from
        Finset.subset_union_right)).trans (m (by omega : i+1 ≤ j))
  exact r (b j) ⟨F,t',q,u⟩

#print axioms support_of_high
#print axioms many_previous
#print axioms many_local

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
