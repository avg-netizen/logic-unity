import LogicUnity.CrossRepo.JointPinsWellorderDemandSimultaneous

/-!
# A finite test on each infinite set of positions suffices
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

/-- Each infinite set has a finite subset on which no profile in B₀
can exceed all the chosen bounds simultaneously. -/
def Blocks (B₀ : Set (Height z X)) :=
  ∀ s : Set X, s.Infinite → ∃ F : Finset X, (∀ c ∈ F, c ∈ s) ∧
    ∃ ρ : X → O, ∀ a ∈ B₀, ∃ c ∈ F, need z a c ≤ ρ c

def Few (ρ : X → O) (k : ℕ) (a : Height z X) :=
  ∀ F : Finset X, (∀ c ∈ F, ρ c < need z a c) → F.card ≤ k

theorem few_blocks (ρ : X → O) (k : ℕ) : Blocks z {a | Few z ρ k a} := by
  intro s v
  obtain ⟨F,u,w⟩ := v.exists_subset_card_eq (k+1)
  refine ⟨F,fun _ h => u h,ρ,fun a l => ?_⟩
  by_contra! q
  have t := l F q
  omega

theorem blocks_of_size (h : ∀ s : Set X, s.Infinite →
    ∃ t : Set X, t.Infinite ∧ t ⊆ s ∧ ∃ ρ : X → O, ∃ k : ℕ, ∀ a ∈ B₀,
      ∀ F : Finset X, (∀ c ∈ F, c ∈ t ∧ ρ c < need z a c) → F.card ≤ k) :
    Blocks z B₀ := by
  intro s l
  obtain ⟨t,u,v,ρ,k,r⟩ := h s l
  obtain ⟨F,p,q⟩ := u.exists_subset_card_eq (k+1)
  refine ⟨F,fun _ w => v (p w),ρ,fun a m => ?_⟩
  by_contra! e
  have d := r a m F (fun c w => ⟨p w,e c w⟩)
  omega

variable [WellFoundedLT X]

theorem blocks_order (h : Blocks z B₀) : WellFoundedLT B₀ := by
  constructor
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨y,t⟩
  obtain ⟨f,_,s,l,b⟩ := simultaneous z (y:=fun n => (y n).val) t
  obtain ⟨F,u,ρ,m⟩ := h s l
  obtain ⟨N,v⟩ := b F u ρ
  obtain ⟨c,p,q⟩ := m _ (y (f N)).prop
  exact q.not_gt (v N le_rfl c p)

theorem few_order (ρ : X → O) (k : ℕ) :
    WellFoundedLT {a : Height z X // Few z ρ k a} := blocks_order z (few_blocks z ρ k)

theorem eventually_wide (h : ∀ n, y (n+1) < y n) (ρ : X → O) (k : ℕ) :
    ∃ N, ∀ n ≥ N, ∃ F : Finset X, k < F.card ∧ ∀ c ∈ F, ρ c < need z (y n) c := by
  by_contra! t
  obtain ⟨f,v,w⟩ := Nat.exists_strictMono_subsequence (P:=fun n => Few z ρ k (y n))
    (fun N => by
      obtain ⟨n,l,p⟩ := t (N+1)
      refine ⟨n,l,fun F q => le_of_not_gt fun m => ?_⟩
      obtain ⟨c,u,r⟩ := p F m
      exact r.not_gt (q c u))
  let p := fun n => (⟨y (f n),w n⟩ : {a : Height z X // Few z ρ k a})
  exact (wellFounded_iff_isEmpty_descending_chain.mp (few_order z ρ k).wf).false
    ⟨p,fun n => strictAnti_nat_of_succ_lt h (v (Nat.lt_succ_self n))⟩

#print axioms few_blocks
#print axioms blocks_of_size
#print axioms blocks_order
#print axioms few_order
#print axioms eventually_wide

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
