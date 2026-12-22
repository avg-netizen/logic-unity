import LogicUnity.CrossRepo.JointPinsWellorderDemandRepeated

/-!
# Finite consecutive tests at late critical labels have exactly the original strength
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
open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled} {y : ℕ → Set.Iio o}
variable {B : ℕ → Finset X} {W : ℕ → List ℕ} {I₀ : ℕ → ℕ}
local notation "labelLess" => @Limit.Less X _ (RealizeQiUniversality.initial L) (RealizeQiUniversality.root L)
local notation "validAt" => @CountableTest (RealizeQiUniversality.initial L) (RealizeQiUniversality.root L)
local notation "γ" => RealizeAbstractTables.gamma A z

def Bands (y : ℕ → O) :=
  ∃ d : O, ∃ k : ℕ, ∀ r : ℕ, ∃ N, ∀ j ≥ N, ∀ n ≥ N,
    ∃ a, y j ≤ a ∧ a ≤ y (j+1) ∧
      ∀ Q ⊆ (Finset.range r).image (· + n), (∀ i ∈ Q, d < demand z a i) → Q.card ≤ k

theorem tests_bands (h : Tests z y) : Bands z y := by
  obtain ⟨d,k,t⟩ := h
  refine ⟨d,k,fun r => ?_⟩
  obtain ⟨N,p⟩ := t r
  exact ⟨N,fun j l n _ => p j l _ (Finset.card_image_le.trans (Finset.card_range r).le)⟩

theorem repeat_move {f : ℕ → ℕ} (m : StrictMono f) (v : 0 < f 0)
    (s : ∀ i, y (f i) = (U) 0 (y i)) (i n : ℕ) :
    n ≤ f^[n] i ∧ y (f^[n] i) = ((U) 0)^[n] (y i) := by
  have t (i : ℕ) : i < f i := by
    induction i with
    | zero => exact v
    | succ i ih => exact lt_of_le_of_lt ih (m (Nat.lt_succ_self i))
  induction n with
  | zero => exact ⟨Nat.zero_le _,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' ((U) 0),s,ih.2]
    exact ⟨ih.1.trans_lt (t _),rfl⟩

theorem bands_iff {f : ℕ → ℕ} (m : StrictMono f) (v : 0 < f 0)
    (u : StrictMono y) (s : ∀ i, y (f i) = (U) 0 (y i)) :
    Bands z y ↔ NarrowGaps z y := by
  refine ⟨?_,fun h => tests_bands z (tests_of_gaps z h)⟩
  rintro ⟨d,k,t⟩
  refine ⟨d,k,fun i => ?_⟩
  obtain ⟨r,w⟩ := orbit_cofinal z (y (i+1))
  obtain ⟨n,g⟩ := t r
  obtain ⟨l,e⟩ := repeat_move z m v s i n
  have p := (repeat_move z m v s (i+1) n).2
  obtain ⟨a,b,c,h⟩ := g _ l n le_rfl
  have r' : y (f^[n] i + 1) ≤ ((U) 0)^[n] (y (i+1)) :=
    (u.monotone (show f^[n] i + 1 ≤ f^[n] (i+1) from
      m.iterate n (Nat.lt_succ_self _))).trans_eq p
  obtain ⟨q,x,j,y'⟩ := pull_range z (e.symm.trans_le b) (c.trans r') w h
  exact move_inside z (u (Nat.lt_succ_self _)) x j y'

theorem bands_gamma : Bands z (γ) ↔ NarrowGaps z (γ) := by
  let L₀ := leveled_of_F (Strong.total (a:=z.val) z.prop)
  let f := @Limit.step (RealizeQiUniversality.initial L₀) (RealizeQiUniversality.root L₀) 0
  have v : 0 < f 0 := by
    rw [← Full.at_zero L₀]
    unfold f
    rw [Limit.base]
    exact kappa_lt_succ _ _ _
  exact bands_iff z (f:=f) (Limit.increasing _ _) v
    (RealizeAbstractTables.strict A z) (gamma_move z L₀ 0)

theorem tests_gamma : Tests z (γ) ↔ NarrowGaps z (γ) :=
  ⟨fun h => (bands_gamma z).mp (tests_bands z h),tests_of_gaps z⟩

theorem bands_critical (h : Bands z (γ)) : Critical ∧ Tables :=
  critical_gaps z ((bands_gamma z).mp h)

#print axioms tests_bands
#print axioms repeat_move
#print axioms bands_iff
#print axioms bands_gamma
#print axioms tests_gamma
#print axioms bands_critical

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
