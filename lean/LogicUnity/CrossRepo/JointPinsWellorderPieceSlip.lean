import LogicUnity.CrossRepo.JointPinsWellorderPieceBoundary

/-!
# A final segment without a least name forces infinitely many strict changes at its boundaries
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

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
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb)
variable (L : Leveled)
local notation "γ" => RealizeAbstractTables.gamma A z
local notation "LS" => RealizeQiUniversality.initial L
local notation "gen₀" => RealizeQiUniversality.root L
local notation "raw" => Limit.RawName («D»:=LS) gen₀
local notation "obj" => Limit.Obj («D»:=LS) gen₀
local notation "lt₀" => @Limit.Less X _ LS gen₀
local notation "rename₀" => Limit.relabel («D»:=LS) gen₀
local notation "cp" => @Limit.pred LS gen₀
local notation "pin" => Limit.axis («D»:=LS) gen₀
local notation "Ω₀" => FirstUncountable
local notation "validAt" => @Limit.CountableTest LS gen₀
local notation "Num" => number z L
local notation "inc" => step z L
variable {s : Set (Limit.Obj («D»:=RealizeQiUniversality.initial L)
  (RealizeQiUniversality.root L) FirstUncountable)}
local notation "E₀" => entry z L
variable {p : ℕ → FirstUncountable}

theorem boundary_returns (k : ℕ) (v : s.Nonempty) (u : IsUpperSet s)
    (l : ∀ b ∈ s, ∃ a ∈ s, a < b) :
    Returns z L k (boundary z L k v u) := by
  let p := boundary z L k v u
  have h := boundary_consistent z L k v u
  intro N
  by_contra! w
  have e (n : ℕ) (q : N ≤ n) : E₀ k n (p n) = E₀ k N (p N) := by
    induction n,q using Nat.le_induction with
    | base => rfl
    | succ m r ih =>
      have t : p (m+1) = inc k m (p m) := (consistent_le z L h m).antisymm (w m r)
      rw [t,entry_step,ih]
  obtain ⟨a,t,b⟩ := l _ (boundary_mem z L k v u N)
  let m := N + (Limit.supp a).card
  obtain ⟨x,q⟩ := entry_late z L k a m (by unfold m; omega)
  have r := (boundary_le z L k v u m x).mpr (q.symm ▸ t)
  exact b.not_ge ((e m (by unfold m; omega)).symm.trans_le (((entry_strict z L _ _).monotone r).trans_eq q))

theorem obstruction (h : ¬ validAt) :
    ∃ s : Set (obj Ω₀), s.Nonempty ∧ IsUpperSet s ∧ ∀ b ∈ s, ∃ a ∈ s, a < b := by
  have w : ¬ WellFounded ((· < ·) : obj Ω₀ → obj Ω₀ → Prop) :=
    fun u => h ((full_omega L).mpr ⟨u⟩)
  rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff] at w
  obtain ⟨y,t⟩ := w
  refine ⟨{a | ∃ i, y i ≤ a},⟨_,0,le_rfl⟩,?_,?_⟩
  · rintro _ _ l ⟨i,r⟩
    exact ⟨i,r.trans l⟩
  rintro _ ⟨i,h⟩
  exact ⟨_,⟨i+1,le_rfl⟩,(t i).trans_le h⟩

theorem slip_of_failure (h : ¬ validAt) (k : ℕ) :
    ∃ p, Consistent z L k p ∧ Returns z L k p := by
  obtain ⟨_,v,u,l⟩ := obstruction L h
  exact ⟨_,boundary_consistent z L k v u,boundary_returns z L k v u l⟩

theorem no_slip (h : validAt) (l : ∀ m, p (m+1) ≤ inc k m (p m)) :
    ¬ Returns z L k p := by
  obtain ⟨g,w⟩ := (inequalities_iff z L k).mp h
  let f := fun i => g i (p i)
  have t : Antitone f :=
    antitone_nat_of_succ_le (fun i => ((g _).monotone (l i)).trans (w _ _))
  obtain ⟨N,e⟩ := wellFounded_lt.min_mem _ (Set.range_nonempty f)
  intro u
  obtain ⟨m,b,r⟩ := u N
  have q : f (m+1) < f m := ((g _).strictMono r).trans_le (w _ _)
  exact ((q.trans_le (t b)).trans_eq e).not_ge
    (wellFounded_lt.min_le (Set.mem_range_self (f:=f) (m+1)))

theorem slip_iff (k : ℕ) : ¬ validAt ↔ ∃ p, Consistent z L k p ∧ Returns z L k p :=
  ⟨fun h => slip_of_failure z L h k,by
    rintro ⟨_,h,u⟩ t
    exact no_slip z L t (consistent_le z L h) u⟩

#print axioms boundary_returns
#print axioms obstruction
#print axioms slip_of_failure
#print axioms no_slip
#print axioms slip_iff

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
