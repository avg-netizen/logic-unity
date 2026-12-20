import LogicUnity.CrossRepo.JointPinsFullLimitErase

/-!
Exactly when the predilator adds no points at the first infinite order

The test uses only a pair of adjacent omissions and a bounded search
for a preimage. The same criterion removes all auxiliary positions.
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
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
variable {z} {o : Obj z X} {v₀ : State (Room X)}
open RnDilatorIteratedCollapse (Predilator Dilator Trace Psi psi_wellFounded normalForm_exists_unique)
variable {k l : ℕ}

theorem whole (u : Exact z) (o : Obj z X) :
    ∃ n, ∃ h : Bounded z (supp o,n), direct h = o := by
  obtain ⟨n,t⟩ := compress u (rep o).val
  have w : map (pinAt X) (supp o,n) = (active z (rep o).val,n) :=
    Prod.ext (pinned o) rfl
  have h := (bounded_map z (pinAt X) (supp o,n)).mp (by rw [w];exact t.bounded.mp (rep o).property.1)
  refine ⟨n,h,?_⟩
  apply Eq.trans _ (name_rep o)
  apply (name_eq _ _).mpr
  change Twin z (map (pinAt X) (supp o,n)) (rep o).val
  rw [w]
  exact t.symm

theorem hit (x : State ℕ) (h : Bounded z x) :
    direct h ∈ Set.range (anchor z) := by
  obtain ⟨k,l⟩ := covers_range 0 x.1
  let y := grow z (Finset.range k) x
  have p : y.1 = Finset.range k := (support z _ _).trans (Finset.union_eq_left.mpr l)
  have b : y.2 < ax k := by
    have r : y.2 < ax y.1.card := (bounded_grow z _ _).mpr h
    rwa [p,Finset.card_range] at r
  refine ⟨y.2,?_⟩
  rw [anchor_at b,direct_eq,←p]
  exact twin_grow _ _ _

theorem onto_exact (w : Function.Surjective (anchor z)) : Exact z := by
  intro i n h
  have v : anchor z n ∈ Set.range (relabel z (skipEmb i)) := by
    apply (relabel_range _ _).mpr
    intro j l
    have m : j ≠ i := fun e => h ((anchor_support z n i).mp (e ▸ l))
    exact (PairSlots.skip_range i j).mpr m
  obtain ⟨o,u⟩ := v
  obtain ⟨m,rfl⟩ := w o
  exact ⟨m,(anchor_mono z).injective ((anchor_step z _ _).symm.trans u)⟩

theorem onto_iff (z : D.A) : Function.Surjective (anchor z) ↔ Exact z := by
  refine ⟨onto_exact,fun u o => ?_⟩
  obtain ⟨_,h,l⟩ := whole u o
  obtain ⟨m,t⟩ := hit _ h
  exact ⟨m,t.trans l⟩

theorem all_pure (z : D.A) :
    Exact z ↔ ∀ (X : Type) [LinearOrder X] (o : Obj z X),
      ∃ x : State X, ∃ h : Bounded z x, direct h = o := by
  constructor
  · intro u X _ o
    obtain ⟨n,h,l⟩ := whole u o
    exact ⟨_,h,l⟩
  intro t
  apply onto_exact
  intro o
  obtain ⟨x,h,rfl⟩ := t ℕ o
  exact hit x h

theorem adds_iff (z : D.A) :
    (∃ x : Obj z ℕ, x ∉ Set.range (anchor z)) ↔
      ∃ i n, step z i n = step z (i+1) n ∧ ∀ m ≤ n, step z i m ≠ n := by
  rw [←not_forall]
  change (¬ Function.Surjective (anchor z)) ↔ _
  rw [onto_iff,Exact]
  simp only [Care,range_small]
  push Not
  rfl

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.whole
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.hit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.onto_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.onto_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.all_pure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.adds_iff
