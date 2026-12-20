import LogicUnity.CrossRepo.JointPinsFullLimitNormal

/-!
Deleting unused coordinates is equivalent to the omission range test

The easy implication of the range test is automatic. The converse
allows erasing one unused position and inductively every such position.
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

def Exact (z : D.A) : Prop := ∀ i n, ¬Care z n i → n ∈ Set.range (step z i)

theorem range_silent (h : n ∈ Set.range (step z i)) : ¬Care z n i := by
  obtain ⟨m,rfl⟩ := h
  exact insensitive _ _ _

theorem range_small (z : D.A) (i n : ℕ) :
    n ∈ Set.range (step z i) ↔ ∃ m ≤ n, step z i m = n := by
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m,(increasing z i).id_le _,rfl⟩
  rintro ⟨m,_,h⟩
  exact ⟨m,h⟩

theorem exact_test (z : D.A) :
    Exact z ↔ ∀ i n, step z i n = step z (i+1) n ↔ ∃ m ≤ n, step z i m = n := by
  simp only [←range_small]
  exact ⟨fun u i n => ⟨fun h => u i n (fun c => c h),fun h => of_not_not (range_silent h)⟩,
    fun h i n l => (h i n).mp (of_not_not l)⟩

theorem erase_one (u : Exact z) (x : State X) (l : a ∈ x.1) (m : a ∉ active z x) :
    ∃ n, add z (x.1.erase a,n) a = x := by
  have r : pos (x.1.erase a) a = pos x.1 a := by
    rw [←pos_left (b:=a) le_rfl,Finset.insert_erase l]
  obtain ⟨n,t⟩ := u _ _ (fun c => m ((mem_active _).mpr ⟨l,c⟩))
  exact ⟨n,by rw [fresh z (Finset.notMem_erase _ _),r,t,Finset.insert_erase l]⟩

theorem compress (u : Exact z) (x : State X) :
    ∃ n, Twin z x (active z x,n) := by
  suffices ∀ k, ∀ t : State X, t.1.card = k → ∃ n, Twin z t (active z t,n) from
    this _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t e
    by_cases c : t.1 ⊆ active z t
    · rw [Finset.Subset.antisymm (active_sub _ _) c]
      exact ⟨t.2,twin_self z t⟩
    obtain ⟨a,l,m⟩ := Finset.not_subset.mp c
    obtain ⟨n,w⟩ := erase_one u t l m
    let y : State X := (t.1.erase a,n)
    have lt : y.1.card < k := e ▸ Finset.card_erase_lt_of_mem l
    obtain ⟨b,r⟩ := ih _ lt y rfl
    have v : Twin z t y := w ▸ twin_add z y a
    rw [v.active_eq]
    exact ⟨b,v.trans r⟩

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.range_silent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.range_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.exact_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.erase_one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.compress
