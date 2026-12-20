import LogicUnity.CrossRepo.JointPinsFullRecovery

/-!
# Exact comparison of internal algebras with countable address diagrams

Even a bare action on a well-order with locally finite generated cuts
is enough to produce a solution with both native diagrams and the
four laws, on a domain around any prescribed small set. The additional
placement of the finite table entries suffices for faithful actions.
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
open RealizeQiUniversality (initial root ops build)
open RealizeQiLeast (initial_gamma)
variable {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] {B : EmbeddingAlgebra Y} {z : B.A}
variable {S : Set ℕ} {e : ℕ → IterUlt M} {obs : Y → IterUlt M}


variable {T : Set (IterUlt M)} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ) (a : #T ≤ κ) (m : κ ≤ #Ω)

def NativeOn (S : Set ℕ) (T : Set I) (κ : Cardinal.{u}) :=
  ∃ (H A : Set I) (B : EmbeddingAlgebra.{u,0} A) (C : ComposeLaws B) (z : B.A),
    T ⊆ H ∧ #A ≤ κ ∧ Pattern H A B z ∧ Laver B C ∧ Matches S A B z

def FaithfulOn (S : Set ℕ) (T : Set I) (κ : Cardinal.{u}) :=
  ∃ (H A : Set I) (B : EmbeddingAlgebra.{u,0} A) (C : ComposeLaws B) (z : B.A),
    T ⊆ H ∧ #A ≤ κ ∧ Solution H A B C z ∧ Matches S A B z

theorem FaithfulOn.native (v : FaithfulOn S T κ) : NativeOn S T κ := by
  obtain ⟨H,A,B,C,z,h,b,w,y⟩ := v
  exact ⟨H,A,B,C,z,h,b,w.toPattern,w.laver,y⟩

theorem NativeOn.addresses (v : NativeOn S T κ) : Addresses M S := by
  obtain ⟨_,_,_,_,_,_,_,w,_,y⟩ := v
  exact ⟨_,_,Tracks.critical y (leveled_of_F w.forces)⟩

include l a m

theorem criterion : Addresses M S ↔ NativeOn S T κ := by
  refine ⟨?_,NativeOn.addresses⟩
  rintro ⟨L,e,t⟩
  obtain ⟨H,f,y,d,h,v⟩ := t.copy (at_zero L) l a m
  have u : Laver (initial L) (ops L) := laver _
  obtain ⟨B,C,z,w,k,r,_⟩ := compatible _ _ v h t u
  exact ⟨H,_,B,C,z,y,d,w,k,r⟩

theorem upgrade (t : Tracks S B z obs)
    (h : LocallyFinite (Set.range (B.crit ∘ term B z))) : NativeOn S T κ :=
  (criterion l a m).mp (t.addresses h)

theorem Entries.faithful (v : Entries M S) : FaithfulOn S T κ := by
  obtain ⟨L,e,t⟩ := v
  obtain ⟨H,f,y,d,h,v⟩ := t.copy (generator L).zero l a m
  obtain ⟨B,C,z,_,_,r,u⟩ := compatible _ _ v h t (RealizeQiUniversality.laws L)
  exact ⟨H,_,B,C,z,y,d,u (fun _ _ w => Subtype.ext w),r⟩

theorem with_inj (t : Addresses M S)
    (i : ∀ L : Leveled, Function.Injective (initial L).act) : FaithfulOn S T κ := by
  obtain ⟨L,e,t⟩ := t
  obtain ⟨H,f,y,d,h,v⟩ := t.copy (at_zero L) l a m
  have u : Laver (initial L) (ops L) := laver _
  obtain ⟨B,C,z,_,_,r,g⟩ := compatible _ _ v h t u
  exact ⟨H,_,B,C,z,y,d,g (i L),r⟩

omit l a m in
theorem countable_criterion (b : T.Countable) :
    Addresses M S ↔ NativeOn S T ℵ₀ := by
  haveI := infinite_base M
  exact criterion le_rfl (le_aleph0_iff_set_countable.mpr b) (aleph0_le_mk Ω)

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.NativeOn.addresses
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.criterion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.upgrade
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Entries.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.with_inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.countable_criterion
