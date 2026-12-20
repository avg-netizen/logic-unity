import LogicUnity.CrossRepo.JointPinsClosureWindow

/-!
# Finite sets of reach predecessors

A finite test can enforce a lower bound at q when there are only
finitely many points reaching q from below. With a fixed higher
endpoint, a finite set of intermediate reach predecessors also
enforces the upper bound.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {F : Finset Ω} {f : Ω → Ω}

def Earlier (q : Ω) := {r | r < q ∧ Reach r q}

def Between (q t : Ω) := {r | q < r ∧ r < t ∧ Reach r t}

omit [WellFoundedLT Ω] in
theorem no_injection_insert {B : Finset Ω} (A : q ∉ B) (m : OrderOn F f)
    (z : insert q B ⊆ F) (K : ∀ r ∈ insert q B, f r ∈ B) : False := by
  classical
  have W : (insert q B).image f ⊆ B := by
    intro x hx
    obtain ⟨r,h,rfl⟩ := Finset.mem_image.mp hx
    exact K _ h
  have inj : Set.InjOn f (↑(insert q B) : Set Ω) := by
    intro r r' s s' eq
    rcases lt_trichotomy r s with h|h|h
    · exact ((m _ (z r') _ (z s') h).ne eq).elim
    · exact h
    exact ((m _ (z s') _ (z r') h).ne eq.symm).elim
  have bad := Finset.card_le_card W
  rw [Finset.card_image_of_injOn inj,Finset.card_insert_of_notMem A] at bad
  omega

theorem earlier_floor (D : (Earlier q).Finite) (R : Reach q t)
    (H : PosCopy a b F f) (z : D.toFinset ⊆ F) (Q : q ∈ F) (T : t ∈ F)
    (u : q ≤ f t) : q ≤ f q := by
  classical
  by_contra! g
  have mem (r) : r ∈ D.toFinset ↔ r < q ∧ Reach r q := Set.Finite.mem_toFinset D
  have B : insert q D.toFinset ⊆ F := Finset.insert_subset Q z
  refine no_injection_insert (fun k => (lt_irrefl _) ((mem _).mp k).1) H.mono B ?_
  intro r h
  have c : f r < q ∧ Reach r t := by
    rcases Finset.mem_insert.mp h with rfl|d
    · exact ⟨g,R⟩
    obtain ⟨e,U⟩ := (mem _).mp d
    exact ⟨(H.mono _ (z d) _ Q e).trans g,E.comp U R⟩
  have v : Reach (f r) (f t) := H.keep _ _ _ c.2 (fun _ _ => ⟨B h,T⟩)
  exact (mem _).mpr ⟨c.1,v.lower c.1.le u⟩

theorem between_ceiling (D : (Between q t).Finite) (R : Reach q t) (l : q < t)
    (H : PosCopy a b F f) (z : D.toFinset ⊆ F) (Q : q ∈ F) (T : t ∈ F)
    (u : f t = t) : f q ≤ q := by
  classical
  by_contra! g
  have mem (r) : r ∈ D.toFinset ↔ q < r ∧ r < t ∧ Reach r t := Set.Finite.mem_toFinset D
  have B : insert q D.toFinset ⊆ F := Finset.insert_subset Q z
  refine no_injection_insert (fun k => (lt_irrefl _) ((mem _).mp k).1) H.mono B ?_
  intro r h
  have c : q < f r ∧ r < t ∧ Reach r t := by
    rcases Finset.mem_insert.mp h with rfl|d
    · exact ⟨g,l,R⟩
    obtain ⟨e,U⟩ := (mem _).mp d
    exact ⟨g.trans (H.mono _ Q _ (z d) e),U⟩
  have v : Reach (f r) (f t) := H.keep _ _ _ c.2.2 (fun _ _ => ⟨B h,T⟩)
  rw [u] at v
  exact (mem _).mpr ⟨c.1,(H.mono _ (B h) _ T c.2.1).trans_eq u,v⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.earlier_floor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.between_ceiling
