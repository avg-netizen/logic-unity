import LogicUnity.CrossRepo.JointPinsFiveExtend
import LogicUnity.CrossRepo.JointPinsGapSupport

/-!
# Six identities with the original first pair

All six identities hold on I. Signed preservation and reflection hold
simultaneously on a closed domain of the prescribed size. One more
translated pair of identities would already violate injectivity there.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)
open RealizePair
variable {f : H → IterUlt M}
variable {A : Set (IterUlt M)} {R : IterUlt M → IterUlt M}
local notation "j" => up M
local notation "k" => kShift M
open Five
local notation "T" => omitSlot M 2
variable {U : IterUlt M → IterUlt M}

structure FiveDomain (H A : Set I) (R U : I → I) : Prop extends ApplicationDomain H A R where
  kj : ∀ z, k (j z) = j (j z)
  tj : ∀ z, T (j z) = j (k z)
  tk : ∀ z, T (k z) = k (k z)
  uj : ∀ z, U (j z) = j (R z)
  ut : ∀ z, U (T z) = T (k z)
  fifth_maps : Set.MapsTo U A A
  fifth_diagram : DiagramOn A U
  single : slots (R (s 1)) = {2}

theorem five_domain {F : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #F ≤ κ) (m : κ ≤ #Ω) :
    ∃ (H A : Set I) (R U : I → I), F ⊆ H ∧ #A ≤ κ ∧ FiveDomain H A R U := by
  have t : Blocks Five.least := ⟨wide.mono,rfl⟩
  obtain ⟨H,i,g,f,v⟩ := inside t l b m
  obtain ⟨R,U,e,a,c,d,q⟩ := v.extend_both wide
  have w := wide.toSpacing
  have dom : ApplicationDomain H (Set.range f) R :=
    ⟨v.closed w e d,v.toSeedHull,v.cover,fun _ hx => v.high w d hx,
      fun _ hx _ hy => v.graph w d hx hy,v.replies w d⟩
  refine ⟨H,Set.range f,R,U,i,mk_range_le.trans g,dom,k_up_first_square M,omit_up,omit_k,
    a,c,?_,v.diagram _ q,v.single_gap w d⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,(q x).symm⟩

namespace FiveDomain
variable (d : FiveDomain H A R U)
include d

theorem u_low {x : I} (h : x < s 1) : U x = x := by
  have b : T x = x := shift_fix_lt_seed M _ (skipAt_mono 2) (i:=1)
    (fun i l => if_pos (by omega : i < 2)) h
  simpa only [b,(skip_mover M).fix x h] using d.ut x

theorem u_one : U (s 1) = s 3 := by
  have o : j (s 0) = s 1 := shift_seed M _ succ_strict 0
  rw [←o,d.uj,d.zero]
  exact shift_seed M _ succ_strict 2

theorem u_two : U (s 2) = j (R (s 1)) := by
  have o : j (s 1) = s 2 := shift_seed M _ succ_strict 1
  rw [←o,d.uj]

theorem no_strict : ¬ StrictMono U := by
  intro m
  apply d.no_global
  intro x y h
  have a := m ((up_mover M).mono h)
  rw [d.uj,d.uj] at a
  exact (up_mover M).mono.lt_iff_lt.mp a

theorem coincidence : k (R (s 1)) = j (R (s 1)) := by
  refine le_antisymm (k_le_up _) (le_of_not_gt fun h => ?_)
  have m := (k_lt_up _).mp h
  rw [d.single] at m
  simp at m

theorem collision (V : I → I)
    (vj : V (j (s 2)) = j (U (s 2)))
    (vb : V (omitSlot M 3 (R (s 1))) = omitSlot M 3 (T (R (s 1)))) :
    V (R (s 1)) = V (s 3) := by
  have h : omitSlot M 3 (R (s 1)) = R (s 1) :=
    shift_fix_lt_seed M _ (skipAt_mono 3) 3 (fun i l => if_pos l) d.gap.2
  have l : j (s 2) = s 3 := shift_seed M _ succ_strict 2
  rw [h] at vb
  rw [l,d.u_two] at vj
  rw [vb,vj]
  simp only [omitSlot,up,←shift_comp,slot_agree,d.single,Finset.mem_singleton]
  rintro _ rfl
  rfl

theorem no_next (V : I → I) (m : Set.InjOn V A)
    (vj : ∀ x ∈ A, V (j x) = j (U x))
    (vb : ∀ x ∈ A, V (omitSlot M 3 x) = omitSlot M 3 (T x)) : False := by
  have a := d.maps (d.seeds 1)
  exact d.gap.2.ne (m a (d.seeds 3) (d.collision V (vj _ (d.seeds 2)) (vb _ a)))

end FiveDomain

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.five_domain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.FiveDomain.u_low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.FiveDomain.u_one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.FiveDomain.u_two
#print axioms LogicUnity.CrossRepo.JointPinsRoom.FiveDomain.no_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.FiveDomain.coincidence
#print axioms LogicUnity.CrossRepo.JointPinsRoom.FiveDomain.collision
#print axioms LogicUnity.CrossRepo.JointPinsRoom.FiveDomain.no_next
