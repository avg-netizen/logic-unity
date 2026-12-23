import LogicUnity.CrossRepo.DotJointPinsAccumulationPinWidthDescent

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationUniformPinWidth

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationSidePinWidth

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a k : Ω}

def PinCapacity (b : Ω) (m : ℕ) : Prop := ∀ cap, ¬PinWidth b cap (m+1)

/-- A finite support can exclude *all* images whose outgoing width has a
given finite bound, no matter how many such image roots there are. -/
theorem uniform_old_pin_width_test (U : QuietObstruction q d t δ)
    (da : d < a) (at' : a ≤ t) (ak : a < k)
    (Moves : ∀ z < a, ∃ s, z < s ∧ s < a ∧ AnyMotion (o) d s)
    (m : ℕ) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < k) ∧
      ∀ ⦃F b f⦄, A ⊆ F → PosCopy b d F f → PinWidth (f d) b m := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let X := {s : Ω // s < a ∧ AnyMotion (o) d s}
  obtain ⟨r,_,ra,Mr⟩ := Moves d da
  have Advance : ∀ x : X, ∃ y : X, x.val < y.val := by
    intro x
    obtain ⟨s,xs,sa,M⟩ := Moves x.val x.property.1
    exact ⟨⟨s,sa,M⟩,xs⟩
  choose nxt H using Advance
  let seq : ℕ → X := Nat.rec ⟨r,ra,Mr⟩ (fun _ x => nxt x)
  have Inc : StrictMono (fun n => (seq n).val) := strictMono_nat_of_lt_succ (fun i => H (seq i))
  let p : Fin m → Ω := fun i => (seq i).val
  have Pm (i : Fin m) := (seq i).property.2
  have Pa (i : Fin m) := (seq i).property.1
  choose s K using (fun i : Fin m => exists_covBy_of_noMaxOrder (p i))
  have Sa (i : Fin m) := le_of_not_gt ((K i).2 (Pa i))
  have Pins (i : Fin m) := QuietObstruction.direct hreg U ((Pm i).choose_spec.trim (K i))
    ((Sa i).trans at')
  let A : Finset Ω := insert d (Finset.univ.image p ∪ Finset.univ.image s)
  refine ⟨A,?_,?_⟩
  · intro z mem
    simp only [A,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at mem
    rcases mem with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    exacts [da.trans ak,(Pa i).trans ak,(Sa i).trans_lt ak]
  intro F b f I Q
  have dF := I (show d ∈ A by simp [A])
  have PT (i : Fin m) : p i ∈ F := I (by simp [A])
  have ST (i : Fin m) : s i ∈ F := I (by simp [A])
  refine ⟨⟨f ∘ p,f ∘ s,?_,?_⟩⟩
  · intro i i' L
    exact Q.mono _ (PT i) _ (PT i') (Inc L)
  · intro i
    exact ⟨Q.mono _ dF _ (PT i) (Pm i).choose_spec.1,
      Q.mono _ (PT i) _ (ST i) (K i).lt,(Q.bound _ (ST i)).le,(Pins i).map Q dF (PT i) (ST i)⟩

theorem block_all_bounded_pin_lifts (U : QuietObstruction q d t δ)
    (da : d < a) (at' : a ≤ t) (ak : a < k)
    (Moves : ∀ z < a, ∃ s, z < s ∧ s < a ∧ AnyMotion (o) d s)
    (m : ℕ) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < k) ∧
      ∀ ⦃F b f⦄, A ⊆ F → PosCopy b d F f → ¬PinCapacity (f d) m := by
  obtain ⟨A,AL,AT⟩ := uniform_old_pin_width_test hreg U da at' ak Moves (m+1)
  exact ⟨A,AL,fun {_ b _} I P H => H b (AT I P)⟩

#print axioms uniform_old_pin_width_test
#print axioms block_all_bounded_pin_lifts
end LogicUnity.CrossRepo.DotJointPinsAccumulationUniformPinWidth
