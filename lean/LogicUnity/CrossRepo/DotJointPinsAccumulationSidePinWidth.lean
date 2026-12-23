import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalSide

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationSidePinWidth

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlateauTerminalSide

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w v k : Ω}

structure PinWidth (b h : Ω) (m : ℕ) : Prop where
  witness : ∃ p s : Fin m → Ω, StrictMono p ∧
    ∀ i, b < p i ∧ p i < s i ∧ s i ≤ h ∧ DirectPin b (p i) (s i)

/-- Missing terminal stops force unbounded outgoing width in proper side
branches, uniformly after any finite support is enriched. The width is
of actual pins and the entire roofs lie below the pinned child. -/
theorem missing_terminal_stop_unbounded_pin_width
    (U : QuietObstruction q d t δ) (da : d < a) (at' : a ≤ t) (ak : a < k)
    (Pa : ReachParent a w) (vw : v < w) (Missing : ¬ChainStop d a v k)
    (Moves : ∀ z < a, ∃ s, z < s ∧ s < a ∧ AnyMotion (o) d s) :
    ∀ (m : ℕ) (A : Finset Ω), (∀ z ∈ A, z < k) →
      ∃ (F : Finset Ω) (b : Ω) (f : Ω → Ω) (l : Ω),
        A ⊆ F ∧ PosCopy b d F f ∧ a < f d ∧ Reach (f d) v ∧ l < w ∧
        IsGreatest {z | Reach (f d) z} l ∧ PinWidth (f d) l m := by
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
  intro m A AL
  let p : Fin m → Ω := fun i => (seq i).val
  have Pm (i : Fin m) := (seq i).property.2
  have Pa' (i : Fin m) := (seq i).property.1
  choose s K using (fun i : Fin m => exists_covBy_of_noMaxOrder (p i))
  have Sa (i : Fin m) := le_of_not_gt ((K i).2 (Pa' i))
  have Pins (i : Fin m) := QuietObstruction.direct hreg U ((Pm i).choose_spec.trim (K i))
    ((Sa i).trans at')
  let T : Finset Ω := insert d (A ∪ (Finset.univ.image p ∪ Finset.univ.image s))
  have TL (z : Ω) (mem : z ∈ T) : z < k := by
    simp only [T,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at mem
    rcases mem with rfl|q|⟨i,rfl⟩|⟨i,rfl⟩
    exacts [da.trans ak,AL _ q,(Pa' i).trans ak,(Sa i).trans_lt ak]
  obtain ⟨F,b,f,l,I,Q,df,R,L,Tl⟩ := terminal_missing_stop_images hreg Pa vw Missing T TL
  have dT := I (show d ∈ T by simp [T])
  have PT (i : Fin m) : p i ∈ F := I (by simp [T])
  have ST (i : Fin m) : s i ∈ F := I (by simp [T])
  have Sub : A ⊆ T := fun z m => by simp [T,m]
  refine ⟨F,b,f,l,Sub.trans I,Q,df,R,L,Tl,⟨⟨f ∘ p,f ∘ s,?_,?_⟩⟩⟩
  · show StrictMono (f ∘ p)
    intro i i' lt
    exact Q.mono _ (PT i) _ (PT i') (Inc lt)
  · intro i
    show f d < f (p i) ∧ f (p i) < f (s i) ∧ f (s i) ≤ l ∧ DirectPin (f d) (f (p i)) (f (s i))
    have Dp := (Pm i).choose_spec.1
    have Rd := (U.limit.reach hreg U.lt.le).2.lower (Dp.trans (K i).lt).le ((Sa i).trans at')
    have Rs' : Reach (f d) (f (s i)) := Q.keep _ _ _ Rd (fun _ _ => ⟨dT,ST i⟩)
    exact ⟨Q.mono _ dT _ (PT i) Dp,Q.mono _ (PT i) _ (ST i) (K i).lt,
      Tl.2 Rs',(Pins i).map Q dT (PT i) (ST i)⟩

#print axioms missing_terminal_stop_unbounded_pin_width
end LogicUnity.CrossRepo.DotJointPinsAccumulationSidePinWidth
