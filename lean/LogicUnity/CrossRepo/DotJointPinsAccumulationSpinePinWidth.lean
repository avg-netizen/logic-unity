import LogicUnity.CrossRepo.DotJointPinsAccumulationSidePinWidth
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalSide

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationSpinePinWidth

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationSidePinWidth

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w v h k : Ω}

theorem missing_spine_stop_unbounded_pin_width
    (U : QuietObstruction q d t δ) (da : d < a) (at' : a ≤ t) (ak : a < k)
    (Pa : ReachParent a w) (Rh : Reach v h)
    (Top : IsGreatest {z | Reach a z} h) (Missing : ¬ChainStop d a v k)
    (Moves : ∀ z < a, ∃ s, z < s ∧ s < a ∧ AnyMotion (o) d s) :
    ∀ (m : ℕ) (A : Finset Ω), (∀ z ∈ A, z < k) →
      ∃ (F : Finset Ω) (b : Ω) (f : Ω → Ω),
        A ⊆ F ∧ PosCopy b d F f ∧ w < f d ∧ Reach (f d) v ∧
        IsGreatest {z | Reach (f d) z} h ∧ PinWidth (f d) h m := by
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
  let p : Fin (m+1) → Ω := fun i => (seq i).val
  have Pm (i : Fin (m+1)) := (seq i).property.2
  have Pa' (i : Fin (m+1)) := (seq i).property.1
  choose s K using (fun i : Fin (m+1) => exists_covBy_of_noMaxOrder (p i))
  have Sa (i : Fin (m+1)) := le_of_not_gt ((K i).2 (Pa' i))
  have Pins (i : Fin (m+1)) := QuietObstruction.direct hreg U ((Pm i).choose_spec.trim (K i))
    ((Sa i).trans at')
  let T : Finset Ω := insert d (A ∪ (Finset.univ.image p ∪ Finset.univ.image s))
  have TL (z : Ω) (mem : z ∈ T) : z < k := by
    simp only [T,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at mem
    rcases mem with rfl|q|⟨i,rfl⟩|⟨i,rfl⟩
    exacts [da.trans ak,AL _ q,(Pa' i).trans ak,(Sa i).trans_lt ak]
  unfold ChainStop at Missing
  push Not at Missing
  obtain ⟨F,b,f,I,Q,R,df⟩ := Missing T TL
  have dT := I (show d ∈ T by simp [T])
  have PT (i : Fin (m+1)) : p i ∈ F := I (by simp [T])
  have ST (i : Fin (m+1)) : s i ∈ F := I (by simp [T])
  have Sub : A ⊆ T := fun z m => by simp [T,m]
  have Rf := reach_trans R Rh
  have af := (show Reach a h from Top.1).lower df.le (reach_le Rf)
  have Tl : IsGreatest {z | Reach (f d) z} h :=
    ⟨Rf,fun _ Rz => Top.2 (reach_trans af Rz)⟩
  have Wh := Top.2 (reach_trans (show Reach a w from Pa.reach) (reach_refl w))
  have Lw : w ≤ f d := le_of_not_gt fun L => Pa.gap _ df L (Rf.lower L.le Wh)
  have i₀ : Fin (m+1) := ⟨0,Nat.zero_lt_succ _⟩
  have P₀ := (Pins i₀).map Q dT (PT i₀) (ST i₀)
  have B₀ := Q.mono _ dT _ (PT i₀) (Pm i₀).choose_spec.1
  have Wf : w < f d := Lw.lt_of_ne fun E => Pa.no_cofinal (E.symm ▸ P₀.cofinal B₀)
  refine ⟨F,b,f,Sub.trans I,Q,Wf,R,Tl,⟨⟨f ∘ (fun i : Fin m => p i.castSucc),
    f ∘ (fun i : Fin m => s i.castSucc),?_,?_⟩⟩⟩
  · intro i i' lt
    exact Q.mono _ (PT i.castSucc) _ (PT i'.castSucc) (Inc lt)
  · intro j
    let i := j.castSucc
    show f d < f (p i) ∧ f (p i) < f (s i) ∧ f (s i) ≤ h ∧ DirectPin (f d) (f (p i)) (f (s i))
    have Dp := (Pm i).choose_spec.1
    have Rd := (U.limit.reach hreg U.lt.le).2.lower (Dp.trans (K i).lt).le ((Sa i).trans at')
    have Rs' : Reach (f d) (f (s i)) := Q.keep _ _ _ Rd (fun _ _ => ⟨dT,ST i⟩)
    exact ⟨Q.mono _ dT _ (PT i) Dp,Q.mono _ (PT i) _ (ST i) (K i).lt,
      Tl.2 Rs',(Pins i).map Q dT (PT i) (ST i)⟩

#print axioms missing_spine_stop_unbounded_pin_width
end LogicUnity.CrossRepo.DotJointPinsAccumulationSpinePinWidth
