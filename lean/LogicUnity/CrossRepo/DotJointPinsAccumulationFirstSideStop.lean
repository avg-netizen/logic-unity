import LogicUnity.CrossRepo.DotJointPinsAccumulationSideHorizonTail
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationFirstSideStop

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_refl reach_trans)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlateauTerminalSide DotJointPinsAccumulationSidePinWidth
open DotJointPinsAccumulationEndpointTest DotJointPinsAccumulationSideHorizonTail

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w v k : Ω}

theorem exact_side_landing_unbounded_width
    (U : QuietObstruction q d t δ) (da : d < a) (at' : a ≤ t) (ak : a < k)
    {l : Ω} (Top : IsGreatest {z | Reach v z} l) (Missing : ¬NoLift d v k)
    (Moves : ∀ z < a, ∃ s, z < s ∧ s < a ∧ AnyMotion (o) d s) :
    ∀ m : ℕ, PinWidth v l m := by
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
  intro m
  let p : Fin m → Ω := fun i => (seq i).val
  have Pm (i : Fin m) := (seq i).property.2
  have Pa' (i : Fin m) := (seq i).property.1
  choose s K using (fun i : Fin m => exists_covBy_of_noMaxOrder (p i))
  have Sa (i : Fin m) := le_of_not_gt ((K i).2 (Pa' i))
  have Pins (i : Fin m) := QuietObstruction.direct hreg U ((Pm i).choose_spec.trim (K i))
    ((Sa i).trans at')
  let T : Finset Ω := insert d (Finset.univ.image p ∪ Finset.univ.image s)
  have TL (z : Ω) (mem : z ∈ T) : z < k := by
    simp only [T,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at mem
    rcases mem with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    exacts [da.trans ak,(Pa' i).trans ak,(Sa i).trans_lt ak]
  unfold NoLift at Missing
  push Not at Missing
  obtain ⟨F,b,f,I,Q,Eq⟩ := Missing T TL
  have dT := I (show d ∈ T by simp [T])
  have PT (i : Fin m) : p i ∈ F := I (by simp [T])
  have ST (i : Fin m) : s i ∈ F := I (by simp [T])
  rw [← Eq] at Top ⊢
  refine ⟨⟨f ∘ p,f ∘ s,?_,?_⟩⟩
  · show StrictMono (f ∘ p)
    intro i i' lt
    exact Q.mono _ (PT i) _ (PT i') (Inc lt)
  · intro i
    show f d < f (p i) ∧ f (p i) < f (s i) ∧ f (s i) ≤ l ∧ DirectPin (f d) (f (p i)) (f (s i))
    have Dp := (Pm i).choose_spec.1
    have Rd := (U.limit.reach hreg U.lt.le).2.lower (Dp.trans (K i).lt).le ((Sa i).trans at')
    have Rs' : Reach (f d) (f (s i)) := Q.keep _ _ _ Rd (fun _ _ => ⟨dT,ST i⟩)
    exact ⟨Q.mono _ dT _ (PT i) Dp,Q.mono _ (PT i) _ (ST i) (K i).lt,
      Top.2 Rs',(Pins i).map Q dT (PT i) (ST i)⟩


/-- At the least failed side output, arbitrary supports either can land
exactly there, or admit cofinal landings with the very same smaller
horizon. This retains the unbounded pin-width consequence in both cases. -/
theorem first_terminal_side_stop (U : QuietObstruction q d t δ)
    (da : d < a) (at' : a ≤ t) (ak : a < k)
    (Pa : ReachParent a w)
    (Failure : ∃ v, a < v ∧ v < w ∧ ¬ChainStop d a v k)
    (Moves : ∀ z < a, ∃ s, z < s ∧ s < a ∧ AnyMotion (o) d s) :
    ∃ v l, a < v ∧ v < w ∧ l < w ∧ IsGreatest {z | Reach v z} l ∧
      ¬ChainStop d a v k ∧
      ((∀ m, PinWidth v l m) ∨
        (ReachCofinal v v ∧ ∀ m z, z < v →
          ∃ b, z < b ∧ b < v ∧ Reach b v ∧ IsGreatest {u | Reach b u} l ∧ PinWidth b l m)) := by
  classical
  obtain ⟨v,⟨av,vw,Stop⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | a < v ∧ v < w ∧ ¬ChainStop d a v k} Failure
  have B (z : Ω) (R : Reach v z) : z < w :=
    lt_of_not_ge fun W => Pa.gap _ av vw (R.lower vw.le W)
  obtain ⟨l,Top⟩ := bounded_reach_top (fun z R => (B z R).le)
  refine ⟨v,l,av,vw,B _ Top.1,Top,Stop,?_⟩
  by_cases N : NoLift d v k
  · right
    obtain ⟨L,LL,LT⟩ := N
    have Enrich (m : ℕ) (z : Ω) (zv : z < v) :
        ∃ b, z < b ∧ b < v ∧ Reach b v ∧ ∃ l', IsGreatest {u | Reach b u} l' ∧ PinWidth b l' m := by
      have Floor : ChainStop d a z k := by
        rcases le_or_gt z a with za | az
        · exact ⟨∅,by simp,fun {_ _ _} _ _ R => (reach_le R).trans za⟩
        exact Classical.byContradiction fun N => Min _ ⟨az,zv.trans vw,N⟩ zv
      obtain ⟨A,AL,AT⟩ := Floor
      obtain ⟨F,b,f,l',Sub,P,df,R,_,Top',W⟩ := missing_terminal_stop_unbounded_pin_width
        hreg U da at' ak Pa vw Stop Moves m (L ∪ A)
        (fun z m => (Finset.mem_union.mp m).elim (LL z) (AL z))
      have X : z < f d := lt_of_not_ge fun h =>
        df.not_ge (AT (Finset.subset_union_right.trans Sub) P (R.lower h zv.le))
      exact ⟨f d,X,(reach_le R).lt_of_ne (LT (Finset.subset_union_left.trans Sub) P),R,l',Top',W⟩
    have C : ReachCofinal v v := fun z zv => by
      obtain ⟨b,Z,V,R,_⟩ := Enrich 0 z zv
      exact ⟨b,Z,V,R⟩
    obtain ⟨q,qv,Same⟩ := eventual_same_horizon hreg (da.trans av) C Top
    refine ⟨C,fun m z zv => ?_⟩
    obtain ⟨b,Z,V,R,l',T,W⟩ := Enrich m (max q z) (max_lt qv zv)
    have Equal := le_antisymm ((Same _ ((le_max_left _ _).trans_lt Z) V R).2 T.1)
      (T.2 (reach_trans R Top.1))
    exact ⟨b,(le_max_right _ _).trans_lt Z,V,R,Equal ▸ T,Equal ▸ W⟩
  left
  exact exact_side_landing_unbounded_width hreg U da at' ak Top N Moves

#print axioms exact_side_landing_unbounded_width
#print axioms first_terminal_side_stop
end LogicUnity.CrossRepo.DotJointPinsAccumulationFirstSideStop
