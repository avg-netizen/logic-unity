import LogicUnity.CrossRepo.JointPinsClosureSiblingMark

/-!
# Choosing a lower bound after an earlier direct pin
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

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

/-- A strict input of the active parent, when one occurs before j.
Use p itself if that interval contains no such input. -/
structure Pivot (z d p j r : Ω) : Prop where
  low : p ≤ r
  high : r < j
  at_pin : r = p ∨ (AnyMotion z d p ∧ ReachParent p r ∧ ∃ k, DirectPin p r k ∧ r ⋖ k)
  last : ∀ v, p < v → v < j → AnyMotion z d p → ∀ k, DirectPin p v k → v ≤ r

theorem EarlierSiblings.pivot (N : EarlierSiblings (o) d j) (g : p < j) :
    ∃ r, Pivot (o) d p j r := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_cases T : ∃ v, p < v ∧ v < j ∧ AnyMotion (o) d p ∧ ∃ k, DirectPin p v k
  · obtain ⟨v,h,b,M,k,T⟩ := T
    have X := N _ g M
    obtain ⟨r,u,H,B,Y,Z⟩ := X.last _ _ _ h b T
    obtain ⟨l,L⟩ := exists_covBy_of_noMaxOrder r
    refine ⟨r,H.le,B,.inr ⟨M,X.parent Y H,_,Y.pull (reach_refl _) H L,L⟩,?_⟩
    exact fun _ a v _ _ Q => Z _ _ a v Q
  exact ⟨p,le_rfl,g,.inl rfl,fun _ a b M k P => (T ⟨_,a,b,M,k,P⟩).elim⟩

theorem Pivot.active (D : Pivot (o) d p j r) (M : ChainActive (o) d p) :
    ChainActive (o) d r := by
  rcases D.at_pin with rfl|⟨A,B,_,T,_⟩
  · exact M
  exact .inr (T.active hreg A B.lt)

theorem Pivot.lower (D : Pivot z' d p j r) (g : r < v) (b : v ≤ j) :
    Pivot z' d p v r :=
  ⟨D.low,g,D.at_pin,fun _ h l => D.last _ h (l.trans_le b)⟩

theorem Pivot.mark (D : Pivot (o) d p j r) (N : EarlierSiblings (o) d j)
    (e : E n x y) (s : i < n) (g : r ≤ x i) (R : Reach p (y i))
    (H : j ≤ y n) (Z : j < y n ∨ ¬Step j)
    (M : Marked (Response n x y E E) (y n) p p) :
    Marked (Response n x y E E) (y n) r r := by
  rcases D.at_pin with rfl|⟨Q,A,k,T,K⟩
  · exact M
  have b := le_of_not_gt (K.2 D.high)
  have l := b.eq_or_lt.elim (fun e => e.trans_lt (Z.resolve_right (fun r => r ⟨_,e ▸ K⟩)))
    (fun h => h.trans_le H)
  exact (N _ (A.lt.trans D.high) Q).mark hreg T A.lt K e s g R l M

theorem Pivot.no_cluster (D : Pivot (o) d p j r) (N : EarlierClear (o) d j)
    (R : Reach p j) (G : r < v) (K : v < j) (M : AnyMotion (o) d v)
    (Q : ReachCofinal v v) : r = p := by
  rcases D.at_pin with H|⟨X,A,_,T,_⟩
  · exact H
  exact (N _ (A.lt.trans D.high) X T A.lt
    (R.lower (A.lt.trans G).le K.le) G M Q).elim

/-- On the part strictly above the pivot a surviving exceptional
row of the parent must have its marked input at or above j. -/
theorem Pivot.no_escape (D : Pivot (o) d p j r)
    (L : d < p) (h : r < v) (b : v < j) (Y : SpineEscape (o) d p v k) : False := by
  have g := D.low.trans_lt h
  obtain ⟨A,T⟩ := Y.site.resolve_left g.ne'
  have M := (ChainActive.before hreg (.inr Y.active) A.reach L.le).resolve_left L.ne'
  exact h.not_ge (D.last _ g b M _ T)

#print axioms EarlierSiblings.pivot
#print axioms Pivot.mark
#print axioms Pivot.no_cluster
#print axioms Pivot.no_escape

end LogicUnity.CrossRepo.JointPinsClosure
