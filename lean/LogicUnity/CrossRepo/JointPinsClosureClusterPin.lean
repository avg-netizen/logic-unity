import LogicUnity.CrossRepo.JointPinsClosureClusterMark

/-!
# An anchored motion at the first moving limit yields a single direct pin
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
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
include U D hreg

/-- One proper pin, fixing every test point strictly below its output. -/
def DirectPin (j w k : Ω) :=
  E 1 (cons j (fun _ => k)) (cons w (fun _ => k))

theorem GuardLimit.pin_copy (M : AnyMotion (o) d j)
    (H : Motion d k j w) (K : w ⋖ k) (V : w ≤ t) (R : Reach j w)
    (L : ∀ z ∈ F, z < k) :
    ∃ f, PosCopy k j F f ∧ f w = j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let A := insert d (F.filter (· < j))
  have m := Finset.insert_nonempty d (F.filter (· < j))
  have l : A.max' m < j := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt D.low) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨p,g,b,T⟩ := D.cofinal _ l
  have h := (A.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  have Y := D.rows _ h.le b T _ R
  have X := reach_trans T R
  obtain ⟨u,Z⟩ := exists_covBy_of_noMaxOrder p
  have s := le_of_not_gt (Z.2 b)
  have P := pull_reach hreg M.choose_spec T h Z
  have D' := Y.restrict h.le X (V.trans_lt U.base.bound) le_rfl (.inr Z)
    (QuietObstruction.safe_succ hreg U ⟨_,P⟩ Z (s.trans D.bound))
  have W := U.room V K
  have B := QuietObstruction.anchored hreg U le_rfl H W V
  obtain ⟨E,a,I⟩ := (Y H.2 W (i:=1) (by decide) (reach_le X) le_rfl X B).1
  let G := {o,d,p,u,w} ∪ F
  have c (z) (q : z ∈ G) : z ≤ w := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at q
    rcases q with (rfl|rfl|rfl|rfl|rfl)|q
    exacts [botElem_le hreg _,(D.low.trans H.1).le,reach_le X,s.trans H.1.le,le_rfl,
      K.le_of_lt (L _ q)]
  obtain ⟨f,Q⟩ := H.2.respond (G ∪ E) (fun z q =>
    (Finset.mem_union.mp q).elim (fun r => (c _ r).trans_lt K.lt) (a _))
  have W' : w ∈ G := by simp [G]
  have C' : G ⊆ G ∪ E := Finset.subset_union_left
  have fW : f w = j := Q.pin 1 (by decide) (C' W')
  have fD : f d = d := Q.pin 0 (by decide) (C' (show d ∈ G by simp [G]))
  have U' : PosCopy k d (G ∪ E) f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  have fP := I _ _ Q Finset.subset_union_right
  have fV (z) (a : z ∈ G) : f z ≤ w :=
    K.le_of_lt (Q.bound _ (C' a))
  have N := D'.reset hreg U V (U'.restrict C') (by simp [G]) (by simp [G])
    (by simp [G]) (by simp [G]) fP (by rw [fD]; exact (RowGuard.base U).lower V) c fV
  have N' := N.restrict (show F ⊆ G from fun _ m => by simp [G,m])
  refine ⟨_,⟨N'.mono,?_,N'.bound,N'.keep⟩,
    (show restoreThrough u f w = f w from if_neg (s.trans_lt H.1).not_ge).trans fW⟩
  intro z a r
  exact if_pos ((A.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨a,r⟩))).trans (g.le.trans Z.le))

theorem GuardLimit.pin (M : AnyMotion (o) d j)
    (H : Motion d k j w) (K : w ⋖ k) (V : w ≤ t) (R : Reach j w) : DirectPin j w k := by
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact H.1.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [H.1.le,le_rfl]
  intro F L
  obtain ⟨f,P,Z⟩ := D.pin_copy hreg U M H K V R L
  refine ⟨f,P.mono,P.fix,?_,P.bound,P.keep⟩
  intro i p a
  interval_cases i
  exacts [Z,(lt_irrefl k (L _ a)).elim]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.pin_copy
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.pin
