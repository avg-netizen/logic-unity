import LogicUnity.CrossRepo.JointPinsClosureSpinePin

/-!
# The outer anchor need not reach the moving accumulation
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

structure SpineTests (d p j c : Ω) : Prop where
  base : d ≤ p
  smaller : p < j
  room : ∀ w, Reach j w → w < c
  earlier : ∀ b, p < b → b < j → Reach b j → AnchoredBefore d p b c

theorem SpineTests.low (D : SpineTests d p j c)
    (R : Reach j w) : w < c := D.room _ R

theorem GuardTail.near (U : QuietObstruction q d t δ) (D : GuardTail d j t δ)
    (M : AnyMotion (o) d j) (g : p < j)
    (V : IsGreatest {v | Reach j v} l) :
    ∃ b, p < b ∧ b < j ∧ Reach b j ∧ RowGuard d b t δ ∧
      IsGreatest {v | Reach b v} l ∧ AnchorTest d b l l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,v,H,B⟩ := D.cofinal.shared U D.low D.bound
  have E := (H.top.2 (reach_trans H.to_limit V.1)).antisymm (V.2 (H.closed hreg D.cofinal))
  subst v
  obtain ⟨b,G,h,R,Y⟩ := D.tail _ (max_lt H.below g)
  have A := (le_max_left _ _).trans G.le
  have u := H.above.trans_le A
  have R' : IsGreatest {v | Reach b v} l :=
    ⟨H.common _ u h R,fun _ Q => H.sub A h.le Q⟩
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder b
  have W := le_of_not_gt (K.2 h)
  have L := H.top.2 H.to_limit
  have T := Y.restrict u.le (show Reach b l from R'.1) (B.trans_lt U.base.bound) B (.inr K)
    (QuietObstruction.safe_succ hreg U ⟨_,pull_reach hreg M.choose_spec R u K⟩ K
      (W.trans D.bound))
  exact ⟨_,(le_max_right _ _).trans_lt G,h,R,Y,R',
    (T.last_test hreg U B (W.trans L) R').anchor K.le⟩

theorem SpineTests.last (U : QuietObstruction q d t δ) (D : GuardTail d j t δ)
    (T : SpineTests d p j c) (M : AnyMotion (o) d j)
    (V : IsGreatest {v | Reach j v} l) : AnchoredBefore d p l c := by
  obtain ⟨b,g,h,R,_,_,A⟩ := D.near hreg U M T.smaller V
  exact (T.earlier _ g h R).trans A g.le (T.low V.1)

theorem GuardTail.taller (U : QuietObstruction q d t δ) (D : GuardTail d j t δ)
    (M : AnyMotion (o) d j) (T : DirectPin j w k) (h : j < w)
    (V : IsGreatest {v | Reach j v} l) : w < l := by
  classical
  rcases (V.2 T.reach).eq_or_lt with rfl|z
  · obtain ⟨b,g,r,_,_,_,A,L,Y⟩ := D.near hreg U M D.low V
    let G := {d,b,w} ∪ A
    have W := E.shape T |>.right 0 1 (by decide) le_rfl
    obtain ⟨f,P⟩ := E.respond T G (by
      intro v m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl)|m
      exacts [D.low.trans (h.trans W),r.trans (h.trans W),W,(L _ m).trans_lt W])
    have Q : PosCopy k d G f :=
      ⟨P.mono,fun _ m a => P.fix _ m (a.trans D.low),P.bound,P.keep⟩
    have X : f w = j := P.pin 0 (by decide) (show w ∈ G by simp [G])
    have Z := Y (fun _ m => by simp [G,m]) Q
      ((P.fix _ (by simp [G]) D.low).le.trans g.le) (P.fix _ (by simp [G]) r).ge
    exact (h.not_ge (Z.trans X.le)).elim
  exact z

#print axioms GuardTail.near
#print axioms SpineTests.last
#print axioms GuardTail.taller

end LogicUnity.CrossRepo.JointPinsClosure
