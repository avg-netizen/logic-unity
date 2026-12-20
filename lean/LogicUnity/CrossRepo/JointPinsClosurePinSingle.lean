import LogicUnity.CrossRepo.JointPinsClosurePinExact

/-!
# Two distinct pins would give an earlier pin reaching a later limit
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

/-- Strict direct pins at this start have at most one input. -/
def SinglePin (p : Ω) :=
  ∀ ⦃w k v l⦄, DirectPin p w k → p < w → DirectPin p v l → p < v → w = v

/-- Everything reached strictly past a pinned input is a successor. -/
def ShortPin (p : Ω) :=
  ∀ ⦃w k v⦄, DirectPin p w k → p < w → Reach p v → w < v → Step v

def EarlierShort (z d j : Ω) := ∀ p < j, AnyMotion z d p → ShortPin p

def EarlierSingle (z d j : Ω) := ∀ p < j, AnyMotion z d p → SinglePin p

include hreg

theorem EndPin.short_pin (E' : EndPin p) : ShortPin p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro w k v T h R g
  obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder w
  have B := (E' (T.pull (reach_refl _) h A) h R).antisymm (le_of_not_gt (A.2 g))
  exact ⟨_,B.symm ▸ A⟩

theorem SinglePin.parent (D : SinglePin p) (T : DirectPin p v k) (g : p < v) :
    ReachParent p v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ⟨g,T.reach,?_⟩
  intro w s b R
  obtain ⟨l,L⟩ := exists_covBy_of_noMaxOrder w
  exact b.ne (D (T.pull R s L) s T g)

theorem EarlierShort.order (N : EarlierShort (o) d p) (M : AnyMotion (o) d p)
    (T : DirectPin p w k) (g : p < w) (Y : DirectPin p v l) (h : p < v) :
    v ≤ w := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  apply le_of_not_gt
  intro b
  obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder w
  have L : v < l := Y.shape.right 0 1 (by decide) le_rfl
  have B := M.choose_spec.1
  let F : Finset Ω := {d,p,w,a,v}
  obtain ⟨f,P⟩ := Y.respond F (by
    intro x i
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl|rfl|rfl
    exacts [B.trans (h.trans L),h.trans L,b.trans L,(le_of_not_gt (A.2 b)).trans_lt L,L])
  have D : d ∈ F := by simp [F]
  have J : p ∈ F := by simp [F]
  have W : w ∈ F := by simp [F]
  have V : v ∈ F := by simp [F]
  have E : f v = p := P.pin 0 (by decide) V
  have R : Reach (f p) (f v) := P.keep _ _ _ Y.reach (fun _ _ => ⟨J,V⟩)
  rw [E] at R
  have X := (P.fix _ D B).symm.trans_lt (P.mono _ D _ J B)
  have H := (ChainActive.before hreg (Or.inr M) R X.le).resolve_left X.ne'
  have Z := N _ ((P.mono _ J _ V h).trans_eq E) H
  have Q : PosCopy l p F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have T' := (T.pull (reach_refl _) g A).map Q J W (by simp [F])
  exact (Y.cofinal h).no_step (Z T' (P.mono _ J _ W g) R ((P.mono _ W _ V b).trans_eq E))

theorem EarlierShort.single (N : EarlierShort (o) d p) (M : AnyMotion (o) d p) :
    SinglePin p :=
  fun {_ _ _ _} T g Y h => (N.order hreg M Y h T g).antisymm (N.order hreg M T g Y h)

theorem EarlierShort.singles (N : EarlierShort (o) d j) : EarlierSingle (o) d j :=
  fun _ b M => EarlierShort.single hreg (fun _ h => N _ (h.trans b)) M

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SinglePin.parent
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierShort.single
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierShort.singles
