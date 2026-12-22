import LogicUnity.CrossRepo.JointPinsClosureTwinException

/-!
# Restoration through a cofinal ordinary predecessor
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

/-- A finite support permitting us to restore the prefix strictly
below b, while retaining all prescribed images from b up. -/
def PrefixShield (d b l a : Ω) (F G : Finset Ω) :=
  F ⊆ G ∧ (∀ z ∈ G, z ≤ l) ∧ (∀ z ∈ G, z ∈ F ∨ z < b) ∧
    ∀ ⦃s f⦄, PosCopy s d G f → f d = d → a ≤ f a → (∀ z ∈ G, f z ≤ l) →
    ∃ g, PosCopy s b F g ∧ ∀ z, b ≤ z → g z = f z

theorem GuardTail.shield (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (M : AnyMotion (o) d b) (R : Reach b l) (B : l ≤ t)
    (L : ∀ z ∈ F, z ≤ l) :
    ∃ a G, d < a ∧ a < b ∧ Reach a b ∧ RowGuard d a t δ ∧ PrefixShield d b l a F G := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let A := insert d (F.filter (· < b))
  have m := Finset.insert_nonempty d (F.filter (· < b))
  have h : A.max' m < b := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt D.low) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨p,g,v,T,Y⟩ := D.tail _ h
  have e := (A.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  have X := reach_trans T R
  obtain ⟨u,Z⟩ := exists_covBy_of_noMaxOrder p
  have s := (le_of_not_gt (Z.2 v)).lt_of_ne fun a => D.cofinal.no_step ⟨_,a ▸ Z⟩
  have P := pull_reach hreg M.choose_spec T e Z
  have D' := Y.restrict e.le X (B.trans_lt U.base.bound) B (.inr Z)
    (QuietObstruction.safe_succ hreg U ⟨_,P⟩ Z (s.le.trans D.bound))
  let G := {o,d,p,u} ∪ F
  have V (z) (i : z ∈ G) : z ∈ F ∨ z < b := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    apply or_iff_not_imp_left.mpr
    intro n
    rcases i.resolve_right n with rfl|rfl|rfl|rfl
    exacts [(botElem_le hreg _).trans_lt D.low,D.low,v,s]
  have W (z) (i : z ∈ G) : z ≤ l :=
    (V _ i).elim (L z) (fun g => g.le.trans (reach_le R))
  have I : F ⊆ G := Finset.subset_union_right
  refine ⟨p,G,e,v,T,Y,I,W,V,?_⟩
  intro a f Q H E' J
  have N := D'.reset hreg U B Q (by simp [G]) (by simp [G])
    (by simp [G]) (by simp [G]) E' (by rw [H]; exact (RowGuard.base U).lower B) W J
  have C' := N.restrict I
  refine ⟨restoreThrough u f,⟨C'.mono,?_,C'.bound,C'.keep⟩,
    fun _ r => if_neg (s.trans_le r).not_ge⟩
  intro z a q
  exact if_pos ((A.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨a,q⟩))).trans (g.le.trans Z.le))

variable (U : QuietObstruction q d t δ) (D : TwinGuard (botElem hreg) d b j k l t δ)
include hreg U D

theorem TwinGuard.support (G : ∀ z ∈ F, z ≤ l) :
    ∃ a H, d < a ∧ a < b ∧ Reach a b ∧ RowGuard d a t δ ∧ PrefixShield d b l a F H :=
  D.tail.shield hreg U D.moves (reach_trans D.pin.reach D.reach) D.bound G

#print axioms GuardTail.shield
#print axioms TwinGuard.support

end LogicUnity.CrossRepo.JointPinsClosure
