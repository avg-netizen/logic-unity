import LogicUnity.CrossRepo.JointPinsClosureFiniteEndRestore

/-!
# A finite support guarding both starts

If the old start is fixed then the last moving input cannot rise.
If the old start moves as far as the new start then it must cross
the whole finite interval.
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


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

theorem FiniteEndBand.guard (D : FiniteEndBand hreg q d a p c t δ b r) :
    ∃ W : Finset Ω, (∀ z ∈ W, z ≤ r) ∧
      ∀ F, W ⊆ F → ∀ u f, PosCopy u d F f → f b ≤ c →
        (f d = d → f a ≤ a) ∧ (a ≤ f d → r < f d) := by
  classical
  obtain ⟨m,U⟩ := D.layer
  have J := finite_interval U
  let W := insert (o) (insert d (insert r J.toFinset))
  have l := D.layer.le.trans D.step.le
  refine ⟨W,?_,?_⟩
  · intro z j
    simp only [W,Finset.mem_insert] at j
    rcases j with rfl|rfl|rfl|j
    exacts [botElem_le hreg _,D.first.1.le.trans l,le_rfl,
      (J.mem_toFinset.mp j).2.trans D.step.le]
  intro F I u f H fb
  have O : o ∈ F := I (by simp [W])
  have X : d ∈ F := I (by simp [W])
  have R : r ∈ F := I (by simp [W])
  have Y (z) (g : a ≤ z) (h : z ≤ b) : z ∈ F :=
    I (by simp only [W,Finset.mem_insert]; exact .inr (.inr (.inr (J.mem_toFinset.mpr ⟨g,h⟩))))
  have A := Y a le_rfl D.layer.le
  have B := Y b D.layer.le le_rfl
  have L := H.mono _ X _ A D.first.1
  have M := D.motion.map H O X B R
  rw [H.fix _ O D.first.lo] at M
  have Z (N : AnyMotion (o) d (f b)) :=
    backwards_steps U H.mono Y (D.last _ N fb)
  constructor
  · intro g
    rw [g] at M
    exact Z ⟨_,M⟩
  intro g
  have h := g.lt_of_ne (by
    intro z
    rw [←z] at M
    exact (z.trans_lt L).not_ge (Z (moves_chain hreg ⟨_,D.first⟩ ⟨_,M⟩)))
  have T := (D.stuck.limit.reach hreg D.stuck.lt.le).2.lower
    D.first.1.le D.band.first.bound.le
  have Q : Reach (f d) (f a) := H.keep _ _ _ T (fun _ _ => ⟨X,A⟩)
  exact lt_of_not_ge fun k => ((D.layer_top hreg).lower h.le k).no_reach h L Q

theorem FiniteEndBand.test (D : FiniteEndBand hreg q d a p c t δ b r) : BandTest d a c := by
  classical
  obtain ⟨A,L,H⟩ := D.band.level
  obtain ⟨W,N,J⟩ := D.guard hreg
  let B := insert d (insert b (insert r (insert c (W ∪ A))))
  have O : b ≤ c := D.step.le.trans D.below.le
  have T : ∀ z ∈ B, z ≤ c := by
    intro z j
    simp only [B,Finset.mem_insert,Finset.mem_union] at j
    rcases j with rfl|rfl|rfl|rfl|j|j
    exacts [D.motion.1.le.trans O,O,D.below.le,le_rfl,(N _ j).trans D.below.le,L _ j]
  refine ⟨B,T,?_⟩
  intro F Z u f P fd
  have Q := P.restrict Z
  have S' : A ⊆ B := fun _ m => by simp [B,m]
  rcases fd with h|h
  · refine H _ S' _ _ _ Q ?_
    intro z m l
    rcases l.eq_or_lt with rfl|l
    exacts [h,Q.fix _ m l]
  by_contra! k
  have C' : c ∈ B := by simp [B]
  have V (z) (m : z ∈ B) : f z ≤ c := (T _ m).eq_or_lt.elim
    (fun z => ((congrArg f z).trans_lt k).le)
    (fun z => ((Q.mono _ m _ C' z).trans k).le)
  have g := (J _ (fun _ m => by simp [B,m]) _ _ Q (V b (by simp [B]))).2 h
  have G := D.restore hreg Q (by simp [B]) (by simp [B]) g.le T V
  have K := H _ S' _ _ _ G
    (fun _ _ h => if_pos (h.trans (D.motion.1.le.trans D.step.le)))
  exact K.not_gt ((show restoreThrough r f c = f c from if_neg D.below.not_ge).trans_lt k)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.test
