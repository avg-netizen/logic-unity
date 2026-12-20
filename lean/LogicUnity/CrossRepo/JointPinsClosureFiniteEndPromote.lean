import LogicUnity.CrossRepo.JointPinsClosureFiniteEndGuard

/-!
# Promoting a fixed old start through all lower cuts

A pin above the finite interval controls its last descent. A pin
within the interval gives a direct bound by counting finite steps
backwards.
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

theorem FiniteEndBand.promote (D : FiniteEndBand hreg q d a p c t δ b r)
    (e : E n x y) (v : y n < δ) (k : r < y n) (j : i < n)
    (g : a ≤ x i) (l : y i ≤ c) (T : FixThrough d n x y) : FixThrough a n x y := by
  classical
  have B := D.band
  have U := D.stuck
  intro F low
  let G := insert d (F.filter (· < a))
  have m : G.Nonempty := Finset.insert_nonempty _ _
  have h : G.max' m < a := (Finset.mem_insert.mp (G.max'_mem m)).elim
    (fun e => e.trans_lt D.first.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨b',g',w,C'⟩ := B.first.below _ h
  have x' := w.trans (g.trans_lt (e.shape.left _ _ j le_rfl))
  have M := JointPinsClosureStuckLimit.ProperCut.promote_quiet hreg C' U.toQuietBoundary
    (JointPinsClosureStuckLimit.ProperCut.restore_quiet hreg C' U
      ((e.shape.le _ le_rfl).trans v.le)) e v x' T
  have Q := D.mark hreg e k v j (D.first.1.le.trans (g.trans (e.shape.le _ j.le))) l
  obtain ⟨A,L,J⟩ := B.new_mark hreg U e j g l Q
  obtain ⟨R,P,I⟩ := D.guard hreg
  obtain ⟨m',Z'⟩ := D.layer
  have H' := finite_interval Z'
  let W := insert d (insert b (insert (y i) (F ∪ (A ∪ (R ∪ H'.toFinset)))))
  have Z : F ⊆ W := fun _ j => by simp [W,j]
  have Z0 (z) (u : a ≤ z) (s : z ≤ b) : z ∈ W := by
    have l := H'.mem_toFinset.mpr (show z ∈ Set.Icc a b from ⟨u,s⟩)
    simp [W,l]
  have D0 : d ∈ W := by simp [W]
  have B0 : b ∈ W := by simp [W]
  have Y : y i ∈ W := by simp [W]
  obtain ⟨f,H,N⟩ := M W (by
    intro z m
    simp only [W,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|m|m|m|m
    exacts [D.motion.1.trans (D.step.lt.trans k),D.step.lt.trans k,
      e.shape.right _ _ j le_rfl,low _ m,L _ m,(P _ m).trans_lt k,
      (H'.mem_toFinset.mp m).2.trans_lt (D.step.lt.trans k)])
  have V : PosCopy (x n) d W f :=
    ⟨H.mono,fun _ i t => N _ i (t.le.trans C'.low.le),H.bound,H.keep⟩
  have s := J _ _ H (fun _ i => by simp [W,i])
  have X : f a ≤ a := by
    rcases lt_or_ge (y i) b with z|z
    · have t := (e.shape.le _ j.le).trans z.le
      obtain ⟨u,Z⟩ := D.layer.lower g t
      have W' (x') (A : a ≤ x') (B : x' ≤ x i) := Z0 _ A (B.trans t)
      refine backwards_steps Z H.mono W' ?_
      rcases (e.shape.le _ j.le).eq_or_lt with v|v
      · exact ((congrArg f v).trans (H.pin _ j.le Y)).le
      exact ((H.mono _ (W' _ g le_rfl) _ Y v).trans_eq (H.pin _ j.le Y)).le
    have T' : f b ≤ f (y i) := z.eq_or_lt.elim (fun w => (congrArg f w).le)
      (fun w => (H.mono _ B0 _ Y w).le)
    exact (I _ (fun _ m => by simp [W,m]) _ _ V
      ((T'.trans_eq (H.pin _ j.le Y)).trans ((e.shape.le _ j.le).trans l))).1
        (N _ D0 C'.low.le)
  have V' := V.restrict Z
  refine ⟨f,⟨V'.mono,fun _ i => H.fix _ (Z i),fun _ k i => H.pin _ k (Z i),
    V'.bound,V'.keep⟩,?_⟩
  intro z i u
  rcases u.eq_or_lt with rfl|u
  · exact le_antisymm X s
  exact N _ (Z i) ((G.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i,u⟩))).trans g'.le)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.promote
