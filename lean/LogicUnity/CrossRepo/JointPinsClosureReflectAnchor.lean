import LogicUnity.CrossRepo.JointPinsClosureFirstMarked

/-!
# Reflection of motions with the new start fixed

An anchored motion below a later descent cannot have its output
below an earlier descent when the prior passages have no such
internal motions. Above their thresholds the restart itself forces
the same conclusion.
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


variable {u w z' : Ω}

def MotionFree (a r : Ω) :=
  ∀ u x y, Motion a u x y → u ≤ r → False

theorem FiniteLayer.free (A : FiniteLayer a r) : MotionFree a r := by
  intro u x y M v
  exact M.1.ne (marked_finite M.2 (anchor_mark M.2 (i := 0) (by decide) rfl rfl)
    (i := 1) (by decide) (A.lower M.lo.le ((M.1.trans M.hi).le.trans v)))

theorem LayerEnd.free (L : LayerEnd a b) (w : b ⋖ r) :
    MotionFree a r := by
  intro u x y M v
  have h := M.1.trans_le (w.le_of_lt (M.hi.trans_le v))
  exact M.1.ne (marked_finite M.2 (anchor_mark M.2 (i := 0) (by decide) rfl rfl)
    (i := 1) (by decide) ((L.all _ h).resolve_left M.lo.not_gt))

theorem FixThrough.relative_motion (T : FixThrough a n x y)
    (e : E n x y) (j : i < n) (g : a < x i) (l : x i < y i) :
    Motion a (y n) (x i) (y i) := by
  refine ⟨l,unfold_E.mpr ⟨trip_shape g l.le (e.shape.right _ _ j le_rfl),?_⟩⟩
  intro F low
  obtain ⟨f,H,V⟩ := T F low
  refine ⟨f,H.mono,fun _ s k => V _ s k.le,?_,
    fun _ s => (H.bound _ s).trans_le (e.shape.le _ le_rfl),H.keep⟩
  intro s k v
  interval_cases s
  exacts [V _ v le_rfl,H.pin _ j.le v,(lt_irrefl _ (low _ v)).elim]

theorem ProperBand.reflect_anchor (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages MotionFree q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (V : AnyMotion (o) d b) (l : b < r) (D : Motion a u w z')
    (s : w ≤ b) (h : z' < r) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u',W⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨y',Y⟩ := exists_covBy_of_noMaxOrder z'
  have v := le_of_not_gt (W.2 l)
  have v' := le_of_not_gt (Y.2 h)
  let F : Finset Ω := {a,b,u',w,z',y',r}
  have g := D.lo.trans (D.1.trans h)
  obtain ⟨_,N'⟩ := N
  obtain ⟨A,R,f,J,_,T,z,h',_,L,H,_,fr,S'⟩ := B.reflect hreg U K M N' g k F (by
    intro s m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [g.le,l.le,v,(D.1.trans h).le,h.le,v',le_rfl])
  have X : a ∈ F := by simp [F]
  have B' : b ∈ F := by simp [F]
  have Z : u' ∈ F := by simp [F]
  have I : w ∈ F := by simp [F]
  have P : z' ∈ F := by simp [F]
  have Q : y' ∈ F := by simp [F]
  obtain ⟨_,V⟩ := V
  have W' := S' _ _ (V.trim W) v B' Z
  have C' := J.restart.start
  have fb := (H.mono _ B' _ Z W.lt).le.trans W'
  have fw := (s.eq_or_lt.elim (fun g => (congrArg f g).le)
    (fun g => (H.mono _ I _ B' g).le)).trans fb
  have E := h'.eq_or_lt.resolve_right fun g => z.not_ge
    (C'.blocks (L.param g) ((H.mono _ X _ I D.lo).le.trans fw))
  have D' := (D.trim Y).map H X I P Q
  rw [←E] at D'
  rcases le_or_gt (f y') R with y|y
  · exact T _ _ _ D' y
  have L' : f y' ≤ d := v'.eq_or_lt.elim (fun g => ((congrArg f g).trans fr).le)
    (fun g => ((H.mono _ Q _ (by simp [F]) g).trans_eq fr).le)
  exact D'.1.ne (J.restart.quiet _ _ _ D'.2 y
    (L'.trans_lt (U.lt.trans U.base.bound)) 1 (by decide) D'.lo fw)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.reflect_anchor
