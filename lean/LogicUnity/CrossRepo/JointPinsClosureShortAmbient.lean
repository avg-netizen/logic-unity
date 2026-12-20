import LogicUnity.CrossRepo.JointPinsClosureOpenCases
import LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart

/-!
# The first two points above a minimal mixed maximum

A high movement already occurs at the immediate successor of t,
with t fixed on responses. Restricting the ambient order bound
to the next point therefore preserves a mixed witness.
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


variable {δ r : Ω} {i : ℕ}

theorem Region.restrict_bound (T : Region q t δ) (h : t < r) (k : r ≤ δ) :
    Region q t r := by
  obtain ⟨A,L,G⟩ := T.out
  exact ⟨T.lt,h,T.top,
    fun _ _ _ e v => T.proper _ _ _ e (v.trans_le k),
    fun _ _ _ e v => T.fixed _ _ _ e (v.trans_le k),
    A,L,fun _ _ _ e v => G _ _ _ e (v.trans_le k)⟩

include hreg in
theorem MinimalMixed.successor_motion (K : MinimalMixed t δ) (T : Region q t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (j : i < n)
    (g : q < x i) (l : x i < y i) (u : y i ≤ t) (w : t ⋖ b) :
    y i < t ∧ Motion q b (x i) (y i) ∧
      ExactImage 2 (triple q (x i) b) (triple q (y i) b) t t := by
  have s := (K.local_lower hreg T e h v j g l u).1
  have R : ExactImage 2 (triple q (x i) b) (triple q (y i) b) t t := by
    intro F low
    obtain ⟨f,H,fq,fy,ft,G⟩ := K.local_copy hreg T e h v j g l u F
      (fun _ m => w.le_of_lt (low _ m))
    refine ⟨f,⟨H.mono,H.fix,?_,?_,H.keep⟩,ft⟩
    · intro k r m
      interval_cases k
      exacts [fq,fy,(lt_irrefl b (low _ m)).elim]
    intro z m
    rcases (w.le_of_lt (low _ m)).eq_or_lt with rfl|k
    · exact ft.trans_lt w.lt
    exact (G _ m k).trans w.lt
  exact ⟨s,⟨l,unfold_E.mpr ⟨trip_shape g l.le (s.trans w.lt),
    fun F L => (R F L).imp fun _ H => H.1⟩⟩,R⟩

include hreg in
theorem MinimalMixed.short (K : MinimalMixed t δ) (T : Mixed q t δ)
    (w : t ⋖ b) (z : b ⋖ r) : r ≤ δ ∧ Mixed q t r := by
  obtain ⟨n,x,y,i,e,h,v,j,g,l,u⟩ := T.witness
  have H := (le_of_not_gt (w.2 h)).trans_lt ((e.shape.le _ le_rfl).trans_lt v)
  have B := le_of_not_gt (z.2 H)
  obtain ⟨s,M,_⟩ := K.successor_motion hreg T.1 e h v j g l u w
  exact ⟨B,T.1.restrict_bound (w.lt.trans z.lt) B,
    fun V => l.ne (V _ _ _ M.2 w.lt z.lt 1 (by decide) g (l.trans s).le)⟩

include hreg in
theorem Mixed.minimal_obstruction (T : Mixed q t δ) :
    ∃ b d s, s ≤ t ∧ RestartObstruction b d s δ := by
  obtain ⟨s,⟨b,H⟩,N⟩ := (@wellFounded_lt Ω _ _).has_min
    {s | ∃ b, Mixed b s δ} ⟨t,q,T⟩
  have K : MinimalMixed s δ := fun _ h _ W => N _ ⟨_,W⟩ h
  obtain ⟨n,x,y,i,e,h,v,j,g,l,u⟩ := H.witness
  obtain ⟨d,U,_⟩ := K.obstruction hreg H.1 e h v j g l u
  exact ⟨b,d,s,le_of_not_gt (N _ ⟨q,T⟩),U⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.successor_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.short
