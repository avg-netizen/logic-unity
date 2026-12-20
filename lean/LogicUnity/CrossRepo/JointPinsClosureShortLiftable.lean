import LogicUnity.CrossRepo.JointPinsClosureShortFixed

/-!
# One-step lifting from any threshold without an overrun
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


variable {P : Ω → Ω → Prop} {u w : Ω}

theorem ProperBand.short_promote (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (V : ShortMotions a w) (X : u ≤ c) (l : r < u)
    (wu : w ≤ u) (width : ∀ z < u, z ≤ w)
    (e : E n x y) (Y : y n = u) (j : i < n) (g : a ≤ x i)
    (W : Marked (Response n x y E E) (y n) d d) :
    FixThrough a n x y := by
  have H := X.trans_lt (B.high.trans_lt U.base.bound)
  have v := Y.trans_lt H
  have k := ((e.shape.right _ _ j le_rfl).trans_eq Y).le.trans X
  have h := (e.shape.le _ j.le).trans k
  have t' := l.trans_eq Y.symm
  have T : FixThrough d n x y := by
    rcases lt_or_ge (x i) b with z|z
    · exact (B.finite_touch hreg U e v j g h ((L.all _ z).resolve_left g.not_gt) W).2
    exact B.short_fixed hreg U K M L N V ((wu.trans X).trans B.high)
      (fun _ i => i.le.trans (wu.trans X))
      (fun _ i => width _ (i.trans_le ((e.shape.le _ le_rfl).trans_eq Y))) e v t' j z h W
  exact B.post_promote_aux hreg U K M N L.lt e v t' j g (.inr (Y.le.trans X)) k T

theorem ProperBand.short_liftable (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (V : ShortMotions a w) (X : u ≤ c) (l : r < u)
    (D' : NoOver a w) (w' : w ⋖ u) (T : PrefixLevel a w) (Z : ¬AnyMotion (o) d w) :
    LiftableRoof a u := by
  have z := L.lt.trans (N.hi.trans l)
  have h := X.trans B.high
  have k := h.trans_lt U.base.bound
  refine ⟨z,?_,fun _ g l R => w'.lt.not_ge (T.blocks (R.param g) (w'.le_of_lt l))⟩
  intro n x y e Y i j g
  have v := Y.trans_lt k
  have D (i) (s : i < n) := (e.shape.right _ _ s le_rfl).trans_eq Y
  have F (i) (s : i < n) (g : d ≤ y i) :=
    U.limit.floor e v s g ((D _ s).le.trans h)
  have G := M.1.le.trans g
  have A := row_system hreg e j M.lo ((U.limit.reach hreg U.lt.le).2.lower
    (F _ j G) ((e.shape.le _ j.le).trans ((D _ j).le.trans h)))
  have W := (A.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right (by
    rintro ⟨s,N⟩
    have R := le_antisymm (w'.le_of_lt (D _ j)) (s.le_of_lt (w'.lt.trans_eq Y.symm))
    exact Z ⟨_,R ▸ N⟩)
  have J (i) (s : i < n) (g : d ≤ y i) : x i = y i := by
    rcases lt_or_ge (x i) a with l|l
    · exact (B.first.hold hreg e (z.le.trans_eq Y.symm) v s (F _ s g) l W).1
    have H := B.short_promote hreg U K M L N V X ‹r < u› w'.le
      (fun _ => w'.le_of_lt) e Y s l W
    rcases l.eq_or_lt with x'|x'
    · exact (B.finite_touch hreg U e v s l
        ((e.shape.le _ s.le).trans ((D _ s).le.trans X))
        (x' ▸ (FiniteLayer.base a)) W).1
    exact (e.shape.le _ s.le).eq_or_lt.resolve_right fun m =>
      D' _ _ _ (H.relative_motion e s x' m)
        ((e.shape.le _ s.le).trans (w'.le_of_lt (D _ s))) (w'.lt.trans_eq Y.symm)
  intro s m
  rcases m.eq_or_lt with rfl|m
  · refine (e.shape.le _ le_rfl).eq_or_lt.resolve_right ?_
    intro H
    have x' := g.trans_eq (J _ j G).symm
    have I := B.short_promote hreg U K M L N V X l w'.le (fun _ => w'.le_of_lt) e Y j x' W
    exact (w'.lt.trans_eq Y.symm).not_ge
      (T.blocks (I.age e (x'.trans_lt (e.shape.left _ _ j le_rfl)))
        (w'.le_of_lt (H.trans_eq Y)))
  rcases lt_or_ge (y s) d with b'|b'
  · have j' : s < i := by
      by_contra! u
      rcases u.eq_or_lt with rfl|u
      exacts [b'.not_ge G,b'.not_ge (G.trans (e.shape.right _ _ u m.le).le)]
    exact U.limit.prior e v j G ((D _ j).le.trans h) j' b'
  exact J _ m b'


end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.short_promote
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.short_liftable
