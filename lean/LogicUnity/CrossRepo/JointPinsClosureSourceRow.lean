import LogicUnity.CrossRepo.JointPinsClosureSourcePivot

/-!
# Ordinary rows mark each origin of an incoming pin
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

structure SourceMark (d p : Ω) (n : ℕ) (x y : ℕ → Ω) : Prop where
  here : Marked (Response n x y E E) (y n) p p
  prior : ∀ b, PinnedFrom d b p → Marked (Response n x y E E) (y n) b b

structure SourceEscape (z d p : Ω) (n : ℕ) (x y : ℕ → Ω) (i : ℕ) : Prop where
  step : y i ⋖ y n
  active : AnyMotion z d (y i)
  unmarked : ∃ a, a ≤ p ∧ PinnedFrom d a (y i) ∧ ¬Marked (Response n x y E E) (y n) a a

theorem SourceEscape.input (X : SourceEscape z' d p n x y i) : PastInput d p (y i) := by
  obtain ⟨a,h,T,_⟩ := X.unmarked
  exact ⟨_,h,T⟩

def SourceRow (z d p t δ : Ω) :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → y n < δ → i < n →
    p ≤ y i → y i ≤ t → Reach p (y i) → Marked (Response n x y E E) (y n) d d →
      (SourceMark d p n x y ∧ ∀ m ≤ n, x m ≤ p → x m = y m) ∨
      SourceEscape z d p n x y i

theorem SourceRow.base (U : QuietObstruction q d t δ) : SourceRow z' d d t δ := by
  intro n x y i e V s g v R M
  exact .inl ⟨⟨M,fun _ P => (P.lt.not_ge P.low.le).elim⟩,
    (RowGuard.base U e V s g v R M).2⟩

theorem SourceRow.ordinary (D : SourceRow (o) d p t δ)
    (N : ¬AnyMotion (o) d p) (g : d < p) : RowGuard d p t δ := by
  intro n x y i e V s b v R M
  rcases D e V s b v R M with ⟨P,Q⟩|X
  · exact ⟨P.here,Q⟩
  exact (N ((ChainActive.before hreg (.inr X.active) R g.le).resolve_left g.ne')).elim

theorem SourceRow.plain (D : SourceRow (o) d p t δ)
    (N : ¬IncomingPin d p) (L : ¬ReachCofinal p p) : RowGuard d p t δ := by
  intro n x y i e V s b v R M
  rcases D e V s b v R M with ⟨P,Q⟩|X
  · exact ⟨P.here,Q⟩
  obtain ⟨a,g,T⟩ := X.input
  rcases g.eq_or_lt with rfl|h
  · exact (L T.cofinal).elim
  exact (N ⟨_,T.trim hreg h R⟩).elim

theorem SourcePivot.band (D : SourcePivot d p j r) (Yp : SourceRow (o) d p t δ)
    (A : ReachParent p j) (B : j ≤ t) : PivotBand d p j r δ := by
  refine ⟨D.low,D.high,?_⟩
  intro L n x y i e V s h k M X
  have l := D.low.trans_lt h
  have R := A.reach.lower l.le k.le
  exact ((Yp e V s l.le (k.le.trans B) R M).resolve_right
    (fun Z => h.not_ge (D.last _ l k Z.input))).2 _ s.le X

theorem GuardTail.source_row (D : GuardTail d j t δ)
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d j)
    (G : ClearLimits (o) d j) : SourceRow (o) d j t δ := by
  have X := G.spine_stop hreg U D.bound M D.cofinal
  intro n x y i e V s g v R A
  by_cases B : Marked (Response n x y E E) (y n) j j
  · refine Or.inl ⟨⟨B,?_⟩,?_⟩
    · intro b P
      exact (D.no_cross hreg U P.pin.choose_spec P.low P.lt (reach_refl _)).elim
    intro m r h
    rcases h.eq_or_lt with t|t
    · exact marked_finite e B r (t.symm ▸ FiniteLayer.base _)
    exact D.before e V s g v R A r t
  obtain ⟨K,H⟩ := (D.dichotomy hreg U X e V s g v R A).resolve_left B
  have T := D.pin hreg U M H K v R
  exact Or.inr ⟨K,T.active hreg M H.1,_,le_rfl,⟨D.low,H.1,_,T⟩,B⟩

include hreg in
theorem SourceMark.extend (P : SourceMark d p n x y) (A : ReachParent p j)
    (T : Marked (Response n x y E E) (y n) j j) : SourceMark d j n x y := by
  refine ⟨T,?_⟩
  intro b Y
  have L := le_of_not_gt fun h => A.gap _ h Y.lt Y.reach
  rcases L.eq_or_lt with rfl|h
  · exact P.here
  exact P.prior _ (Y.trim hreg h A.reach)

#print axioms SourceRow.plain
#print axioms SourcePivot.band
#print axioms GuardTail.source_row
#print axioms SourceMark.extend

end LogicUnity.CrossRepo.JointPinsClosure
