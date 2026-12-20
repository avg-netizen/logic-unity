import LogicUnity.CrossRepo.JointPinsClosureShieldedAlign
import LogicUnity.CrossRepo.JointPinsClosureInputBlock

/-!
# A restart threshold at the successor of the last moving input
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

/-- A single cutoff may cover several tests. -/
def BlockThrough (d u j k : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ k) ∧
    ∀ F, A ⊆ F → ∀ l f, PosCopy l d F f → f d = d → u ≤ f u → j ≤ f j

theorem InputBlock.through (H : InputBlock d u j) (b : j < k) :
    BlockThrough d u j k := by
  obtain ⟨A,L,T⟩ := H
  exact ⟨A,L _ b,T⟩

/-- A point may be protected by a later tested point if all intervening
pairs are already fixed at higher roofs. -/
def PairTest (d u j k : Ω) :=
  ∃ z, j ≤ z ∧ z ≤ k ∧ BlockThrough d u z k ∧
    ∀ ⦃n⦄ ⦃x y : ℕ → Ω⦄ ⦃i⦄, E n x y → i < n → x i = j → y i ≤ z → k < y n →
      x i = y i

theorem BlockThrough.pair (B : BlockThrough d u j k) (h : j ≤ k) : PairTest d u j k :=
  ⟨_,le_rfl,h,B,fun {_ _ _ _} e s X Y _ => (e.shape.le _ s.le).antisymm (Y.trans_eq X.symm)⟩

/-- The support for excluding displacement may depend on the requested
output and roof. At the first boundary roof direct fixation also suffices. -/
def ExitPass (d a p u w v δ cut z h : Ω) :=
  (∃ A : Finset Ω, (∀ x ∈ A, x < h) ∧
    ∀ ⦃l F f⦄, A ⊆ F → PosCopy l d F f → o ∈ F → d ∈ F → a ∈ F → p ∈ F → u ∈ F → w ∈ F →
      f u ≤ v → f u ≤ z → u ≤ f d → Reach (f d) z → cut ≤ f d) ∨
  (cut ⋖ h ∧ cut ≤ v ∧ z ≤ cut ∧ ∀ ⦃n⦄ ⦃x y : ℕ → Ω⦄ ⦃i⦄,
    E n x y → y n = h → y n < δ → i < n → x i = z →
    Marked (Response n x y E E) (y n) d d → FixThrough d n x y)

/-- The anchor u and last input u' need not coincide. All uses of the
earlier passages are confined to the construction of these data. The last
motion has roof edge. Its reach can require a later cutoff w'. -/
structure ShieldedExit (q d a p c t δ b r u w v u' w' : Ω) (edge : Ω := w') : Prop extends
    ShieldedWindow hreg q d a p c t δ b r u w v where
  ordered : u ≤ u'
  second : Motion (o) edge d u'
  within : u' ≤ v
  last : ∀ {j}, AnyMotion (o) d j → j ≤ v → j ≤ u'
  gate : PrefixLevel u w'
  blocks : ∀ {j}, u ≤ j → j < w' → PairTest d u j w'
  guard : ∀ {j}, FiniteLayer v j → InputGuard d a u w' (min j c)
  past : ∀ z h, u ≤ z → w' < h → ExitPass hreg d a p u w v δ w' z h
  roof_le : edge ≤ w'
  short : (edge = w' ∧ ∀ {j}, u ≤ j → j < u' → PairTest d u j u') ∨ w' ≤ v

theorem ShieldedWindow.exit_from_blocks {hreg : OmegaRegular Ω} {u' w' edge : Ω}
    (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (g : u ≤ u') (N : Motion (botElem hreg) edge d u') (V : u' ≤ v)
    (L : ∀ {j}, AnyMotion (botElem hreg) d j → j ≤ v → j ≤ u')
    (G : PrefixLevel u w') (B : ∀ {j}, u ≤ j → j < w' → BlockThrough d u j w')
    (T : ∀ {j}, FiniteLayer v j → InputGuard d a u w' (min j c))
    (P : ∀ {l F f}, PosCopy l d F f → botElem hreg ∈ F → d ∈ F → a ∈ F → p ∈ F → u ∈ F →
      w ∈ F → f u ≤ v → u ≤ f d → w' ≤ f d)
    (E : edge ≤ w')
    (J : (edge = w' ∧ ∀ {j}, u ≤ j → j < u' → BlockThrough d u j u') ∨ w' ≤ v) :
    ShieldedExit hreg q d a p c t δ b r u w v u' w' edge :=
  ⟨D,g,N,V,fun M => L M,G,fun h k => (B h k).pair k.le,fun j => T j,
    fun _ _ _ _ => .inl ⟨∅,by simp,fun {_ _ _} _ Q O X A B U W m _ t _ =>
      P Q O X A B U W m t⟩,E,J.imp_left fun K => ⟨K.1,fun h k => (K.2 h k).pair k.le⟩⟩

theorem ShieldedWindow.immediate_exit {hreg : OmegaRegular Ω} {u' w' : Ω}
    (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (g : u ≤ u') (N : Motion (botElem hreg) w' d u') (V : u' ≤ v)
    (L : ∀ {j}, AnyMotion (botElem hreg) d j → j ≤ v → j ≤ u')
    (G : PrefixLevel u w') (B : ∀ {j}, u ≤ j → j ≤ u' → InputBlock d u j)
    (T : ∀ {j}, FiniteLayer v j → InputGuard d a u w' (min j c))
    (P : ∀ {l F f}, PosCopy l d F f → botElem hreg ∈ F → d ∈ F → a ∈ F → u ∈ F → w ∈ F →
      f u ≤ v → u ≤ f d → w' ≤ f d) :
    ShieldedExit hreg q d a p c t δ b r u w v u' w' :=
  D.exit_from_blocks g N V (fun M => L M) G (fun h k =>
    (B h ((D.stuck.immediate hreg N).le_of_lt k)).through k) (fun j => T j)
    (fun Q O X A _ => P Q O X A) le_rfl (.inl ⟨rfl,fun h k => (B h k.le).through k⟩)

/-- The single-input case of the longer restart. -/
structure ShieldedInterval (q d a p c t δ b r u w v : Ω) : Prop extends
    ShieldedExit hreg q d a p c t δ b r u w v u w where
  separated : SeparatedInputs hreg d a c

variable {u' w' edge : Ω}
variable (D : ShieldedExit hreg q d a p c t δ b r u w v u' w' edge)
include D

theorem ShieldedExit.stop : u' ⋖ edge := D.stuck.immediate hreg D.second

theorem ShieldedExit.last_lt : u' < w' := D.second.hi.trans_le D.roof_le

theorem ShieldedExit.outside (h : v < w') : u' ⋖ w' :=
  (D.short.resolve_right h.not_ge).1 ▸ D.stop hreg

theorem ShieldedExit.wide : w ≤ w' :=
  le_of_not_gt (D.step.2 (D.ordered.trans_lt (D.last_lt hreg)))

theorem ShieldedExit.cut : u < w' := D.ordered.trans_lt (D.last_lt hreg)

theorem ShieldedExit.cover (k : v < j) : w' ≤ j :=
  le_of_not_gt fun g => (D.outside hreg (k.trans g)).2 (D.within.trans_lt k) g

theorem ShieldedExit.base_guard : InputGuard d a u w' v := by
  simpa only [min_eq_left D.inside] using D.guard (FiniteLayer.base _)

theorem ShieldedExit.before (M : AnyMotion (o) d j) (k : u' < j) : v < j :=
  lt_of_not_ge fun l => k.not_ge (D.last M l)

theorem ShieldedExit.mark (e : E n x y) (V : y n < δ)
    (h : w' < y n) (s : i < n) (Y : d ≤ y i) (V' : y i ≤ v) :
    Marked (Response n x y E E) (y n) d d := by
  have z := V'.trans (D.upper hreg)
  have X := D.stuck.limit.floor e V s Y z
  have Q := row_system hreg e s D.first.lo
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower X ((e.shape.le _ s.le).trans z))
  refine (Q.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt
    D.stuck.base.bound)).resolve_right ?_
  rintro ⟨k,M⟩
  exact ((D.last_lt hreg).trans_le (k.le_of_lt h)).not_ge (D.last ⟨_,M⟩ V')

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.BlockThrough.pair
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.exit_from_blocks
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InputBlock.through
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.immediate_exit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.stop
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.outside
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.base_guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.mark
