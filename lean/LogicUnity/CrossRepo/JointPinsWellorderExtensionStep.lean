import LogicUnity.CrossRepo.JointPinsWellorderExtensionLeg

/-!
# A single successor square transports all application words
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open Bounds Windows Terms
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)
local notation "act" => Bounds.actions A z
variable {a b d p q x y : Set.Iio o} {i k n : ℕ}
variable {f g : Set.Iio o → Set.Iio o} {R : Set.Iio o → Set.Iio o → Prop}
universe v w
variable {α : Type v} [LinearOrder α] {β : Type w} [LinearOrder β]
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
variable {c r : Space o} {u : (horizon ho).Arrow} {b₀ : α}
open AppDyadicCritical
open RealizeQiUniversality (initial root)

/-- The two legs from the same underlying order just before and just
after an iteration step. The local evaluation acts on images of source
codes. Both evaluation equations involve only these codes. The last
equation identifies the connecting map with the image of the original
generator, checked on its bounded graphs. -/
structure StepLeg (z : (universeAlgebra ho).A) (P : LevelLeg ho α) (β : Type w)
    [LinearOrder β] where
  pre : β ↪o α
  post : β ↪o α
  run : Space o → β → β
  ready : ∀ d, P.point d ∈ Set.range pre
  before : ∀ c b, pre (run c b) = P.run c (pre b)
  after : ∀ c b, post (run (z.val.val c) b) = P.run c (post b)
  connect : ∀ d c, (H).Represents d c z.val.val →
    ∀ b, pre b < P.point d → post (run c b) = pre b

variable {z} {P : LevelLeg ho α} (L : StepLeg z P β)

include L in
theorem StepLeg.nonempty : Nonempty β := by
  obtain ⟨b,_⟩ := L.ready (κ 0)
  exact ⟨b⟩

noncomputable def StepLeg.old (a : α) :=
  letI := L.nonempty
  L.post (Function.invFun L.pre a)

theorem StepLeg.old_pre (b : β) : L.old (L.pre b) = L.post b := by
  letI := L.nonempty
  exact congrArg L.post (Function.leftInverse_invFun L.pre.injective b)

theorem StepLeg.strict : StrictMonoOn L.old (Set.range L.pre) := by
  rintro _ ⟨b,rfl⟩ _ ⟨d,rfl⟩ t
  rw [L.old_pre,L.old_pre]
  exact L.post.strictMono (L.pre.lt_iff_lt.mp t)

theorem StepLeg.absorb (b : β) : L.old (P.action z.val (L.pre b)) = L.pre b := by
  obtain ⟨d,t⟩ := P.cofinal (L.pre b)
  obtain ⟨c,s⟩ := Horizon.code z.val d
  rw [P.action_at s t,←L.before,L.old_pre]
  exact L.connect d c s b t

theorem StepLeg.shift (u : Ar) (b : β) :
    P.action u (L.post b) = L.old (P.action (Horizon.dot z.val u) (L.pre b)) := by
  obtain ⟨d,t⟩ := P.cofinal (max (L.post b) (L.pre b))
  obtain ⟨c,s⟩ := Horizon.code u d
  have q : (H).Represents ((j) d) (z.val.val c) (Horizon.dot z.val u).val :=
    Horizon.represented z.val u d c s
  have p : L.pre b < P.point ((j) d) :=
    ((le_max_right ..).trans_lt t).trans_le
      (P.point.monotone (Horizon.index_strict z.val).le_apply)
  rw [P.action_at s ((le_max_left ..).trans_lt t),P.action_at q p,←L.before,L.old_pre,L.after]

theorem StepLeg.step (i : ℕ) (b : β) :
    P.action (D i).val (L.post b) = L.old (P.action (D (i+1)).val (L.pre b)) := by
  rw [uWord]
  exact L.shift (D i).val b

#print axioms StepLeg.strict
#print axioms StepLeg.absorb
#print axioms StepLeg.shift
#print axioms StepLeg.step

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
