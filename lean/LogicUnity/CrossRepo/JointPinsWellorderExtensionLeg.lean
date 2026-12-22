import LogicUnity.CrossRepo.JointPinsWellorderExtensionSupport
import LogicUnity.CrossRepo.JointPinsWellorderOne

/-!
# Cofinal transport of bounded graph codes to a final order of levels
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

/-- Transport of bounded graphs from V_o to a final order of levels.
The source code c is evaluated at the target via its image. Agreement
and strict increase are tested only below the transported bound. -/
structure LevelLeg (ho : IsSuccPrelimit o) (α : Type v) [LinearOrder α] where
  point : O ↪o α
  cofinal : ∀ b, ∃ d, b < point d
  run : Space o → α → α
  value : ∀ {c : Space o} {a b}, read c (V a) = V b → run c (point a) = point b
  agree : ∀ {a : O} {c r}, (∀ x < a, read c (V x) = read r (V x)) →
    ∀ b < point a, run c b = run r b
  inc : ∀ {a : O} {c : Space o} {f : O → O}, StrictMono f →
    (∀ x < a, read c (V x) = V (f x)) → StrictMonoOn (run c) (Set.Iio (point a))

theorem code_read (t : (H).Represents d c u.val) (l : x < d) :
    read c (V x) = V (Horizon.index u x) :=
  (t _ ((H).ordinal _ _ |>.mpr l)).trans (Horizon.point_index u x).symm

variable (P : LevelLeg ho α)

theorem LevelLeg.unique (t : (H).Represents d c u.val) (s : (H).Represents a r u.val)
    (l : b₀ < P.point d) (m : b₀ < P.point a) : P.run c b₀ = P.run r b₀ := by
  have v : b₀ < P.point (min d a) := by
    rcases le_total d a with p|p
    · rwa [min_eq_left p]
    rwa [min_eq_right p]
  refine P.agree (a:=min d a) (fun x k => ?_) b₀ v
  exact (code_read t (k.trans_le (min_le_left ..))).trans
    (code_read s (k.trans_le (min_le_right ..))).symm

theorem LevelLeg.glued (u : Ar) (b : α) :
    ∃ y, ∀ d c, (H).Represents d c u.val → b < P.point d → P.run c b = y := by
  obtain ⟨d,l⟩ := P.cofinal b
  obtain ⟨c,t⟩ := Horizon.code u d
  exact ⟨P.run c b,fun _ _ v r => P.unique v t r l⟩

noncomputable def LevelLeg.action (u : Ar) : α ↪o α :=
  OrderEmbedding.ofStrictMono (fun b => (P.glued u b).choose) (by
    intro a b l
    obtain ⟨d,m⟩ := P.cofinal b
    obtain ⟨c,t⟩ := Horizon.code u d
    have v := P.inc (a:=d) (c:=c) (Horizon.index_strict u) (fun _ x => code_read t x)
    exact ((P.glued u a).choose_spec d c t (l.trans m)).symm.trans_lt
      ((v (l.trans m) m l).trans_eq ((P.glued u b).choose_spec d c t m)))

theorem LevelLeg.action_at (t : (H).Represents d c u.val) (l : b₀ < P.point d) :
    P.action u b₀ = P.run c b₀ := ((P.glued u b₀).choose_spec _ _ t l).symm

theorem LevelLeg.intertwine (u : Ar) (x : O) :
    P.action u (P.point x) = P.point (Horizon.index u x) := by
  obtain ⟨d,m⟩ := P.cofinal (P.point x)
  obtain ⟨c,t⟩ := Horizon.code u d
  exact (P.action_at t m).trans (P.value (code_read t (P.point.lt_iff_lt.mp m)))

#print axioms code_read
#print axioms LevelLeg.unique
#print axioms LevelLeg.glued
#print axioms LevelLeg.action_at
#print axioms LevelLeg.intertwine

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
