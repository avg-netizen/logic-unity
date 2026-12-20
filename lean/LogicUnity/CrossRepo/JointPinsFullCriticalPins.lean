import LogicUnity.CrossRepo.JointPinsFullCriticalAlign
import LogicUnity.CrossRepo.JointPinsFiniteTransport

/-!
# Two-way positive transport with all earlier parameters

No measure is used. The jump words need only be joint-pin movers.
Both finite transports exist even when neither list is coordinatewise
below the other. A row is obtained in each direction allowed by shape.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
  {B : EmbeddingAlgebra.{v,w} X} (z : B.A) {i j m n : ℕ}
local notation "g" => gamma B z
variable {r : ℕ} {f h : X → X} {p q : ℕ → ℕ} {x y : ℕ → X}

def Joint : Prop := ∀ i j, i < j →
  Mover (B.act (jump (B:=B) z i j)) (g i)

variable {z} (d : Joint (B:=B) z)
include d

theorem Route.keep (u : Route (B:=B) z r f) (n : ℕ) (x y : ℕ → X) :
    E n x y → E n (f ∘ x) (f ∘ y) := by
  induction u with
  | nil => exact id
  | push _ _ e ih => exact fun c => (d _ _ e).keep _ _ _ (ih c)

theorem Route.back (u : Route (B:=B) z r f) (x : ℕ → X) (n : ℕ) :
    Transport (g r) n (f ∘ x) x := by
  induction u with
  | nil => exact transport_of_map strictMono_id (by intros;rfl) (by intros;assumption) (by intros;rfl)
  | @push k i j _ a b ih =>
    suffices t : Transport (g r) n (B.act (jump (B:=B) z i j) ∘ (k ∘ x)) (k ∘ x) from
      t.comp ih
    intro F low
    obtain ⟨t,ord,inv,bd,keep⟩ := (d i j b).back (k (x n)) F low
    refine ⟨t,⟨ord,?_,bd,keep⟩,fun _ _ e => inv _ e⟩
    intro y hy small
    have e := (d i j b).fix y (small.trans_le ((strict B z).monotone a))
    have l := inv y (by rwa [e])
    rwa [e] at l

theorem transfer (L : Leveled) (a : StrictMono p) (b : StrictMono q)
    (l : r ≤ p 0) (m : r ≤ q 0) (n : ℕ) :
    Transport (g r) n (g ∘ p) (g ∘ q) := by
  obtain ⟨f,h,u,v,c⟩ := sync z L r (n+1) a b l m
  have t : Transport (g r) n (g ∘ p) (h ∘ (g ∘ q)) :=
    transport_of_map u.mono (fun _ l => u.fixed l) (u.keep d)
      (fun k t => c k (Nat.lt_succ_of_le t))
  exact t.comp (v.back d _ _)

omit d in
theorem prolong {I : ℕ → ℕ} (a : ∀ i j, i < j → j ≤ n → I i < I j) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i ≤ n, p i = I i := by
  refine ⟨fun i => if i ≤ n then I i else I n + (i - n),?_,fun i u => if_pos u⟩
  intro i j l
  dsimp only
  split_ifs with e h h
  · exact a i j l h
  · have t : I i ≤ I n := e.eq_or_lt.elim (fun x => (congrArg I x).le) (fun k => (a _ _ k le_rfl).le)
    omega
  · omega
  · omega

theorem chart (L : Leveled) : JointPins.Full (g) := by
  refine ⟨strict B z,?_⟩
  intro n I K a b l
  obtain ⟨p,u,ep⟩ := prolong a
  obtain ⟨q,v,eq⟩ := prolong b
  have w : ∀ i ≤ n, p i ≤ q i := fun i h => by rw [ep i h,eq i h];exact l i h
  have t := transfer d L v u (w _ (Nat.zero_le n)) le_rfl n
  exact (t.row le_rfl ⟨fun _ _ h _ => strict B z (u h),fun _ _ h _ => strict B z (v h),
    fun i e => (strict B z).monotone (w i e)⟩).congr
      (fun i e => congrArg _ (ep i e)) (fun i e => congrArg _ (eq i e))


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.Route.keep
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.Route.back
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.transfer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.prolong
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.chart
