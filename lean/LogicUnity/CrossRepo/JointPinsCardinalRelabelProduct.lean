import LogicUnity.CrossRepo.JointPinsCardinalRelabelRead

/-!
# Reading the application graph of two relabelings on the old hull
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

variable {X H F : Set (IterUlt M)} {S : Set ℕ}
variable {B : EmbeddingAlgebra.{u,0} X} {C : ComposeLaws B} {z : B.A}
variable {a : ℕ → X} {w : Active L ≃ B.A}
local notation "κ" => kappa B z
local notation "σ" => seed (M:=M)
open Realization (Chart map_word map_axis)
open RealizeDyadicApplication (query)
variable (t₀ : Chart L B C z a w)
variable (h : StrictMono f) (u : f ≠ id) (k : StrictMono g) (v : g ≠ id)
local notation "D" => B.app (w (arrow L h u)) (w (arrow L k v))

open RealizePair (slots)
open RealizeRestriction (rename)

def allowed (f : ℕ → ℕ) (n : ℕ) (x : I) :=
  ∀ i ∈ slots x, i < f n ∨ i ∈ Set.range f

noncomputable def output (f g : ℕ → ℕ) (n i : ℕ) :=
  if i < f n then i else f (g (Function.invFun f i))

include t₀

theorem returns (t : Unary.Display H X B z)
    (d : ∀ i < n, g i = i) (m : n < g n) {x : X} (s : x.val ∈ H) :
    (B.act D x).val ∈ H ↔ allowed f n x.val :=
  (t.returns _ _ s).trans <| forall_congr' fun i => forall_congr' fun _ =>
    product_hits t₀ h u k v d m i

theorem product_value (d : ∀ i < n, g i = i) (m : n < g n)
    (s : i < f n ∨ i ∈ Set.range f) :
    B.act D (κ i) = κ (output f g n i) := by
  apply (product_graph t₀ h u k v d m i _).mpr
  unfold output
  split
  · exact .inl ⟨by assumption,rfl⟩
  next b =>
    obtain ⟨j,rfl⟩ := s.resolve_left b
    exact .inr ⟨j,rfl,by rw [Function.leftInverse_invFun h.injective j]⟩

theorem product_output (e : Unary.Domain H) (t : Unary.Display H X B z)
    (d : ∀ i < n, g i = i) (m : n < g n) {x : X} (s : x.val ∈ H)
    (r : allowed f n x.val) :
    (B.act D x).val = rename (output f g n) x.val :=
  forced t₀ e t s fun i b => product_value t₀ h u k v d m (r i b)

theorem product_answer (e : Unary.Domain H) (t : Unary.Display H X B z)
    (d : ∀ i < n, g i = i) (m : n < g n)
    {x y : X} (s : x.val ∈ H) (r : y.val ∈ H) :
    B.act D x = y ↔ allowed f n x.val ∧ rename (output f g n) x.val = y.val := by
  constructor
  · rintro rfl
    have b := (returns t₀ h u k v t d m s).mp r
    exact ⟨b,(product_output t₀ h u k v e t d m s b).symm⟩
  rintro ⟨b,p⟩
  exact Subtype.ext ((product_output t₀ h u k v e t d m s b).trans p)

theorem product_stays (e : Unary.Domain H) (t : Unary.Display H X B z)
    (d : ∀ i < n, g i = i) (m : n < g n) :
    (∀ x : X, x.val ∈ H → (B.act D x).val ∈ H) ↔ Reindex.Tail f n := by
  rw [← preserves_iff t₀ h u k v d m]
  constructor
  · intro b i
    have r : (κ i).val ∈ H := by rw [t.axis]; exact e.seeds _
    apply (t.returns _ _ r).mp (b _ r) i
    rw [t.axis,RealizePair.slots_seed]
    exact Finset.mem_singleton_self i
  exact fun b x r => (t.returns _ _ r).mpr (fun i _ => b i)

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.returns
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.product_value
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.product_output
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.product_answer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.product_stays
