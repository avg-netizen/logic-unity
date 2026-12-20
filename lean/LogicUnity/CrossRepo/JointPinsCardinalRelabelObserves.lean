import LogicUnity.CrossRepo.JointPinsCardinalRelabelWindow

/-!
# Closure of literal agreement under bounded left cancellation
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

variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
variable {B : EmbeddingAlgebra.{v,w} X} {z : B.A}
variable {e : X → IterUlt M} {S : Set ℕ}
variable {d : Covers B z} {h : StrictMono f}
local notation "κ" => kappa B z
local notation "σ" => seed (M:=M)

def Good (e : X → I) (d : Covers B z) (h : StrictMono f) :=
  ∀ x, e (walk B z d h x) = shift M _ h (e x)

theorem cofinal_axis (t : Full.Tracks S B z e) : Covers B z := by
  intro x
  obtain ⟨n,b⟩ := RealizePair.seed_cofinal M (e x)
  exact ⟨n,t.mono.lt_iff_lt.mp (b.trans_eq (t.axis _).symm)⟩

theorem tracks_path (t : Full.Tracks S B z e)
    (p : ∀ i ∈ l, i ∈ S) (x : X) :
    e (path B z l x) = shift M _ (strict l) (e x) := by
  induction l with
  | nil => exact (shift_id M _).symm
  | cons i l u =>
    rw [path,Function.comp_apply,t.keeps i (p i List.mem_cons_self),
      u (fun j r => p j (List.mem_cons_of_mem _ r))]
    exact (shift_comp M _ _ (skipAt_mono i) (strict l) (e x)).symm

theorem good (t : Full.Tracks S B z e) (h : StrictMono f) (u : Generated S f) :
    Good e (cofinal_axis t) h := by
  intro x
  obtain ⟨n,b⟩ := cofinal_axis t x
  obtain ⟨l,p,v⟩ := u n
  have y : e x < σ n := (t.mono b).trans_eq (t.axis n)
  rw [walk_at _ _ _ h v b,tracks_path t p]
  exact (RealizePair.slot_agree _ _ _).mpr fun i m => v _ ((RealizePair.slots_below _ _).mp y i m)

theorem Good.comp {k : StrictMono g} (t : Good e d h) (r : Good e d k) :
    Good e d (h.comp k) := by
  intro x
  rw [walk_comp B z d h k,Function.comp_apply,t,r,shift_comp M _ _ h k]

theorem Good.cancel {k : StrictMono g} (t : Good e d h) (r : Good e d (h.comp k)) :
    Good e d k := by
  intro x
  have u := r x
  rw [walk_comp B z d h k,Function.comp_apply,t,shift_comp M _ _ h k] at u
  exact (shift_strictMono M _ h).injective u

theorem of_prefix (t : Full.Tracks S B z e) (h : StrictMono f)
    (r : ∀ n, ∃ g l, ∃ k : StrictMono g, ∃ p : StrictMono l,
      Good e (cofinal_axis t) k ∧ Good e (cofinal_axis t) p ∧ ∀ i < n, g i = l (f i)) :
    Good e (cofinal_axis t) h := by
  intro x
  obtain ⟨n,b⟩ := cofinal_axis t x
  obtain ⟨g,l,k,p,y,v,c⟩ := r n
  have w := (prefix_iff B z (cofinal_axis t) k (p.comp h) n).mpr c x b
  have q : e x < σ n := (t.mono b).trans_eq (t.axis n)
  have s : shift M _ k (e x) = shift M _ (p.comp h) (e x) :=
    (RealizePair.slot_agree _ _ _).mpr fun i m => c _ ((RealizePair.slots_below _ _).mp q i m)
  have a := y x
  rw [w,walk_comp B z (cofinal_axis t) p h,Function.comp_apply,v,s,shift_comp M _ _ p h] at a
  exact (shift_strictMono M _ p).injective a

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.cofinal_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.tracks_path
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.good
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.Good.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.Good.cancel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.of_prefix
