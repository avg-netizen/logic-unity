import LogicUnity.CrossRepo.JointPinsCardinalRelabelAll

/-!
# Generating all relabelings that translate above a fixed position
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

theorem zeros (c i : ℕ) : route (List.replicate c 0) i = i+c := by
  induction c with
  | zero => rfl
  | succ c t =>
    rw [List.replicate_succ,route,Function.comp_apply,t,skipAt,if_neg (Nat.not_lt_zero _),Nat.add_assoc]

theorem route_next (l : List ℕ) :
    route (l.map Nat.succ) 0 = 0 ∧ ∀ i, route (l.map Nat.succ) (i+1) = route l i + 1 := by
  induction l with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons p l h =>
    rw [List.map_cons,route,route]
    constructor
    · simp [h.1,skipAt]
    intro i
    simp only [Function.comp_apply,h.2,skipAt,Nat.succ_lt_succ_iff]
    split <;> rfl

theorem prepend {c : ℕ} (e : ∀ i ∈ l, i ≤ n) :
    ∀ i ∈ List.replicate c 0 ++ l.map Nat.succ, i ≤ n+1 := by
  intro i m
  rcases List.mem_append.mp m with r|r
  · exact (List.mem_replicate.mp r).2 ▸ Nat.zero_le _
  obtain ⟨j,d,rfl⟩ := List.mem_map.mp r
  exact Nat.succ_le_succ (e j d)

theorem initial_word (h : StrictMono f) (p : Reindex.Tail f n) :
    ∃ l, (∀ i ∈ l, i ≤ n) ∧ route l = f := by
  induction n generalizing f with
  | zero =>
    refine ⟨List.replicate (f 0) 0,fun i s => (List.mem_replicate.mp s).2.le,?_⟩
    funext i
    rw [zeros]
    induction i with
    | zero => simp
    | succ i e => rw [p i (Nat.zero_le _),←e];omega
  | succ n ih =>
    let c := f 0
    let g := fun i => f (i+1) - (c+1)
    have b (i) : c+1 ≤ f (i+1) := h (Nat.zero_lt_succ _)
    have m : StrictMono g := by
      intro i j d
      have : f (i+1) < f (j+1) := h (Nat.succ_lt_succ d)
      have := b i
      unfold g
      omega
    have s : Reindex.Tail g n := by
      intro i d
      have := b i
      unfold g
      rw [p (i+1) (Nat.succ_le_succ d)]
      omega
    obtain ⟨l,e,rfl'⟩ := ih m s
    refine ⟨List.replicate c 0 ++ l.map Nat.succ,prepend e,?_⟩
    rw [route_append]
    funext i
    rw [Function.comp_apply,zeros]
    cases i with
    | zero => rw [(route_next l).1,Nat.zero_add]
    | succ i =>
      rw [(route_next l).2,rfl']
      have := b i
      unfold g
      omega

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.zeros
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.route_next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.prepend
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.initial_word
