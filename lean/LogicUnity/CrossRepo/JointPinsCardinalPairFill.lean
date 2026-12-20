import LogicUnity.CrossRepo.JointPinsCardinalPairInsert

/-!
# Filling any finite comparison diagram between prescribed points
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Duo
variable {α : Type v} {β : Type u} [LinearOrder α] [LinearOrder β]

variable {V : Moves α} {x y z : α} {F G : Set α} {f : α → IterUlt M} {n : ℕ}
local notation "R" => actual M

theorem neighbor (h : F.Finite) (l : x ∈ F) (u : y ∈ F) (a : x < z) (b : z < y)
    (t : z ∉ F) : ∃ i j, Neighbor F i z j := by
  classical
  let D := h.toFinset.filter (· < z)
  let E := h.toFinset.filter (z < ·)
  have r (i) : i ∈ D ↔ i ∈ F ∧ i < z := by simp [D]
  have w (i) : i ∈ E ↔ i ∈ F ∧ z < i := by simp [E]
  obtain ⟨i,p,c⟩ := D.exists_max_image id ⟨x,(r _).mpr ⟨l,a⟩⟩
  obtain ⟨j,q,d⟩ := E.exists_min_image id ⟨y,(w _).mpr ⟨u,b⟩⟩
  obtain ⟨m,k⟩ := (r _).mp p
  obtain ⟨v,e⟩ := (w _).mp q
  refine ⟨i,j,m,v,k,e,fun f g => ?_⟩
  rcases lt_trichotomy f z with s₁|rfl|s₁
  · exact .inl (c _ ((r _).mpr ⟨g,s₁⟩))
  · exact (t g).elim
  exact .inr (d _ ((w _).mpr ⟨g,s₁⟩))

theorem fill (L : Laws V) (a : G.Finite) (D : Finset α)
    (h : F ⊆ G) (u : x ∈ F) (v : y ∈ F) (c : ∀ t ∈ G, x ≤ t ∧ t ≤ y)
    (w : ∀ t ∈ G, t ∉ F → t ∈ D) (r : Realizes V (R) F f)
    (b : Safe (R) (Multiple (2*D.card+n)) (f '' F)) :
    ∃ g : α → I, Set.EqOn g f F ∧ Realizes V (R) G g ∧
      Safe (R) (Multiple n) (g '' G) := by
  classical
  induction D using Finset.induction_on generalizing F f with
  | empty =>
    have e : F = G := Set.Subset.antisymm h fun t d =>
      by_contra fun p => Finset.notMem_empty t (w t d p)
    subst G
    exact ⟨_,fun _ _ => rfl,r,by simpa using b⟩
  | @insert z D zD ih =>
    rw [Finset.card_insert_of_notMem zD,show 2*(D.card+1)+n=2*D.card+n+2 by omega] at b
    have m (t : α) (e : t ∈ G) (k : t ∉ F) (d : t ≠ z) : t ∈ D :=
      (Finset.mem_insert.mp (w t e k)).resolve_left d
    by_cases j : z ∈ G ∧ z ∉ F
    · have l := (c z j.1).1.lt_of_ne (fun e => j.2 (e ▸ u))
      have q := (c z j.1).2.lt_of_ne (fun e => j.2 (e.symm ▸ v))
      obtain ⟨i,k,p⟩ := neighbor (a.subset h) u v l q j.2
      obtain ⟨g,d,r',b'⟩ := insert_point L r p b
      have o : F ⊆ insert z F := Set.subset_insert _ _
      obtain ⟨g',d',r'',b''⟩ := ih (Set.insert_subset j.1 h) (o u) (o v)
        (fun t e w' => m t e (fun e => w' (o e)) (fun e => w' (.inl e))) r' b'
      exact ⟨g',fun t e => (d' (o e)).trans (d e),r'',b''⟩
    exact ih h u v (fun t e k => m t e k fun e' => j (e' ▸ And.intro e k)) r
      (b.mono fun _ p => p.weaken.weaken)

theorem fill_deep (L : Laws V) (a : G.Finite)
    (h : F ⊆ G) (u : x ∈ F) (v : y ∈ F) (c : ∀ t ∈ G, x ≤ t ∧ t ≤ y)
    (r : Realizes V (R) F f) (b : Safe (R) Deep (f '' F)) :
    ∃ g : α → I, Set.EqOn g f F ∧ Realizes V (R) G g ∧
      Safe (R) (Multiple n) (g '' G) := by
  classical
  exact fill L a a.toFinset h u v c (fun _ j _ => a.mem_toFinset.mpr j) r
    (b.mono fun _ p => p.all _)

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.neighbor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.fill
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.fill_deep
