import LogicUnity.CrossRepo.JointPinsApplicationAnswers

/-!
# Closed domains for the between-seed application problem

H contains the prescribed parameters. A is the enlarged domain inside
the old iterate. The equation holds on the entire iterate, the signed
action on A, and the exact return test on H.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)
open RealizePair
variable {f : H → IterUlt M}
variable {A : Set (IterUlt M)} {R : IterUlt M → IterUlt M}
local notation "j" => up M
local notation "k" => kShift M
local notation "Iffact" => SubtleOmega.Fact

structure ApplicationDomain (H A : Set I) (R : I → I) : Prop extends ClosedApplication A R where
  small : SeedHull H
  sub : H ⊆ A
  high : ∀ x ∈ H, x < s 3 → x < R (s 1)
  graph : ∀ x ∈ H, ∀ y ∈ H, R x = y ↔ ∃ z, x = k z ∧ y = k (j z)
  answers : Replies A R

theorem application_domain {F : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #F ≤ κ) (m : κ ≤ #Ω) :
    ∃ (H A : Set I) (R : I → I), F ⊆ H ∧ #A ≤ κ ∧ ApplicationDomain H A R := by
  have t : Blocks thin := ⟨thin_spacing.mono,rfl⟩
  obtain ⟨H,i,g,f,v⟩ := inside t l b m
  obtain ⟨R,e,a⟩ := v.total_equation thin_spacing
  exact ⟨H,Set.range f,R,i,mk_range_le.trans g,v.closed thin_spacing e a,v.toSeedHull,
    v.cover,fun _ hx => v.high thin_spacing a hx,
    fun _ hx _ hy => v.graph thin_spacing a hx hy,v.replies thin_spacing a⟩

namespace ApplicationDomain
variable (d : ApplicationDomain H A R)
include d

theorem fresh {x : I} (l : R (s 1) ≤ x) (u : x < s 3) : x ∉ H :=
  fun h => (d.high x h u).not_ge l

theorem proper : H ⊂ A :=
  ⟨d.sub,fun t => d.fresh le_rfl d.gap.2 (t (d.maps (d.seeds 1)))⟩

theorem any_answer {U V : List I}
    (h : Answer (BelowR Iffact (s 3)) (packet R) 2 U V) : ∀ y ∈ V, y ∉ H := by
  intro y hy
  exact d.fresh ((h.2.2.1 y hy).1 (R (s 1)) (by simp [packet])).le
    ((h.2.2.1 y hy).2 (s 3) (by simp [packet]))

theorem reply {U : List I} (sub : ∀ x ∈ U, x ∈ A) (req : ReqAt (packet R) 2 U) :
    Answer (BelowR Iffact (s 3)) (packet R) 2 U (U.map R) ∧
    Iffact (fList (packet R) U (U.map R) 2) (2 + U.length) ∧
    ∀ y ∈ U.map R, y ∈ A \ H := by
  obtain ⟨w,t⟩ := d.answers.2 U sub req
  refine ⟨w,t,fun y hy => ⟨?_,d.any_answer w _ hy⟩⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact d.maps (sub _ hx)

theorem powers (n : ℕ) : Set.MapsTo R^[n] A A ∧ DiagramOn A R^[n] := by
  induction n with
  | zero => exact ⟨fun _ h => h,fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ']
    exact ⟨d.maps.comp ih.1,ih.2.comp d.diagram ih.1⟩

theorem no_global : ¬ StrictMono R :=
  fun h => between_seed_no_second_application M R h d.eq
end ApplicationDomain


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.application_domain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ApplicationDomain.proper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ApplicationDomain.any_answer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ApplicationDomain.reply
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ApplicationDomain.powers
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ApplicationDomain.no_global
