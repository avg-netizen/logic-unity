import LogicUnity.CrossRepo.FactLogicCore
import LogicUnity.CrossRepo.ImageMover

/-!
# Finite diagrams along maps elementary for order and completion facts

Use the same formula language as the core test. Existential reflection
simultaneously matches the truth values of an arbitrary finite list of
formulas, with chosen parameters in the source.
-/

namespace LogicUnity.CrossRepo.FactLogic

open SubtleOmega CompletionLos ImageCore
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]
  [LinearOrder Z] [WellFoundedLT Z]


def Elementary (f : X → Y) := ∀ φ v, Sat φ (f ∘ v) ↔ Sat φ v

namespace Elementary
variable {f : X → Y} {g : Y → Z}

theorem comp (b : Elementary g) (a : Elementary f) : Elementary (g ∘ f) :=
  fun φ v => (b φ (f ∘ v)).trans (a φ v)

theorem mono (a : Elementary f) : StrictMono f := by
  intro x y l
  exact (a (.lt 0 1) (push x (fun _ => y))).mpr l

theorem facts (a : Elementary f) (xs : List X) (l : ℕ) :
    Fact (xs.map f) l ↔ Fact xs l := by
  cases xs with
  | nil => exact iff_of_false (not_fact_nil l) (not_fact_nil l)
  | cons x xs =>
    have t := a (.fact (List.range (x::xs).length) l) (fun i => (x::xs).getD i x)
    rw [Sat,Sat,←List.map_map,range_getD] at t
    exact t

theorem core (a : Elementary f) (x : X) : CoreI (f x) ↔ CoreI x := by
  rw [coreI_iff_sat,coreI_iff_sat]
  exact forall_congr' fun n => a (coreFm n) (fun _ => x)

theorem complete (a : Elementary f) (c : X) (xs us ys : List X) (l : ℕ) :
    (Answer (BelowR Fact (f c)) (xs.map f) l (us.map f) (ys.map f) ∧
      Fact (fList (xs.map f) (us.map f) (ys.map f) l) (l + us.length)) ↔
    (Answer (BelowR Fact c) xs l us ys ∧ Fact (fList xs us ys l) (l + us.length)) :=
  complete_map f (fun _ _ => a.mono.lt_iff_lt) a.facts c xs us ys l

theorem block (a : Elementary f) (n : ℕ) (w : ℕ → Y) (v : ℕ → X) (Q : List Fm) :
    ∃ z, ∀ φ ∈ Q, Sat φ (pushN n z v) ↔ Sat φ (pushN n w (f ∘ v)) := by
  classical
  let u := pushN n w (f ∘ v)
  let sign (φ : Fm) := if Sat φ u then φ else Fm.neg φ
  have e : Sat (exN n (conj (Q.map sign))) (f ∘ v) := by
    apply (sat_exN ..).mpr
    refine ⟨w,(sat_conj_map ..).mpr fun φ _ => ?_⟩
    change Sat (sign φ) u
    unfold sign
    split <;> assumption
  obtain ⟨z,hz⟩ := (sat_exN ..).mp ((a _ v).mp e)
  refine ⟨z,fun φ hφ => ?_⟩
  have t := (sat_conj_map ..).mp hz φ hφ
  change Sat φ (pushN n z v) ↔ Sat φ u
  unfold sign at t
  split at t
  · exact iff_of_true t (by assumption)
  · exact iff_of_false t (by assumption)

end Elementary
end LogicUnity.CrossRepo.FactLogic

#print axioms LogicUnity.CrossRepo.FactLogic.Elementary.facts
#print axioms LogicUnity.CrossRepo.FactLogic.Elementary.core
#print axioms LogicUnity.CrossRepo.FactLogic.Elementary.complete
#print axioms LogicUnity.CrossRepo.FactLogic.Elementary.block
