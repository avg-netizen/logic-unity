import LogicUnity.CrossRepo.ReflectionDiagramGame
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Data.Finset.Max

/-! The abstract finite-position game instantiated for elementary maps.
A winning support is equivalent to an actual pinned map on a countable
source; no target countability or finite-depth cutoff is needed. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramElementaryGame

open FirstOrder FirstOrder.Language DiagramGame

universe u v w

variable {L : Language.{v,w}} {M N : Type u} [L.Structure M] [L.Structure N]

abbrev Position (M N : Type u) := List (M × N)

def Legal (L : Language.{v,w}) {M N : Type u} [L.Structure M] [L.Structure N]
    (allowed : M → N → Prop) (s : Position M N) : Prop :=
  (∀ p ∈ s, allowed p.1 p.2) ∧
  ∀ (n : ℕ) (p : Fin n → M × N), (∀ i, p i ∈ s) →
    ∀ φ : L.Formula (Fin n), φ.Realize (Prod.snd ∘ p) ↔ φ.Realize (Prod.fst ∘ p)

/-- The only move is to append (here prepend) the requested pair.
The legality predicate checks all formulas with finitely many parameters. -/
def arena (L : Language.{v,w}) {M N : Type u} [L.Structure M] [L.Structure N]
    (allowed : M → N → Prop) : Arena (Position M N) M N where
  legal := Legal L allowed
  move s x y := (x,y) :: s

theorem support_of_map {allowed : M → N → Prop} (e : M ↪ₑ[L] N)
    (pins : ∀ x, allowed x (e x)) :
    Supports (arena L allowed) {s | ∀ p ∈ s, p.2 = e p.1} := by
  intro s hs
  change ∀ p ∈ s, p.2 = e p.1 at hs
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    rw [hs p hp]
    exact pins p.1
  · intro n p mem φ
    have eq : Prod.snd ∘ p = e ∘ (Prod.fst ∘ p) := funext (fun i => hs _ (mem i))
    rw [eq]
    exact e.map_formula φ _
  · intro x
    refine ⟨e x,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact hs p hp

/-- Every jointly legal ω-play meeting a surjective request schedule
contains a total elementary map satisfying the pinned moves. -/
theorem map_of_support {allowed : M → N → Prop} {W : Set (Position M N)}
    (support : Supports (arena L allowed) W) (root : [] ∈ W) (q : ℕ → M)
    (onto : Function.Surjective q) :
    ∃ e : M ↪ₑ[L] N, ∀ x, allowed x (e x) := by
  classical
  obtain ⟨X,answer,_,good,next⟩ := support.play root q
  let time (x : M) : ℕ := Classical.choose (onto x)
  have hit (x : M) : q (time x) = x := Classical.choose_spec (onto x)
  let f (x : M) : N := answer (time x)
  have step (i : ℕ) : X (i+1) = (q i,answer i) :: X i := next i
  have found (x : M) : (x,f x) ∈ X (time x + 1) := by
    rw [step,hit]
    simp [f]
  have monotone (i j : ℕ) (ij : i ≤ j) : X i ⊆ X j := by
    induction j, ij using Nat.le_induction with
    | base => exact fun _ hx => hx
    | succ j _ ij =>
      intro x hx
      rw [step]
      exact List.mem_cons_of_mem _ (ij hx)
  refine ⟨⟨f,?_⟩,?_⟩
  · intro n φ x
    let p (i : Fin n) := (x i,f (x i))
    let t : ℕ := Finset.univ.sup (fun i : Fin n => time (x i) + 1)
    have each (i : Fin n) : p i ∈ X t :=
      monotone _ _ (Finset.le_sup (Finset.mem_univ i)) (found (x i))
    exact (good t).2.2 n p each φ
  · intro x
    exact (good (time x + 1)).2.1 (x,f x) (found x)

/-- Pinned virtual map decidability via the finite game agrees with
ordinary elementary-map existence once the source is countable. -/
theorem not_losing_iff_map [Countable M] [Nonempty M] (allowed : M → N → Prop) :
    ¬ Losing (arena L allowed) [] ↔ ∃ e : M ↪ₑ[L] N, ∀ x, allowed x (e x) := by
  constructor
  · intro H
    obtain ⟨W,support,root⟩ := (not_losing_iff_supported ..).1 H
    obtain ⟨q,onto⟩ := exists_surjective_nat M
    exact map_of_support support root q onto
  · rintro ⟨e,h⟩
    exact ((not_losing_iff_supported ..).2 ⟨_,support_of_map e h,by simp⟩)

section Restrict

variable {M' N' : Type u} [L.Structure M'] [L.Structure N']

def liftPair (i : M' ↪ₑ[L] M) (j : N' ↪ₑ[L] N) (p : M' × N') : M × N :=
  (i p.1,j p.2)

/-- Exact legality on the restricted capped structures. The converse
uses all ambient assignments whose finitely many pairs are present,
not just a fixed finite collection of formulas. -/
theorem legal_lift_iff (i : M' ↪ₑ[L] M) (j : N' ↪ₑ[L] N) (allowed : M → N → Prop)
    (s : Position M' N') :
    Legal L (fun x y => allowed (i x) (j y)) s ↔ Legal L allowed (s.map (liftPair i j)) := by
  classical
  constructor
  · rintro ⟨pin,elementary⟩
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact pin q hq
    · intro n p mem φ
      have pre (k : Fin n) : ∃ q, q ∈ s ∧ liftPair i j q = p k := List.mem_map.mp (mem k)
      let q (k : Fin n) := (pre k).choose
      have info (k) := (pre k).choose_spec
      have e : liftPair i j ∘ q = p := funext fun k => (info k).2
      rw [← e]
      exact (j.map_formula φ (Prod.snd ∘ q)).trans
        ((elementary n q (fun k => (info k).1) φ).trans (i.map_formula φ (Prod.fst ∘ q)).symm)
  · rintro ⟨pin,elementary⟩
    refine ⟨?_,?_⟩
    · intro p hp
      exact pin (liftPair i j p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    · intro n p mem φ
      have e := elementary n (liftPair i j ∘ p)
        (fun k => List.mem_map.mpr ⟨p k,mem k,rfl⟩) φ
      exact (j.map_formula φ (Prod.snd ∘ p)).symm.trans
        (e.trans (i.map_formula φ (Prod.fst ∘ p)))

def restrictArena (i : M' ↪ₑ[L] M) (j : N' ↪ₑ[L] N) (allowed : M → N → Prop) :
    Reindex (arena L allowed) (arena L (fun x y => allowed (i x) (j y))) where
  state s := s.map (liftPair i j)
  query := i
  answer := j
  legal := legal_lift_iff i j allowed
  commute _ _ _ := rfl

end Restrict

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramElementaryGame

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramElementaryGame.not_losing_iff_map

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramElementaryGame.legal_lift_iff
