import LogicUnity.CrossRepo.RealizeFullSupport

/-!
# Rectangles on increasing samples for mixed products of normal measures

At a finite set of coordinates every large event contains all increasing
samples in some product of measure-one sets, one for each coordinate.
-/

namespace LogicUnity.CrossRepo.MixedIter

open SubtleOmega
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

theorem Q_block {A : Set (I → Ω)} (L : List I) (l : L.Pairwise (· < ·)) (b : I → Ω)
    (h : Q S L A b) :
    ∃ D : I → Set Ω, (∀ i, D i ∈ (S i).U) ∧
      ∀ x : I → Ω, StrictMono x → (∀ i ∈ L, x i ∈ D i) → (∀ i ∉ L, x i = b i) → x ∈ A := by
  induction L generalizing b with
  | nil =>
    refine ⟨fun _ => Set.univ,fun _ => Filter.univ_mem,fun x _ _ a => ?_⟩
    rw [show x = b from funext fun i => a i (by simp)]
    exact h
  | cons i L ih =>
    obtain ⟨lt,pw⟩ := List.pairwise_cons.mp l
    let G := {a | Q S L A (update b i a)}
    have e (a : Ω) : ∃ D : I → Set Ω, (∀ j, D j ∈ (S j).U) ∧
        (a ∈ G → ∀ x : I → Ω, StrictMono x → (∀ j ∈ L, x j ∈ D j) →
          (∀ j ∉ L, x j = update b i a j) → x ∈ A) := by
      by_cases u : a ∈ G
      · obtain ⟨D,p,t⟩ := ih pw (update b i a) u
        exact ⟨D,p,fun _ => t⟩
      exact ⟨fun _ => Set.univ,fun _ => Filter.univ_mem,fun k => (u k).elim⟩
    choose D p t using e
    let B := fun j => {a | ∀ z < a, a ∈ D z j}
    refine ⟨update B i G,?_,?_⟩
    · intro j
      by_cases d : j = i
      · subst j
        rw [Function.update_self]
        exact h
      rw [Function.update_of_ne d]
      exact (S j).diag _ fun a => p a j
    · intro x f u v
      have g := u i (List.mem_cons_self ..)
      rw [Function.update_self] at g
      refine t _ g x f (fun j m => ?_) (fun j m => ?_)
      · have z := u j (List.mem_cons_of_mem i m)
        rw [Function.update_of_ne (lt j m).ne'] at z
        exact z _ (f (lt j m))
      · by_cases d : j = i
        · simp [d]
        rw [Function.update_of_ne d]
        exact v j (by simp [d,m])

theorem ae_finite {J : Type*} [Finite J] (P : J → (I → Ω) → Prop)
    (h : ∀ j, AE S {s | P j s}) : AE S {s | ∀ j, P j s} := by
  classical
  letI := Fintype.ofFinite J
  suffices c : ∀ F : Finset J, AE S {s | ∀ j ∈ F, P j s} by
    exact (c .univ).mono fun _ a j => a j (Finset.mem_univ j)
  intro F
  induction F using Finset.induction_on with
  | empty => exact ae_of_forall S fun _ _ e => (Finset.notMem_empty _ e).elim
  | @insert j F _ ih =>
    refine ((h j).inter ih).mono fun s u i v => ?_
    rcases Finset.mem_insert.mp v with rfl|v
    · exact u.1
    exact u.2 i v

variable [Fintype I]

omit [LinearOrder Ω] [LinearOrder I] in
theorem full_event (A : Set (I → Ω)) : Sup Finset.univ A := by
  intro s t e
  rw [show s = t from funext fun i => e i (Finset.mem_univ _)]
  exact id

theorem ae_strict : AE S {s | StrictMono s} := by
  refine (ae_finite S (fun i s => ∀ j, i < j → s i < s j) (fun i =>
    ae_finite S _ (fun j => ?_))).mono fun _ a _ _ e => a _ _ e
  by_cases l : i < j
  · have a : AE S {s | s i < s j} := seed_increasing S l
    exact a.mono fun _ t _ => t
  exact ae_of_forall S fun _ n => (l n).elim

theorem ae_block (A : Set (I → Ω)) :
    AE S A ↔ ∃ D : I → Set Ω, (∀ i, D i ∈ (S i).U) ∧
      ∀ x : I → Ω, StrictMono x → (∀ i, x i ∈ D i) → x ∈ A := by
  constructor
  · intro a
    obtain ⟨D,p,h⟩ := Q_block S _ (srt_pairwise _) _ (a.at (full_event A) (dflt S))
    exact ⟨D,p,fun x f g => h x f (fun i _ => g i) (fun i m =>
      (m (mem_srt.mpr (Finset.mem_univ i))).elim)⟩
  rintro ⟨D,p,h⟩
  have b := ae_finite S (fun i s => s i ∈ D i) (fun i => ae_seed S i _ (p i))
  exact ((ae_strict S).inter b).mono fun x u => h x u.1 u.2

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.Q_block
#print axioms LogicUnity.CrossRepo.MixedIter.ae_finite
#print axioms LogicUnity.CrossRepo.MixedIter.ae_strict
#print axioms LogicUnity.CrossRepo.MixedIter.ae_block
